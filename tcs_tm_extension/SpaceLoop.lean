import SpaceTrack

/-! A polynomial-space compiler for an unclocked loop of polynomial-time
steps. Edge data are used in the proof only. The program receives the
original input and the current state word and overwrites that word. -/
namespace Uniform.Space
open Counting
variable {A X : Type} {s t v : Bank} {p : Machine} {a b c : Conf}
variable {m n k i j : Nat} {d e : Code} {r : Test} {u w : Word}
variable {enc : A → Word} {R : A → X → X → Prop} {field : X → Word}
variable {b₀ : A → Bool} {cap : A → Nat}

def Decides (enc : A → Word) (b : A → Bool) :=
  ∃ (p : Machine) (q : Nat → Nat), Poly q ∧ ∀ a,
    (∀ j, Bound (steps p j (0,inputs (enc a) [])).2 (q (enc a).length)) ∧
    ∃ n, p.length ≤ (steps p n (0,inputs (enc a) [])).1 ∧ accept p n (enc a) []=b a

structure Edge (R : A → X → X → Prop) where
  arg : A
  old : X
  new : X
  ok : R arg old new

def save (x w : Word) := set (inputs x []) 2 w

theorem save_bound (x w : Word) : Bound (save x w) (x.length+w.length) := by
  apply Bound.write _ _ (by omega)
  intro i; simp only [inputs];split <;> simp

def context (enc : A → Word) (R : A → X → X → Prop) (field : X → Word) : Env (Edge R) :=
  ⟨fun e => (enc e.arg).length,4,fun e => save (enc e.arg) (field e.old)⟩

theorem decide {init : X} {last : A → X}
    (start : field init=w) (exit : ∀ a, field (last a)=[false,b₀ a])
    (path : ∀ a, Walk (R a) init (last a))
    (sz : Small (fun a => (enc a).length) cap)
    (bd : ∀ a x y, R a x y →
      (field x).headD false = true ∧ (field x).length ≤ cap a ∧ (field y).length ≤ cap a)
    (body : ∀ {Y : Type} {G : Env Y} {f : Y → A} {u v : Y → X},
      (∀ y, R (f y) (u y) (v y)) → Calc G (fun y => enc (f y)) →
      Calc G (fun y => field (u y)) → Calc G (fun y => field (v y))) :
    Decides enc b₀ := by
  obtain ⟨q,cq,z⟩ := sz
  let g := context enc R field
  have input : Calc g (fun e => enc e.arg) := Calc.input (i:=0) (show 0<4 by decide)
    (.base _) (by intro e;rfl)
  have old : Calc g (fun e => field e.old) := by
    apply Calc.input (i:=2) (show 2<4 by decide) _ (by intro e;rfl)
    exact ⟨q,cq,fun e => Nat.le_trans (bd _ _ _ e.ok).2.1 (z _)⟩
  obtain ⟨d,t,ct,run⟩ := body (f:=Edge.arg) (u:=Edge.old) (v:=Edge.new) Edge.ok input old 4
    (Nat.le_refl _)
  obtain ⟨initCode,c,cc,run0⟩ := Calc.const (E:=readEnv enc (fun _ => [])) w 2 (Nat.le_refl _)
  let bodyCode := d ;; drain 2 ;; send 4 2 5
  let code := initCode ;; .loop (high 2) bodyCode ;; pop 2
  let cost := fun n => n+q n+t n+c n+q n*10+4
  have cp : Poly cost := (((((Poly.arg.add cq).add ct).add cc).add
    (cq.mul (.const 10))).add (.const 4))
  refine ⟨code.machine,cost,cp,fun a => ?_⟩
  let x := enc a
  let S := fun u => save x (field u)
  let M := cost x.length
  have i : Within initCode (inputs x []) (S init) M := by
    unfold S save;rw [start]
    apply within (run0 a _ (read_ready ..)) (i:=x.length)
    · intro j; simp only [inputs];split <;> simp [x]
    change x.length + c x.length ≤ cost x.length
    unfold cost;omega
  have endB : Bound (S (last a)) (x.length+2) := by
    unfold S;rw [exit];exact save_bound x [false,b₀ a]
  have loop : Within (.loop (high 2) bodyCode) (S init) (S (last a)) M := by
    apply within_loop (store:=S) (path a) _ (endB.le (by unfold M cost;omega))
    · simp [Test.on,high,S,save,exit]
    intro u v h
    obtain ⟨l,j,k⟩ := bd a u v h
    have cu : (field u).length ≤ q x.length := Nat.le_trans j (z a)
    have cv : (field v).length ≤ q x.length := Nat.le_trans k (z a)
    refine ⟨(save_bound x (field u)).le (by unfold M cost;omega),?_,?_⟩
    · simpa [Test.on,high,S,save,List.headD_eq_head?_getD] using l
    have r : Ready g 4 ⟨a,u,v,h⟩ (S u) := by
      refine ⟨fun _ _ => rfl,?_⟩
      intro j hj
      simp [S,save,inputs,show j≠2 by omega,show j≠0 by omega,show j≠1 by omega]
    have y := run _ _ r
    have e := exchange (k:=2) (s:=S u) (xw:=field u) rfl rfl rfl (field v)
    have f : set (S u) 2 (field v) = S v := by simp [S,save]
    rw [f] at e
    apply within (y.seq e) (save_bound x (field u))
    change x.length+(field u).length+(t x.length+(_+_)) ≤ cost x.length
    unfold cost;omega
  have finish : Within (pop 2) (S (last a)) (save x [b₀ a]) M := by
    unfold S at endB ⊢;rw [exit] at endB ⊢
    have e := Runs.pop_ok (s:=save x [false,b₀ a]) (i:=2) (w:=[false,b₀ a]) rfl
    simp only [save,set_set,List.tail_cons] at e
    exact within e endB (by unfold M cost;omega)
  have tr : Track code.machine (0,inputs x []) (code.len,save x [b₀ a]) M :=
    (i.seq (loop.seq finish)).machine
  have halt : code.machine.length ≤ code.len := by simp [Code.machine]
  refine ⟨tr.forever halt,?_⟩
  obtain ⟨n,v,_⟩ := tr
  refine ⟨n,?_,?_⟩
  · change code.machine.length ≤ (steps _ _ (0,inputs x [])).1
    rw [v]; exact halt
  change ((steps code.machine n (0,inputs x [])).2 2).headD false=b₀ a
  rw [v];rfl

end Uniform.Space
