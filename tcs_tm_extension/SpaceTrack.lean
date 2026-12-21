import GameGuard

/-! Peak stack height over every prefix of an execution. A loop may take
arbitrarily many steps. Only the height bound is shared by its iterations. -/
namespace Uniform.Space
open Counting
variable {A X : Type} {s t v : Bank} {p : Machine} {a b c : Conf}
variable {m n k i j : Nat} {d e : Code} {r : Test} {u w : Word}

def Bound (s : Bank) (m : Nat) := ∀ i, (s i).length ≤ m

theorem Bound.le (h : Bound s m) (l : m ≤ n) : Bound s n :=
  fun i => Nat.le_trans (h i) l

theorem Bound.write (h : Bound s m) (i : Nat) (l : w.length ≤ m) : Bound (set s i w) m := by
  intro j; by_cases e : j=i
  · subst j;simpa using l
  simpa [e] using h j

theorem Bound.step (h : Bound a.2 m) (p : Machine) : Bound (Uniform.step p a).2 (m+1) := by
  have u := h.le (Nat.le_succ _)
  unfold Uniform.step
  cases p[a.1]? with
  | none => exact u
  | some op =>
    cases op with
    | test => exact u
    | move a' d =>
      cases a' with
      | skip => exact u
      | push i b => exact u.write i (Nat.succ_le_succ (h i))
      | pop i => exact u.write i (by rw [List.length_tail];have := h i;omega)

theorem Bound.steps (h : Bound a.2 m) (p : Machine) (n : Nat) :
    Bound (Uniform.steps p n a).2 (m+n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.step p

def Track (p : Machine) (a b : Conf) (m : Nat) :=
  ∃ k, steps p k a = b ∧ ∀ j, j ≤ k → Bound (steps p j a).2 m

theorem Track.join (x : Track p a b m) (y : Track p b c m) : Track p a c m := by
  obtain ⟨k,rfl,f⟩ := x
  obtain ⟨n,e,g⟩ := y
  refine ⟨k+n,by rw [steps_join,e],?_⟩
  intro i l
  by_cases u : i ≤ k
  · exact f i u
  rw [show i=k+(i-k) by omega,steps_join]
  exact g _ (by omega)

theorem Track.forever (x : Track p a b m) (l : p.length ≤ b.1) :
    ∀ i, Bound (steps p i a).2 m := by
  obtain ⟨k,e,g⟩ := x
  intro i
  by_cases u : i ≤ k
  · exact g i u
  rw [Goes.halted (show Goes p a b i from ⟨k,by omega,e⟩) l,← e]
  exact g _ (Nat.le_refl _)

def Within (d : Code) (s t : Bank) (m : Nat) := ∀ (l r : Machine) (k : Nat),
  Track (l++d.emit l.length k++r) (l.length,s) (k,t) m

theorem within (h : Runs d s t n) (g : Bound s i) (l : i+n ≤ m) : Within d s t m := by
  intro a b k
  obtain ⟨j,hj,z⟩ := h.emit_ok a b k
  exact ⟨j,z,fun u hu => (Bound.steps (a:=(a.length,s)) g _ _).le (by omega)⟩

theorem Within.seq (x : Within d s t m) (y : Within e t v m) : Within (d ;; e) s v m := by
  intro l r k
  have a := x l (e.emit (l.length+d.len) k++r) (l.length+d.len)
  have b := y (l++d.emit l.length (l.length+d.len)) r k
  simp only [List.length_append,Code.emit_length,List.append_assoc] at a b
  simpa only [Code.emit,List.append_assoc] using a.join b

theorem trackTest {u v : Nat} {s : Bank} {r : Test} (h : Bound s m) (l w : Machine) :
    Track (l++ .test r u v :: w) (l.length,s) (if r.on s then u else v,s) m := by
  have z : steps (l++ .test r u v :: w) 1 (l.length,s) = (if r.on s then u else v,s) := by
    simp [steps,step,Inst.next];rfl
  refine ⟨1,z,fun j g => ?_⟩
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · exact h
  rw [z];exact h

inductive Walk (R : A → A → Prop) : A → A → Prop where
  | same (a : A) : Walk R a a
  | one {a b : A} : R a b → Walk R a b
  | join {a b c : A} : Walk R a b → Walk R b c → Walk R a c

theorem within_loop {R : A → A → Prop} {x y : A} {store : A → Bank}
    (h : Walk R x y)
    (edge : ∀ a b, R a b → Bound (store a) m ∧ r.on (store a)=true ∧ Within d (store a) (store b) m)
    (exit : Bound (store y) m) (stop : r.on (store y)=false) :
    Within (.loop r d) (store x) (store y) m := by
  intro l w k
  let z := Inst.test r (l.length+1) k
  let p := l ++ z::(d.emit (l.length+1) l.length ++ w)
  have a (u : A) (b : Bound (store u) m) :
      Track p (l.length,store u) (if r.on (store u) then l.length+1 else k,store u) m :=
    trackTest b l _
  have tr : Track p (l.length,store x) (l.length,store y) m := by
    clear stop
    induction h with
    | same x => exact ⟨0,rfl,fun i hi => by have : i=0 := (by omega);subst i;exact exit⟩
    | one e =>
      obtain ⟨b,t,v⟩ := edge _ _ e
      have f := v (l++[z]) w l.length
      have g := a _ b
      rw [t,ite_eq_left rfl] at g
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
        List.append_assoc,List.cons_append,List.nil_append] at f
      exact g.join f
    | join x y ih jh =>
      have e := jh exit
      obtain ⟨u,_,g⟩ := e
      exact (ih (g 0 (Nat.zero_le _))).join (jh exit)
  have c := a _ exit
  rw [stop,ite_eq_right (by decide : false ≠ true)] at c
  simpa only [Code.emit,List.append_assoc,List.cons_append] using tr.join c

theorem Within.machine (h : Within d s t m) : Track d.machine (0,s) (d.len,t) m := by
  simpa only [Code.machine,List.length_nil,List.nil_append,List.append_nil] using h [] [] d.len

end Uniform.Space
