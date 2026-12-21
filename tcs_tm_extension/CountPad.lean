import CountMachine

/-! Variable witness lengths are compiled to a polynomial fixed
length. Only the all-true suffix is legal, so each accepting path
has exactly one extension. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
variable {t t₁ t₂ : A → Word → Bool}

def tally (r : Nat) (t : Word → Bool) := count r (fun v => t (pack r v))
def padded (r : Nat) (t : Word → Bool) (w : Word) := t (w.take r) && (w.drop r).all id

theorem tally_step (r : Nat) (t : Word → Bool) :
    tally (r+1) t = tally r (fun w => t (w++[false])) + tally r (fun w => t (w++[true])) := by
  simp only [tally,count,weight_step,pack_more]

theorem tally_false (r : Nat) : tally r (fun _ => false) = 0 := by
  induction r with
  | zero => rfl
  | succ r h => rw [tally_step,h,Nat.zero_add]

theorem tally_true (r : Nat) : tally r (fun _ => true) = 2^r := by
  induction r with
  | zero => rfl
  | succ r h => rw [tally_step,h,Nat.pow_succ,Nat.mul_two]

theorem tally_eq {r : Nat} {t v : Word → Bool} (h : ∀ w, w.length=r → t w=v w) :
    tally r t = tally r v :=
  ext_weight (fun b => congrArg Bool.toNat (h (pack r b) (pack_length ..)))

theorem pad_count (t : Word → Bool) {r n : Nat} (le : r≤n) :
    tally n (padded r t) = tally r t := by
  induction n with
  | zero =>
    have e : r=0 := by omega
    subst r; simp [tally,padded,count,pack]
  | succ n ih =>
    by_cases l : r≤n
    · rw [tally_step]
      have a : tally n (fun w => padded r t (w++[false])) = 0 := by
        rw [← tally_false n]
        apply tally_eq
        intro w e
        have h : r≤w.length := by omega
        simp [padded,List.drop_append_of_le_length h]
      rw [a,Nat.zero_add,← ih l]
      apply tally_eq
      intro w e
      have h : r≤w.length := by omega
      simp [padded,List.take_append_of_le_length h,List.drop_append_of_le_length h]
    have e : r=n+1 := by omega
    subst r
    apply tally_eq
    intro w e
    rw [← e]; simp [padded]

theorem Calc.every (u' : Calc E u) : Bit E (fun x => (u x).all id) := by
  have g : Each E (fun x => (u x).length) (fun x j => (u x)[j]?.getD false) :=
    fun e _ p => (u'.lift e).get p false
  apply (u'.length.all (p:=fun x j => (u x)[j]?.getD false) @g).eq
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.mem_range,id]
  constructor
  · intro h a m
    obtain ⟨i,l,rfl⟩ := List.mem_iff_getElem.mp m
    simpa [List.getElem?_eq_getElem l] using h i l
  intro h i l
  simpa [List.getElem?_eq_getElem l] using h _ (List.getElem_mem l)

def Unary (enc : A → Word) (r : A → Nat) := Fast enc (fun x => unary (r x))

def Verifier (enc : A → Word) (r : A → Nat) (t : A → Word → Bool) :=
  ∀ {Y : Type} {G : Env Y} {x : Y → A} {w : Y → Word},
    Calc G (fun y => enc (x y)) → Calc G w → (∀ y, (w y).length=r (x y)) →
    Bit G (fun y => t (x y) (w y))

def Counts (enc : A → Word) (f : A → Nat) :=
  ∃ r t, Unary enc r ∧ Verifier enc r t ∧ ∀ x, tally (r x) (t x) = f x

theorem Unary.bind (p : Unary enc r₁) {a : X → A} (h : Calc E (fun x => enc (a x))) :
    Num E (fun x => r₁ (a x)) := p (x:=a) h

theorem Unary.size (p : Unary enc r₁) : Small (fun x => (enc x).length) r₁ := by
  simpa using Fast.small (out:=fun x => unary (r₁ x)) p

theorem Verifier.pad (p : Verifier enc r₁ t) (u : Unary enc r₁)
    {a : X → A} (h : Calc E (fun x => enc (a x))) (q : Calc E w)
    (l : ∀ x, r₁ (a x) ≤ (w x).length) :
    Bit E (fun x => padded (r₁ (a x)) (t (a x)) (w x)) := by
  have d := u.bind (a:=a) h
  exact (p (x:=a) h (q.take d) (fun x => List.length_take_of_le (l x))).and (q.drop d).every

theorem Counts.sharp (c : Counts enc r₁) : Sharp enc r₁ := by
  obtain ⟨r,t,u,v,h⟩ := c
  obtain ⟨q,qp,l⟩ := u.size
  let Z := {z : A × Word // z.2.length=q (enc z.1).length}
  let x : Z → A := fun z => z.val.1
  let y : Z → Word := fun z => z.val.2
  have w := read_other (fun z => enc (x z)) y ⟨q,qp,fun z => Nat.le_of_eq z.property⟩
  have a := v.pad u (a:=x) (read_input _ _) w (fun z => Nat.le_trans (l _) (Nat.le_of_eq z.property.symm))
  obtain ⟨p,b,bp,g⟩ := Calc.compile a
  refine ⟨p,q,b,qp,bp,fun z => ?_⟩
  rw [← h z,← pad_count (t z) (l z)]
  apply ext_weight
  intro ξ
  have z' := g ⟨(z,pack (q (enc z).length) ξ),pack_length ..⟩
  simp only [x,y] at z'
  simp only [accept,z']
  rfl

end Uniform
