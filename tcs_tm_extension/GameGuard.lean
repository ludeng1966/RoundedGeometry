import GameBind

/-! Restriction to a polynomial-time recognizable domain, without
requiring a default well-formed instance on the rejected branch. -/
namespace Uniform.Game
open Counting
variable {A B C X Y Z : Type} {s : A → Word} {t : B → Word} {G : Env X} {H : Env Y}
variable {p p₁ p₂ : A → Bool} {f g : A → Nat}
variable {u v w : Word} {m n i j k : Nat} {a b : Bool}
variable {q q₁ q₂ : A → Word} {V V₁ V₂ : A → Word → Bool}

def restrict (s : A → Word) (P : A → Prop) : {a // P a} → Word := fun x => s x.val

theorem Simple.pre {e : B → A} (h : Simple s p) (r : Fast t (fun x => s (e x))) :
    Simple t (fun x => p (e x)) := by
  intro X G a g
  exact h (a:=fun y => e (a y)) (r (x:=a) g)

theorem Q.guard (d : Simple s p) (h : Q (restrict s (fun x => p x=true)) (fun x => p₁ x.val)) :
    Q s (fun x => p x && p₁ x) := by
  obtain ⟨n,f,b,k,e⟩ := h.normalize
  let V := fun x w => if h : p x = true then f ⟨x,h⟩ w else false
  refine ⟨fun x => alt (n (s x).length),V,?_,?_,?_⟩
  · intro X E a l; exact calc_alt (l.length.poly b)
  · intro X E a w h g l
    apply (d (a:=a) h).branch
    · let z := E.restrict (fun x => p (a x)=true)
      let r : {x // p (a x)=true} → {x // p x=true} := fun x => ⟨a x,x.property⟩
      apply (k (a:=r) (h.lift z) (g.lift z) (fun y => l y)).eq
      intro y; simp [V,y.property,r]
    apply (Calc.const [false]).eq
    intro y; simp [V,y.property]
  intro x
  by_cases a : p x=true
  · simp only [V,a,Bool.true_and]
    exact e ⟨x,a⟩
  simp [V,a,play_const]

theorem Q.cases (d : Simple s p) (yes : Q (restrict s (fun x => p x=true)) (fun x => p₁ x.val))
    (no : Q (restrict s (fun x => p x=false)) (fun x => p₁ x.val)) :
    Q s p₁ := by
  have h : Simple s (fun x => !p x) := by intro X E a h;exact (d (a:=a) h).not
  have u : Q (restrict s (fun x => (!p x)=true)) (fun x => p₁ x.val) := by
    let e : {x // (!p x)=true} → {x // p x=false} := fun x => ⟨x.val,by simpa using x.property⟩
    apply no.pre (e:=e)
    intro X E a z
    exact z
  exact ((Q.guard (p₁:=p₁) @d yes).or (Q.guard (p₁:=p₁) @h u)).eq
    (by intro x;cases p x <;> simp)

theorem Q.on (d : Simple s p) (yes : Q (restrict s (fun x => p x=true)) (fun x => p₁ x.val))
    (no : ∀ x, p x=false → p₁ x=false) : Q s p₁ := by
  apply (Q.guard (p₁:=p₁) @d yes).eq
  intro x;cases a : p x
  · simp [no x a]
  simp

theorem Q.whenFalse (d : Simple s p) (yes : Q (restrict s (fun x => p x=true)) (fun x => p₁ x.val))
    (no : ∀ x, p x=false → p₁ x=true) : Q s p₁ := by
  apply Q.cases (p:=p) @d yes
  exact (Q.const true).eq (fun x => (no x x.property).symm)

theorem Q.bounded (u : Numeric s f) (b : Bool) {V : A → Nat → Bool}
    (h : ∀ a, p a=true ↔ if b then (∀ i, i<f a → V a i=true) else
      ∃ i, i<f a ∧ V a i=true)
    (body : ∀ {B : Type} {t : B → Word} {r : B → A} {i : B → Nat},
      Fast t (fun x => s (r x)) → Numeric t i → (∀ x, i x < f (r x)) →
      Q t (fun x => V (r x) (i x))) : Q s p := by
  obtain ⟨n,a,l⟩ := Numeric.bound (enc:=s) (r₁:=f) @u
  let q := fun x => List.replicate (n (s x).length) b
  let value := fun x (w : Word) => if val w<f x then V x (val w) else b
  have d : Fast s q := by intro X E a' y;exact (y.length.poly a).replicate b
  have test : Simple (extended s q) (fun x => decide (val x.2.val < f x.1)) := by
    intro X E r g
    obtain ⟨i,j⟩ := read_choice (s:=s) (q:=q) (e:=r) g
    exact j.val.lt (u (x:=fun y => (r y).1) i)
  have t : Q (extended s q) (fun x => value x.1 x.2.val) := by
    apply Q.cases (p:=fun x => decide (val x.2.val < f x.1)) @test
    · let R := {x : Choice q // decide (val x.2.val < f x.1)=true}
      apply Q.eq (p:=fun y : R => V y.val.1 (val y.val.2.val))
      · apply body (B:=R) (r:=fun y => y.val.1) (i:=fun y => val y.val.2.val)
        · intro X E r h;exact (read_choice (s:=s) (q:=q) (e:=fun x => (r x).val) h).1
        · intro X E r h;exact (read_choice (s:=s) (q:=q) (e:=fun x => (r x).val) h).2.val
        exact fun y => of_decide_eq_true y.property
      intro y; simp [value,of_decide_eq_true y.property]
    exact (Q.const b).eq (fun y => by simp [value,of_decide_eq_false y.property])
  apply (Q.bind (q:=q) (R:=value) @d t).eq
  intro x
  apply Bool.eq_iff_iff.mpr
  rw [h]
  have e (i : Nat) (v : i<f x) : val (digits (n (s x).length) i)=i :=
    val_digits (Nat.lt_trans v (l x))
  unfold q
  cases b
  · rw [any_iff]
    simp only [value,Bool.false_eq_true,↓reduceIte]
    constructor
    · rintro ⟨w,_,g⟩; split at g
      · exact ⟨_,by assumption,g⟩
      contradiction
    rintro ⟨i,z,k⟩
    exact ⟨digits _ i,digits_len ..,by simp [e _ z,z,k]⟩
  rw [all_iff]
  simp only [value,↓reduceIte]
  constructor
  · intro g i z
    simpa [e _ z,z] using g (digits _ i) (digits_len ..)
  intro g w _
  split
  · exact g _ (by assumption)
  rfl

end Uniform.Game
