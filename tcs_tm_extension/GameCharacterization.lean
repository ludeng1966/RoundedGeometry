import GameOrbit

/-! Deterministic polynomial space is equivalent to polynomial prefix
games with polynomial-time matrices, including on an indexed domain. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
namespace TM
variable {p : Program} {t : Tape} {a : Action} {r₀ : Store} {b : Bool} {prog : Machine}

variable {l₁ l₂ : X → List Sym} {τ τ' τ₀ : X → Tape} {z : X → Sym} {c : X → State}

def fixed (m : Nat) (w : Word) := wrap w (List.replicate (m-(w.length+1+w.length)) false)

theorem fixed_length {w : Word} (h : w.length+1+w.length ≤ m) : (fixed m w).length=m := by
  simp [fixed,wrap];omega

theorem fixed_fast (m : Num E f) (h : Calc E u) : Calc E (fun x => fixed (f x) (u x)) :=
  wrap_fast h ((m.sub (h.length.succ.add h.length)).replicate false)

theorem fixed_read (d : Calc E (fun x => fixed (f x) (u x))) : Calc E u :=
  (split_wrap (u:=u) (v:=fun x => List.replicate (f x-((u x).length+1+(u x).length)) false) d).1

theorem stationary (p : Program) (s : State) (e : p.length ≤ (steps p k s).1)
    (g : k ≤ j) : steps p j s=steps p k s := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le g
  induction u with
  | zero => rfl
  | succ u ih => rw [← Nat.add_assoc,steps,ih (by omega),step,List.getElem?_eq_none e]

theorem SpaceDecides.game {b : A → Bool} (h : SpaceDecides enc b) : Game.Q enc b := by
  obtain ⟨p,q,c,g⟩ := h
  let m := fun a => spaceCost p (q (enc a).length)
  let width := fun a => m a+1+m a
  let state := fun a n => steps p n (initial (enc a) [])
  let im := fun a n => image (tapes p) (state a n)
  let Z := fun a n => fixed (width a) (im a n)
  have widthFast : Unary enc width := by
    intro X G x v
    have a : Num G (fun y => m (x y)) :=
      (Num.const (limit p+1)).add ((Num.const (tapes p)).mul
        (((Num.const 4).mul (v.length.poly c)).add (.const 2)))
    exact a.succ.add a
  have len (a : A) (n : Nat) : (Z a n).length=width a := by
    apply fixed_length
    have l : (im a n).length ≤ m a := image_space p n (enc a) [] _ (fun i _ => (g a).1 n i)
    unfold width;omega
  let S := fun z : A × Nat => Z z.1 z.2
  have view {X : Type} {E : Env X} {x : X → A × Nat}
      (v : Calc E (fun y => S (x y))) :
      View E (tapes p) (fun y => state (x y).1 (x y).2) :=
    image_fast.mp (fixed_read (f:=fun y => width (x y).1)
      (u:=fun y => im (x y).1 (x y).2) v)
  have stepFast : Fast S (fun z => Z z.1 (z.2+1)) := by
    intro X E x v
    have l : Num E (fun y => width (x y).1) := v.length.eq (fun y => len ..)
    exact fixed_fast l (image_fast.mpr (view (x:=x) v).step)
  have readFast : Fast S (fun z => [accepts p z.2 (enc z.1) []]) := by
    intro X E x v
    exact ((view (x:=x) v).state 2 (by unfold tapes;omega)).right.head.data
  obtain ⟨F,hF,lF⟩ := Fast.extend (s:=S) (u:=fun z => Z z.1 (z.2+1)) @stepFast
  obtain ⟨r,hr,lr⟩ := Fast.extend (s:=S) (u:=fun z => [accepts p z.2 (enc z.1) []]) @readFast
  apply Game.Q.orbit (z:=Z) (F:=F) (b:=fun w => (r w).headD false) widthFast _ @hF _ len
    (fun a n => lF (a,n))
  · intro a
    obtain ⟨n,l,e⟩ := (g a).2
    refine ⟨n,?_,?_⟩
    · intro j d;unfold Z im state;rw [stationary p _ l d]
    change (r (S (a,n))).headD false = b a
    rw [lr];exact e
  · intro X E x v
    exact fixed_fast (widthFast.bind (a:=x) v) (image_fast.mpr
      (view_after p v (Calc.nil _) (.const 0)))
  intro X E x v;exact (hr (x:=x) v).head false

theorem space_iff {b : A → Bool} : SpaceDecides enc b ↔ Game.Q enc b :=
  ⟨SpaceDecides.game,Game.Q.space⟩

theorem language_iff {L : Word → Prop} :
    PSpace L ↔ ∃ b, Game.Q id b ∧ ∀ x, L x ↔ b x=true := by
  simp only [PSpace,space_iff]

end TM
end Uniform
