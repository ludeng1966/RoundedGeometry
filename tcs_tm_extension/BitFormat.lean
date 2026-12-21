import BitSearch

/-! The format header is unary. The mantissa and rank stay in
binary, and only valid neighboring ranks invoke an exponentiation. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
variable {z t v : X → Int} {d l : X → Rat}
open Unified
variable {φ ψ : X → Rank.Format}

structure Floating (E : Env X) (φ : X → Rank.Format) : Prop where
  prec : Num E (fun x => (φ x).p)
  lo : Signed E (fun x => (φ x).lo)
  hi : Signed E (fun x => (φ x).hi)
  lower : Num E (fun x => (φ x).lo.natAbs)
  upper : Num E (fun x => (φ x).hi.natAbs)

theorem Floating.lift (a : Floating E φ) (e : Ext E G r) :
    Floating G (fun y => φ (r y)) :=
  ⟨a.prec.lift e,a.lo.lift e,a.hi.lift e,a.lower.lift e,a.upper.lift e⟩

theorem Floating.block (a : Floating E φ) : Binary E (fun x => Rank.B (φ x)) :=
  a.prec.pred.twoPow

theorem Floating.span (a : Floating E φ) :
    Num E (fun x => ((φ x).hi-(φ x).lo).toNat+2) :=
  ((a.lower.add a.upper).recover (a.hi.sub a.lo).toNat (by intro;omega)).add (.const 2)

theorem Floating.top (a : Floating E φ) : Binary E (fun x => Rank.K (φ x)) :=
  (a.block.mul a.span.binary).sub (.const 1)

theorem Floating.limit (a : Floating E φ) : Signed E (fun x => Unified.limit (φ x)) :=
  a.top.cast

theorem Floating.unit (a : Floating E φ) : Ratio E (fun x => unitOf Rat (φ x)) := by
  have i := a.lo.sub a.prec.binary.cast
  have w := a.lower.add a.prec
  exact (w.recover i.toNat (by intro;omega)).powRat.div
    (w.recover i.neg.toNat (by intro;omega)).powRat

theorem block_quotient {F : Rank.Format} {j : Nat} (b : j ≤ Rank.K F+1) :
    j / Rank.B F ≤ (F.hi-F.lo).toNat+2 := by
  have e : 0<Rank.B F := Nat.two_pow_pos _
  have p := Nat.mul_pos e (show 0<(F.hi-F.lo).toNat+2 by omega)
  unfold Rank.K at b
  rw [Nat.sub_add_cancel p] at b
  exact Nat.le_trans (Nat.div_le_div_right b) (Nat.le_of_eq (Nat.mul_div_cancel_left _ e))

theorem Floating.magnitude (a : Floating E φ) (p : Binary E f)
    (h : ∀ x, f x ≤ Rank.K (φ x)+1) :
    Signed E (fun x => Unified.magnitude (φ x) (f x)) := by
  have n := a.span.recover (p.div a.block) (fun x => block_quotient (h x))
  have scale := ((Num.const 1).max n).powInt
  have m := (n.zeroTest.signed p.cast (a.block.cast.add (p.mod a.block).cast))
  exact (m.mul scale).eq (by intro;simp [Unified.magnitude,RN.stride])

theorem Floating.code (a : Floating E φ) (p : Signed E z)
    (h : ∀ x, (z x).natAbs ≤ Rank.K (φ x)+1) :
    Signed E (fun x => Unified.code (φ x) (z x)) := by
  have m := a.magnitude p.abs h
  exact ((p.lt (.const 0)).signed m.neg m).eq (by intro;simp [Unified.code])

theorem Floating.value (a : Floating E φ) (p : Signed E z)
    (h : ∀ x, (z x).natAbs ≤ Rank.K (φ x)+1) :
    Ratio E (fun x => Unified.value (φ x) (z x)) :=
  (a.code p h).rat.mul a.unit

theorem Floating.cut (a : Floating E φ) (p : Signed E z)
    (h : ∀ x, -Unified.limit (φ x)-1 ≤ z x ∧ z x ≤ Unified.limit (φ x)) :
    Ratio E (fun x => Unified.cut (φ x) (z x)) := by
  unfold Unified.limit at h
  exact ((a.value p (by intro x;have := h x;omega)).add
    (a.value (p.add (.const 1)) (by intro x;have := h x;omega))).div (.const 2)

theorem Floating.left (a : Floating E φ) (c : Ratio E d) (p : Signed E z)
    (h : ∀ x, -Unified.limit (φ x)-1 ≤ z x ∧ z x ≤ Unified.limit (φ x)) :
    Bit E (fun x => Unified.left (φ x) (d x) (z x)) := by
  have q := a.cut p h
  apply ((c.lt q).or ((c.same q).and ((p.mod (.const 2)).same (.const 0)))).eq
  intro x;apply Bool.eq_iff_iff.mpr;simp [left_iff]

theorem Floating.extended (a : Floating E φ) (c : Ratio E d) :
    Signed E (fun x => Unified.extended (φ x) (d x)) := by
  let off := fun x => Unified.limit (φ x)+1
  let n := fun x => (Unified.extended (φ x) (d x)+off x).toNat
  have u : Signed E off := a.limit.add (.const 1)
  have p : Binary E n := by
    apply Binary.search (u.add u).toNat
    · intro x
      obtain ⟨l,h,_⟩ := extended_spec (φ x) (d x)
      unfold n off;omega
    intro Y G r v e b h
    have k := (b.cast.sub (u.lift e)).sub (.const 1)
    have t := (a.lift e).left (c.lift e) k (by
      intro y;have := h y;unfold off at *;omega)
    apply t.not.eq
    intro y
    have g := h y
    unfold n off at *
    obtain ⟨l,f,i⟩ := extended_spec (φ (r y)) (d (r y))
    have z := i ((v y:Int)-(Unified.limit (φ (r y))+1)-1) (by omega) (by omega)
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_true_eq]
    have o (u : Bool) : u=false ↔ ¬ u=true := by cases u <;> decide
    rw [o,z];omega
  apply (p.cast.sub u).eq
  intro x;have := (extended_spec (φ x) (d x)).1;unfold n off;omega

theorem Floating.index (a : Floating E φ) (c : Ratio E d) :
    Signed E (fun x => Unified.index (φ x) (d x)) :=
  (a.extended c).eq (by intro;rw [index_eq])

theorem Floating.inside (a : Floating E φ) (c : Ratio E d) :
    Bit E (fun x => decide (-Unified.limit (φ x) ≤ Unified.extended (φ x) (d x) ∧
      Unified.extended (φ x) (d x) ≤ Unified.limit (φ x))) := by
  have b := a.extended c
  exact ((a.limit.neg.le b).and (b.le a.limit)).eq (by intro;apply Bool.eq_iff_iff.mpr;simp)

end Uniform
