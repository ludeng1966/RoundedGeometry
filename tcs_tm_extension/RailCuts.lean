import RailAccess

/-! Binary monotone search in a clipped axis. Width assumptions
follow from legality, including the two sentinels. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Unified.Rails.Endpoint RN Wiring.Phase Wiring.Phase.Guards Wiring.Phase.Guards.Front
namespace Rail
variable {I : X → Instance} {J : Instance} {σ : Bool} {φ : X → Rank.Format}
variable {ax ay : Fin 3} {z t : X → Int} {d : X → Rat} {U : X → Unified.Gate 3}
variable {L : X → Rule} {r₁ r₂ : (x : X) → Row (I x)}

structure Bound (E : Env X) (L : X → Rule) : Prop where
  left : Signed E (fun x => (L x).axis.a)
  right : Signed E (fun x => (L x).axis.b)
  wall : Signed E (fun x => (L x).w)
  bump : Bit E (fun x => (L x).bump)

theorem Bound.lift (a : Bound E L) (e : Ext E G r) : Bound G (fun y => L (r y)) :=
  ⟨a.left.lift e,a.right.lift e,a.wall.lift e,a.bump.lift e⟩

theorem fastRank (a : Floating E φ) (b : Signed E z) (h : ∀ x, (z x).natAbs≤Rank.K (φ x)+1) :
    Signed E (fun x => fast (φ x) (z x)) :=
  ((tick a b h).div (.const 2)).eq (by intro x;unfold Guards.tick;omega)

theorem thresholdRead (a : Floating E φ) (b : Signed E z)
    (h : ∀ x, -Unified.limit (φ x)-1≤z x ∧ z x≤Unified.limit (φ x)) :
    Signed E (fun x => Guards.threshold (φ x) (z x)) := by
  unfold Unified.limit at h
  have u := fastRank a b (by intro x;have := h x;omega)
  have v := fastRank a (b.add (.const 1)) (by intro x;have := h x;omega)
  exact ((u.add v).add (((b.mod (.const 2)).same (.const 0)).signed
    (.const 1) (.const 0))).eq (by intro x;simp [Guards.threshold])

theorem Bound.locate (l : Bound E L) (a : Floating E φ) (u : Signed E z)
    (h : ∀ x, Cost.LegalRule (φ x) (L x)) :
    Binary E (fun x => (Guards.locate (φ x) (L x) (z x)).1) := by
  apply Binary.search ((l.right.add (.const 1)).sub l.left).toNat
  · intro x
    have t := (locate_ok (φ x) (L x) (z x)).2.2.1
    unfold last at t
    omega
  intro Y G r v e b c
  have th := (thresholdRead a l.wall (fun x => (h x).2.2)).lift e
  let j := fun y => (L (r y)).axis.a + (v y:Int)-1
  have t (y : Y) : (L (r y)).axis.a≤j y ∧ j y≤(L (r y)).axis.b := by
    have := c y;unfold j;omega
  have n : Signed G j := ((l.left.lift e).add b.cast).sub (.const 1)
  have z' := tick (a.lift e) n (by
    intro y
    have w := h (r y);unfold Cost.LegalRule Unified.limit at w
    have := t y;omega)
  apply (((u.lift e).add z').lt th).iff
  intro y
  rw [decide_eq_true_eq,decide_eq_true_eq,← (locate_ok _ _ _).2.2.2 (j y) (t y).1 (t y).2]
  unfold j last;omega

theorem Bound.rank (l : Bound E L) (a : Floating E φ) (u : Signed E z)
    (h : ∀ x, Cost.LegalRule (φ x) (L x)) :
    Signed E (fun x => rankAt (φ x) (L x) (z x)) :=
  ((l.left.add (l.locate a u h).cast).sub (.const 1)).add l.bump.int.cast

theorem Site.pos (p : Site E I) (l : Bound E L)
    (m : ∀ x, L x ∈ (extract (I x)).rules)
    (b : Binary E f) (h : ∀ x, f x ≤ lengthY (I x)) :
    Signed E (fun x => (extract (I x)).pos (L x) (f x)) :=
  l.rank p.fmt (p.anchorTick b h) (fun x => Cost.rule_ok (p.ok _) (m x))

theorem Site.lower (p : Site E I) (i : Fin 3) (b : Signed E z) :
    Bound E (fun x => Guards.lo (box (I x) i) (z x)) :=
  ⟨p.left i,p.right i,b.sub (.const 1),.const true⟩

theorem Site.upper (p : Site E I) (i : Fin 3) (b : Signed E z) :
    Bound E (fun x => Guards.hi (box (I x) i) (z x)) :=
  ⟨p.left i,p.right i,b,.const false⟩

theorem ownsRules (a : J.Legal) (r : Row J) :
    let p := gates J r
    let R := (extract J).rules
    lo (box J 1) p.1.lo ∈ R ∧ hi (box J 1) p.1.hi ∈ R ∧
      lo (box J 2) p.2.lo ∈ R ∧ hi (box J 2) p.2.hi ∈ R := by
  have h : ∀ c ∈ Front.rows J [(gates J r).1,(gates J r).2], c ∈ (extract J).rules :=
    fun _ m => List.mem_flatMap.mpr ⟨_,gate_pair a r,m⟩
  exact ⟨h _ (by simp [Front.rows]),h _ (by simp [Front.rows]),
    h _ (by simp [Front.rows]),h _ (by simp [Front.rows])⟩

end Rail
end Uniform
