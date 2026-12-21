import SliceTransfer

/-! Decode a base span using the compressed seam alphabet. The only
absolute slice number available at runtime is the optional mark. -/
open Lean.Grind Std RN Unified
namespace Wiring.Phase.Guards.Front
open Unified.Rails.Endpoint Wiring.RealAxis
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {F : Rank.Format} {σ : Bool}
open Wiring.Phase.Slices
abbrev Strand (I : Instance) := Bool × Row I
abbrev Letter (I : Instance) := (extract I).Table
abbrev EndKey (I : Instance) := (extract I).Key
variable {s : Letter I} {u v : Strand I} {j : Nat}

def shift (j : Nat) (u : Strand I) : Tag I := (j+u.1.toNat,u.2)
def axisNo (z : Bool) : Fin 3 := if z then 2 else 1
def gateOn (I : Instance) (z : Bool) (u : Strand I) :=
  if z then (gates I u.2).2 else (gates I u.2).1

def lowKey (ok : I.Legal) (z : Bool) (u : Strand I) : EndKey I :=
  (⟨lo (box I (axisNo z)) (gateOn I z u).lo,by
    have m := row_keys (gate_pair ok u.2)
    cases z
    · exact m.1
    exact m.2.2.1⟩,u.1)

def highKey (ok : I.Legal) (z : Bool) (u : Strand I) : EndKey I :=
  (⟨hi (box I (axisNo z)) (gateOn I z u).hi,by
    have m := row_keys (gate_pair ok u.2)
    cases z
    · exact m.2.1
    exact m.2.2.2⟩,u.1)

theorem low_read (ok : I.Legal) (z : Bool) (u : Strand I) (j : Nat) :
    (extract I).read j (lowKey ok z u) = (brick I (shift j u) (axisNo z)).a := by
  cases z <;> rfl

theorem high_read (ok : I.Legal) (z : Bool) (u : Strand I) (j : Nat) :
    (extract I).read j (highKey ok z u) = (brick I (shift j u) (axisNo z)).b := by
  cases z <;> rfl

def bandRead (ok : I.Legal) (s : Letter I) (σ z : Bool) (u : Strand I) :=
  let l := lowKey ok z u
  let h := highKey ok z u
  let t := axisNo z
  decide (s.2.2.2 l h ≤ 0) && (!σ ||
    (decide (I.body.lo t < I.body.hi t) &&
     (!(s.2.2.1 l).2.2 || decide (Unified.cut (fmt I) ((box I t).b-1) < I.body.hi t)) &&
     (!(s.2.2.1 h).2.1 || decide (I.body.lo t < Unified.cut (fmt I) (box I t).a))))

theorem bandRead_eq (ok : I.Legal) (j : Nat) (σ z : Bool) (u : Strand I) :
    bandRead ok ((extract I).seam j) σ z u =
      bandOK I (axisNo z) σ (brick I (shift j u) (axisNo z)) := by
  have l : (lowKey ok z u).1.val.axis = box I (axisNo z) := rfl
  have h : (highKey ok z u).1.val.axis = box I (axisNo z) := rfl
  apply Bool.eq_iff_iff.mpr
  simp only [bandRead,Input.seam,l,h,↓reduceIte,low_read,high_read,bandOK,Bool.and_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,Clip.cmp_le,beq_eq_false_iff_ne,
    decide_eq_false_iff_not]

theorem quiet (h : j < lengthY I) (m : (extract I).marked j = none) (b : Bool) :
    0 < j+b.toNat ∧ j+b.toNat < H I ∧ j+b.toNat ∉ (extract I).marks := by
  unfold Input.marked at m
  split at m
  · contradiction
  rename_i no
  have q : j+b.toNat ∉ (extract I).marks := by
    cases b
    · exact fun e => no (.inl e)
    exact fun e => no (.inr e)
  have l : 0 ∈ (extract I).marks := by simp [extract]
  have r : H I ∈ (extract I).marks := by simp [extract]
  have a : j+b.toNat ≠ 0 := fun e => q (e.symm ▸ l)
  have c : j ≠ 0 := fun e => no (.inl (e.symm ▸ l))
  have d : j+b.toNat ≠ H I := fun e => q (e.symm ▸ r)
  have := Bool.toNat_le b
  unfold lengthY at h
  exact ⟨by omega,by omega,q⟩

theorem inner_ok (ok : I.Legal) (σ : Bool) {j : Nat} (a : 0 < j) (b : j < H I) :
    bandOK I 0 σ ⟨kRank I j,kRank I j⟩ := by
  have h := clipped (K:=Rat) ok 0
  have l : (box I 0).a < kRank I j := by rw [rank_def]; omega
  have r : kRank I j < (box I 0).b := by rw [rank_def]; unfold H at b; omega
  have v : I.body.lo 0 < I.body.hi 0 := by
    have := (legal_parts ok).2.2 0
    have ne : I.body.lo 0 ≠ I.body.hi 0 := by
      intro e
      have p := h.left; rw [e] at p
      have := RealAxis.unique h.positive p h.right
      omega
    grind
  simp [bandOK,v,show kRank I j ≠ (box I 0).a by omega,
    show kRank I j ≠ (box I 0).b by omega]

def onRow (ok : I.Legal) (s : Letter I) (σ : Bool) (u : Strand I) : Bool :=
  match s.1 with
  | some j => decide (j+u.1.toNat ≤ H I) && up I σ (shift j u)
  | none => bandRead ok s σ false u && bandRead ok s σ true u

theorem onRow_iff (ok : I.Legal) (h : j < lengthY I) (σ : Bool) (u : Strand I) :
    onRow ok ((extract I).seam j) σ u ↔ present I σ (.inr (shift j u)) := by
  unfold onRow
  change (match (extract I).marked j with | some k => _ | none => _) = true ↔ _
  cases e : (extract I).marked j with
  | some k =>
    have eq : k=j := by
      unfold Input.marked at e
      split at e <;> simp_all
    subst k
    simp [present,shift]
  | none =>
    obtain ⟨l,r,_⟩ := quiet h e u.1
    simp only [Bool.and_eq_true,bandRead_eq,present,up_iff]
    exact ⟨fun m => ⟨Nat.le_of_lt r,Frame.each (inner_ok ok σ l r) m.1 m.2⟩,
      fun m => ⟨m.2 1,m.2 2⟩⟩

end Wiring.Phase.Guards.Front
