import SliceRead

/-! A single directed ownership test must succeed in all three
coordinates. Interior contact instead allows at most one unit gap. -/
open Lean.Grind Std RN Unified
namespace Wiring.Phase.Guards.Front
open Unified.Rails.Endpoint Wiring.RealAxis
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {F : Rank.Format} {σ : Bool}
open Wiring.Phase.Slices
variable {s : Letter I} {u v : Strand I} {j : Nat}

structure Cross where
  overlap : Bool
  near : Bool
  owns : Bool

def meeting (x y : Seg) : Cross := ⟨RN.overlap x y,RN.near x y,RN.owns x y⟩

def decodeCross (d e p q : Int) : Cross :=
  let overlap := decide (d ≤ 0) && decide (e ≤ 0)
  ⟨overlap,decide (d ≤ 1) && decide (e ≤ 1),
    overlap || (e == 1 && q == 0) || (d == 1 && p == 0)⟩

theorem decodeCross_eq (x y : Seg) :
    decodeCross (cmp x.a y.b) (cmp y.a x.b) (x.a%2) (x.b%2) = meeting x y := by
  have a (i j) : decide (cmp i j ≤ 0) = decide (i ≤ j) := by
    apply Bool.eq_iff_iff.mpr; simp [Clip.cmp_le]
  have b (i j) : decide (cmp i j ≤ 1) = decide (i ≤ j+1) := by
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; unfold cmp; omega
  have c (i j) : (cmp i j == 1) = (j+1 == i) := by
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; unfold cmp; omega
  simp only [decodeCross,meeting,a,b,c]
  rfl

def readCross (ok : I.Legal) (s : Letter I) (z : Bool) (u v : Strand I) :=
  let l := lowKey ok z u
  let h := highKey ok z u
  decodeCross (s.2.2.2 l (highKey ok z v)) (s.2.2.2 (lowKey ok z v) h)
    (s.2.2.1 l).1 (s.2.2.1 h).1

theorem readCross_eq (ok : I.Legal) (j : Nat) (z : Bool) (u v : Strand I) :
    readCross ok ((extract I).seam j) z u v =
    meeting (brick I (shift j u) (axisNo z)) (brick I (shift j v) (axisNo z)) := by
  have l (t : Strand I) : (lowKey ok z t).1.val.axis = box I (axisNo z) := rfl
  have h (t : Strand I) : (highKey ok z t).1.val.axis = box I (axisNo z) := rfl
  simp only [readCross,Input.seam,l,h,↓reduceIte,low_read,high_read,decodeCross_eq]

def along (k : Int) (p q : Bool) :=
  let a := k+p.toNat
  let b := k+q.toNat
  meeting ⟨a,a⟩ ⟨b,b⟩

theorem along_even (k : Int) (p q : Bool) : along (k%2) p q = along k p q := by
  have e (n : Nat) : (k%2+n)%2=(k+n)%2 := by omega
  have d (x y : Nat) : cmp (k%2+x) (k%2+y) = cmp (k+x) (k+y) := by unfold cmp; omega
  simp only [along,← decodeCross_eq,d,e]

def tripleCross (ok : I.Legal) (s : Letter I) (u v : Strand I) :=
  Frame.triple (along s.2.1 u.1 v.1) (readCross ok s false u v) (readCross ok s true u v)

theorem tripleCross_eq (ok : I.Legal) (j : Nat) (u v : Strand I) (t : Fin 3) :
    tripleCross ok ((extract I).seam j) u v t =
      meeting (brick I (shift j u) t) (brick I (shift j v) t) := by
  refine Frame.each (P:=fun i => tripleCross ok ((extract I).seam j) u v i =
    meeting (brick I (shift j u) i) (brick I (shift j v) i)) ?_
    (readCross_eq ok j false u v) (readCross_eq ok j true u v) t
  change along ((kRank I j)%2) u.1 v.1 =
    meeting ⟨kRank I (j+u.1.toNat),kRank I (j+u.1.toNat)⟩
      ⟨kRank I (j+v.1.toNat),kRank I (j+v.1.toNat)⟩
  rw [along_even]
  simp only [along,rank_def,Int.natCast_add,Int.add_assoc]

def edgeRead (ok : I.Legal) (s : Letter I) (σ : Bool) (u v : Strand I) : Bool :=
  let C := tripleCross ok s u v
  let D := tripleCross ok s v u
  if σ then
    decide (∀ t, (C t).near) &&
      decide (∀ i j, ¬ (C i).overlap → ¬ (C j).overlap → i = j)
  else decide (∀ t, (C t).owns) || decide (∀ t, (D t).owns)

theorem edgeRead_iff (ok : I.Legal) (j : Nat) (σ : Bool) (u v : Strand I) :
    edgeRead ok ((extract I).seam j) σ u v ↔
      touch σ (brick I (shift j u)) (brick I (shift j v)) := by
  rw [touch_spec]
  cases σ <;> simp only [edgeRead,contactP,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,tripleCross_eq,meeting]

end Wiring.Phase.Guards.Front
