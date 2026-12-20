import RN32Proof.ShiftBands
import RN32Proof.RationalBase

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {W : CutsD K d} {w : List K} {x y z : K}

attribute [local instance] Semiring.natCast Ring.intCast

def RatValueD (x : K) := ∃ v : Rat, ratLineD v = x
def RatCutsD (W : CutsD K d) := ∀ i, ∀ a ∈ W i, RatValueD a
def RatVertexD (p : VecD K d) := ∀ i, RatValueD (p i)

theorem rat_subD (a b : Rat) :
    ratLineD (K:=K) (a-b) = ratLineD a - ratLineD b := by
  have h := (rationalLineD (K:=K)).add (a-b) b
  rw [show a-b+b = a by grind] at h
  grind

theorem rat_halfD (a : Rat) :
    ratLineD (K:=K) (a/2) = ratLineD a / 2 := by
  have h := (rationalLineD (K:=K)).add (a/2) (a/2)
  rw [show a/2+a/2 = a by grind] at h
  grind

theorem RatValueD.zero : RatValueD (0:K) := ⟨0,rationalLineD.zero⟩

theorem RatValueD.one : RatValueD (1:K) := by
  have h := ratFractionD (K:=K) 1 1 (by decide)
  rw [Ring.intCast_one] at h
  exact ⟨_,by rw [Semiring.mul_one] at h; exact h⟩

theorem RatValueD.add (a : RatValueD x) (b : RatValueD y) : RatValueD (x+y) := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  exact ⟨a+b,(rationalLineD.add a b).symm⟩

theorem RatValueD.sub (a : RatValueD x) (b : RatValueD y) : RatValueD (x-y) := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  exact ⟨a-b,rat_subD a b⟩

theorem RatValueD.half (a : RatValueD x) : RatValueD (x/2) := by
  obtain ⟨a,rfl⟩ := a
  exact ⟨a/2,rat_halfD a⟩

theorem RatValueD.dyadic (a : Int) : RatValueD (dyadicD (K:=K) a) :=
  ⟨_,(rationalLineD.units a).symm⟩

theorem RatCutsD.shift (h : RatCutsD W) (r : RatValueD x) : RatCutsD (shiftedD W x) := by
  intro i a ha
  rcases List.mem_append.mp ha with l|u
  · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp l
    exact (h i _ hb).sub r
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp u
  exact (h i _ hb).add r

theorem RatCutsD.samples (h : RatCutsD W) {x : VecD K d} (hx : x ∈ samplePointsD W) :
    RatVertexD x := by
  intro i
  have m : x i ∈ samplesD (W i) := (tuples_memD _ _).mp hx i
  simp only [samplesD,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map] at m
  rcases m with e|((v|⟨a,ha,e⟩)|⟨a,ha,e⟩)|⟨a,ha,b,hb,e⟩
  · rw [e]; exact .zero
  · exact h i _ v
  · rw [← e]; exact (h i a ha).sub .one
  · rw [← e]; exact (h i a ha).add .one
  · rw [← e]; exact ((h i a ha).add (h i b hb)).half

theorem OnGrid.rational_path (g : OnGrid W S) (wq : RatCutsD W)
    (vp : RatVertexD p) (vq : RatVertexD q) (h : SameComponentD S p q) :
    VertexPathD RatVertexD S p q := by
  apply g.vertices _ vp vq h.ends.1 h.ends.2 h.colours
  intro x
  obtain ⟨v,hv,c⟩ := sample_cellD W x
  exact ⟨v,wq.samples hv,c⟩

/-- A single polygonal path, all its vertices in the image of the rational
embedding, and all its points safe for every smaller closed radius. -/
theorem limit_rationalD (complete : CompleteD K) (g : OnGrid W S) (box : BoxBoundD S)
    (wq : RatCutsD W) (vp : RatVertexD p) (vq : RatVertexD q)
    {r : K} (pos : 0 < r) (rv : RatValueD r) (h : LowerPathsD S p q r) :
    VertexPathD RatVertexD (AllLowerD S r) p q := by
  rw [show AllLowerD S r = SafeOpenD S r from
    funext fun _ => propext (safe_open_iff_lower pos).symm]
  exact (g.open_grid pos).rational_path (wq.shift rv) vp vq
    (lower_to_connectedD complete box pos h)

end RN
