import Unified.PromiseReadBound

/-! Polynomial bounds for the graph identifiers and the rational
coordinates passed to elementary tests, for an arbitrary input stream.
A Turing-machine bit-cost simulation remains a separate argument. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Upper

open Wiring
attribute [local instance] Semiring.natCast Ring.intCast
variable {n m : Nat} {q r : Rat} {a b : Int}

open Bits
variable {s : Stream} {I : Instance} {a b : VecD Rat 3}

theorem raw_bound (h : readBits3 s = some I) (i : Fin 3)
    (m : q ∈ I.body.diagram.cuts i) : Small (4*s.length+4) q :=
  axis_small (read_charge h i) (input_bound h i).1 (input_bound h i).2.1 m

theorem slide_bound (h : readBits3 s = some I) (i : Fin 3)
    (m : q ∈ walls I.body i) : Small (4*s.length+5) q := by
  simp only [walls,shiftedD,slideD,List.mem_append,List.mem_map] at m
  rcases m with ⟨z,l,rfl⟩ | ⟨z,l,rfl⟩
  · exact ((raw_bound h i l).sub Small.one).mono (by omega)
  exact ((raw_bound h i l).add Small.one).mono (by omega)

theorem vertex_bound (h : readBits3 s = some I) (p : a ∈ vertices I)
    (i : Fin 3) : Small (8*s.length+12) (a i) := by
  simp only [vertices,List.mem_cons] at p
  rcases p with rfl|rfl|m
  · exact (input_bound h i).2.2.1.mono (by omega)
  · exact (input_bound h i).2.2.2.mono (by omega)
  have l : a i ∈ samplesD (walls I.body i) := (tuples_memD _ _).mp m i
  exact (sample_small (fun _ r => slide_bound h i r) l).mono (by omega)

theorem window_bound (h : readBits3 s = some I) (p : a ∈ vertices I) (i : Fin 3)
    (x : q ∈ windowD I.body.diagram.cuts a 1 i) : Small (8*s.length+13) q := by
  simp only [windowD,List.mem_cons] at x
  rcases x with rfl|rfl|m
  · exact ((vertex_bound h p i).sub Small.one).mono (by omega)
  · exact ((vertex_bound h p i).add Small.one).mono (by omega)
  exact (raw_bound h i m).mono (by omega)

theorem cube_bound (h : readBits3 s = some I) (p : a ∈ vertices I)
    (u : b ∈ samplePointsD (windowD I.body.diagram.cuts a 1)) (i : Fin 3) :
    Small (16*s.length+28) (b i) := by
  have l : b i ∈ samplesD (windowD I.body.diagram.cuts a 1 i) := (tuples_memD _ _).mp u i
  exact (sample_small (fun _ r => window_bound h p i r) l).mono (by omega)

def FitsRat (n : Nat) (q : Rat) := q.num.natAbs ≤ 2^n ∧ q.den ≤ 2^n

theorem indices (h : readBits3 s = some I) :
    (nodes I).size ≤ 2^(6*s.length+26) ∧
    (∀ i, (slid I.body i).size + 2 ≤ 2^(s.length+4)) ∧
    (∀ a, (cube I.body a).size ≤ 2^(6*s.length+24)) := by
  refine ⟨?_,?_,?_⟩
  · rw [(nodes_spec I).1,← linear_depth]
    exact graph_count I (read_charge h)
  · intro i
    rw [(slid_spec I.body i).1]
    exact (ranges (a:=I.source) I.body (read_charge h) i).1
  intro a
  rw [(cube_spec _ a).1,show 6*s.length+24=6*(s.length+4) by omega]
  exact cube_count _ _ (read_charge h)

theorem coordinates (h : readBits3 s = some I) :
    (∀ i j, j < (slid I.body i).size →
      FitsRat (4*s.length+5) ((slid I.body i).fetch j)) ∧
    ∀ u, u < (nodes I).size →
      let p := (nodes I).fetch u
      (∀ i, FitsRat (8*s.length+12) (p i)) ∧
      ∀ v, v < (cube I.body p).size →
        ∀ i, FitsRat (16*s.length+28) ((cube I.body p).fetch v i) := by
  refine ⟨fun i _ m => (slide_bound h i ((slid_spec I.body i).has m)).reduced,?_⟩
  intro u l
  have p := (nodes_spec I).has l
  exact ⟨fun i => (vertex_bound h p i).reduced,
    fun _ m i => (cube_bound h p ((cube_spec _ _).has m) i).reduced⟩

end Upper

end Endpoint
end Rails
end Unified
