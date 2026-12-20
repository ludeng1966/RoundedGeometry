import Unified.Selector
import RN32Proof.Bands

/-!
Minimal axis events, even for zero-width clips or intervals extending past
overflow. Only the part between the two endpoint ranks is enumerated.
Repeating a boundary that is itself a midpoint changes no stratum.
-/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
attribute [local instance] Semiring.natCast Ring.intCast
variable {F : Rank.Format} {x : Rat} {i j : Int}

def eventIndices (F : Rank.Format) (l h : Rat) : List Int :=
  let a := index F l
  let b := index F h
  (List.range (b-a).toNat).map fun j : Nat => a+(j:Int)

def axisCuts (F : Rank.Format) (l h : Rat) :=
  l :: h :: (eventIndices F l h).map (cut F)

theorem events_exact (F : Rank.Format) (l h : Rat) (i : Int) :
    i ∈ eventIndices F l h ↔ extended F l ≤ i ∧ i < extended F h := by
  simp only [eventIndices,index_eq,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨_,a,rfl⟩; omega
  intro g
  exact ⟨(i-extended F l).toNat,by omega,by omega⟩

theorem axis_exact (F : Rank.Format) (l h c : Rat) :
    c ∈ axisCuts F l h ↔ c=l ∨ c=h ∨
    ∃ i, -limit F-1 ≤ i ∧ i ≤ limit F ∧ l < cut F i ∧ cut F i < h ∧ c=cut F i := by
  simp only [axisCuts,List.mem_cons,List.mem_map,events_exact]
  obtain ⟨a,_,lo⟩ := extended_spec F l
  obtain ⟨_,b,hi⟩ := extended_spec F h
  constructor
  · rintro (e|e|⟨i,⟨m,n⟩,rfl⟩)
    · exact .inl e
    · exact .inr (.inl e)
    have u := (lo i (by omega) (by omega)).mpr m
    have v : ¬ left F h i = true := fun z => by
      have := (hi i (by omega) (by omega)).mp z; omega
    rw [left_iff] at u v
    by_cases s : cut F i = l
    · exact .inl s
    by_cases t : cut F i = h
    · exact .inr (.inl t)
    exact .inr (.inr ⟨i,by omega,by omega,by grind,by grind,rfl⟩)
  rintro (e|e|⟨i,m,n,g,k,rfl⟩)
  · exact .inl e
  · exact .inr (.inl e)
  have aa := (lo i m n).mp ((left_iff ..).mpr (Or.inl g))
  have zz : ¬ extended F h ≤ i := by rw [← hi i m n,left_iff]; grind
  exact .inr (.inr ⟨i,⟨aa,by omega⟩,rfl⟩)

theorem cut_mem {l h : Rat} {i : Int} (v : -limit F-1 ≤ i) (b : i ≤ limit F)
    (a : ratLineD (K:=K) l ≤ RealAxis.wall (unitOf K F) F i)
    (z : RealAxis.wall (unitOf K F) F i ≤ ratLineD h) :
    RealAxis.wall (unitOf K F) F i ∈ (axisCuts F l h).map ratLineD := by
  rw [← lift_cut] at a z ⊢
  rw [rationalLineD.order] at a z
  apply List.mem_map.mpr
  refine ⟨cut F i,(axis_exact ..).mpr ?_,rfl⟩
  by_cases e : cut F i = l
  · exact .inl e
  by_cases f : cut F i = h
  · exact .inr (.inl f)
  exact .inr (.inr ⟨i,v,b,by grind,by grind,rfl⟩)

theorem same_round {l h : Rat} {a b : K}
    (s : SameBand ((axisCuts F l h).map ratLineD) a b)
    (g : ratLineD l ≤ a ∧ a ≤ ratLineD h) :
    (ratLineD l ≤ b ∧ b ≤ ratLineD h) ∧
    ∀ i, Frame.Rounds (unitOf K F) F a i → Frame.Rounds (unitOf K F) F b i := by
  have low := (s _ (List.mem_map.mpr ⟨l,List.mem_cons_self ..,rfl⟩)).2.mp g.1
  have high := (s _ (List.mem_map.mpr ⟨h,List.mem_cons_of_mem _ (List.mem_cons_self ..),rfl⟩)).1.mp g.2
  have cmp (i : Int) (v : -limit F-1 ≤ i) (u : i ≤ limit F) :
      let w := RealAxis.wall (unitOf K F) F i
      (a ≤ w ↔ b ≤ w) ∧ (w ≤ a ↔ w ≤ b) := by
    by_cases x : ratLineD l ≤ RealAxis.wall (unitOf K F) F i
    · by_cases y : RealAxis.wall (unitOf K F) F i ≤ ratLineD h
      · exact s _ (cut_mem v u x y)
      grind
    grind
  refine ⟨⟨low,high⟩,fun i h => ⟨h.1,?_⟩⟩
  have fin : -limit F ≤ i ∧ i ≤ limit F := h.1
  have r := cmp (i-1) (by omega) (by omega)
  have j := cmp i (by omega) (by omega)
  have cell := h.2
  unfold RealAxis.Cell at *
  grind

end Unified
