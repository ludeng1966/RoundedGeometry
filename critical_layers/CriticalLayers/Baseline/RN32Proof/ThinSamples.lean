import RN32Proof.SampleLift

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {V : CutsD Rat d} {a b : VecD Rat d} {f : VecD Rat d → Bool} {u v : Rat}

/-- Retain the last sample from each sign class. -/
def sameBandB (l : List Rat) (a b : Rat) : Bool :=
  l.all fun z => decide ((a ≤ z ↔ b ≤ z) ∧ (z ≤ a ↔ z ≤ b))

def uniqueBandsD (l : List Rat) : List Rat → List Rat
  | [] => []
  | x::xs =>
    let tail := uniqueBandsD l xs
    if tail.any (sameBandB l x) then tail else x::tail

def thinPointsD (V : CutsD Rat d) :=
  tuplesD fun i => uniqueBandsD (V i) (samplesD (V i))

theorem unique_bandD (l xs : List Rat) (x : Rat) (hx : x ∈ xs) :
    ∃ y ∈ uniqueBandsD l xs, SameBand l x y := by
  induction xs with
  | nil => simp at hx
  | cons z zs ih =>
    simp only [uniqueBandsD]
    rcases List.mem_cons.mp hx with rfl|hx
    · split
      · rename_i h
        obtain ⟨y,hy,s⟩ := List.any_eq_true.mp h
        exact ⟨y,hy,by simpa only [sameBandB,List.all_eq_true,decide_eq_true_eq,SameBand] using s⟩
      · exact ⟨_,List.mem_cons_self ..,fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩
    obtain ⟨y,hy,h⟩ := ih hx
    split
    · exact ⟨y,hy,h⟩
    · exact ⟨y,List.mem_cons_of_mem _ hy,h⟩

theorem thin_sampleD (V : CutsD Rat d) (x : VecD K d) :
    ∃ y ∈ thinPointsD V, SameCellD (embedCutsD V) x (embedPointD y) := by
  obtain ⟨z,hz,c⟩ := rational_sampleD V x
  let e := fun i => unique_bandD (V i) (samplesD (V i)) (z i)
    ((tuples_memD _ _).mp hz i)
  let y := fun i => Classical.choose (e i)
  have u := fun i => Classical.choose_spec (e i)
  refine ⟨y,(tuples_memD _ _).mpr (fun i => (u i).1),?_⟩
  intro i a ha
  have old := c i a ha
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
  have eq : (z i ≤ w ↔ y i ≤ w) ∧ (w ≤ z i ↔ w ≤ y i) := (u i).2 w hw
  unfold embedPointD at *
  simp only [rationalLineD.order] at old ⊢
  exact ⟨old.1.trans eq.1,old.2.trans eq.2⟩

/-- In addition to the scene cuts, probe the two boundaries of the test
cube. This is essential for a closed test or an equality-only unsafe cell. -/
def windowD (V : CutsD Rat d) (a : VecD Rat d) (u : Rat) : CutsD Rat d :=
  fun i => (a i-u) :: (a i+u) :: V i

theorem window_sampleD (V : CutsD Rat d) (a : VecD Rat d) (u : Rat) (x : VecD K d) :
    ∃ y ∈ thinPointsD (windowD V a u),
      SameCellD (embedCutsD V) x (embedPointD y) ∧
      (BallD (embedPointD a) (ratLineD u) x → BallD a u y) ∧
      (ClosedBallD (embedPointD a) (ratLineD u) x → ClosedBallD a u y) := by
  obtain ⟨y,hy,h⟩ := thin_sampleD (windowD V a u) x
  have cmp (i) : SameBand
      ((embedPointD a i-ratLineD u)::(embedPointD a i+ratLineD u)::embedCutsD V i)
      (x i) (embedPointD y i) := by
    have := h i
    simp only [windowD,embedCutsD,List.map_cons,rat_subD,← rationalLineD.add] at this
    exact this
  refine ⟨y,hy,fun i z hz => cmp i z (by simp [hz]),?_,?_⟩
  · intro b
    apply (ball_liftD (K:=K) a y u).mp
    intro i
    have := cmp i _ (List.mem_cons_self ..)
    have := cmp i _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have := b i
    grind
  intro b
  apply (closed_liftD (K:=K) a y u).mp
  intro i
  have := cmp i _ (List.mem_cons_self ..)
  have := cmp i _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have := b i
  grind

end RN
