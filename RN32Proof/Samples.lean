import RN32Proof.CellPaths

open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S : VecD K d → Prop} {p q : VecD K d}
variable {W : CutsD K d} {w : List K} {x y z : K}

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem listBoundsD {α : Type} (L : List α) (P : α → Prop) (f : α → K)
    (lin : ∀ u v : K, u ≤ v ∨ v ≤ u) (rfl' : ∀ x : K, x ≤ x)
    (tr : ∀ x y z : K, x ≤ y → y ≤ z → x ≤ z) :
    (∀ a ∈ L, ¬ P a) ∨ ∃ b ∈ L, P b ∧ ∀ a ∈ L, P a → f a ≤ f b := by
  induction L with
  | nil => exact .inl (by simp)
  | cons c L ih =>
    rcases ih with none|⟨b,bL,hb,g⟩
    · by_cases h : P c
      · exact .inr ⟨c,by simp,h,fun a ha pa => by
          rcases List.mem_cons.mp ha with rfl|ha
          · exact rfl' _
          exact False.elim (none _ ha pa)⟩
      · exact .inl fun a ha => by rcases List.mem_cons.mp ha with rfl|ha; exact h; exact none _ ha
    by_cases h : P c ∧ f b ≤ f c
    · refine .inr ⟨c,by simp,h.1,?_⟩
      intro a ha pa
      rcases List.mem_cons.mp ha with rfl|ha
      · exact rfl' _
      exact tr _ _ _ (g _ ha pa) h.2
    refine .inr ⟨b,by simp [bL],hb,?_⟩
    intro a ha pa
    rcases List.mem_cons.mp ha with rfl|ha
    · exact (lin _ _).resolve_right fun e => h ⟨pa,e⟩
    exact g _ ha pa

theorem belowWallD (w : List K) (x : K) :
    (∀ a ∈ w, ¬ a < x) ∨ ∃ l ∈ w, l < x ∧ ∀ a ∈ w, a < x → a ≤ l :=
  listBoundsD w (fun a => a < x) (fun a => a) (by grind) (by grind) (by grind)

theorem aboveWallD (w : List K) (x : K) :
    (∀ a ∈ w, ¬ x < a) ∨ ∃ u ∈ w, x < u ∧ ∀ a ∈ w, x < a → u ≤ a := by
  rcases listBoundsD w (fun a => x < a) (fun a => -a) (by grind) (by grind) (by grind)
    with none|⟨b,hb,xb,h⟩
  · exact .inl none
  exact .inr ⟨b,hb,xb,fun a ha xa => by have := h _ ha xa; grind⟩

/-- A finite superset of one representative per band. Endpoints, midpoint
samples and tail samples are retained, without sorting or tie assumptions. -/
def samplesD (w : List K) :=
  (0:K) :: (w ++ w.map (· - 1) ++ w.map (· + 1) ++
    w.flatMap fun a => w.map fun b => (a+b)/2)

theorem sample_bandD (w : List K) (x : K) : ∃ y ∈ samplesD w, SameBand w x y := by
  by_cases cut : x ∈ w
  · exact ⟨x,by simp [samplesD,cut],fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩
  have diff (a) (ha : a ∈ w) : a ≠ x := by rintro rfl; exact cut ha
  rcases belowWallD w x with none|⟨l,hl,lx,left⟩
  · rcases aboveWallD w x with empty|⟨u,hu,xu,right⟩
    · refine ⟨0,by simp [samplesD],?_⟩
      intro a ha
      have := none a ha; have := empty a ha; have := diff a ha; grind
    refine ⟨u-1,by simp [samplesD]; exact .inr (.inr (.inl ⟨u,hu,rfl⟩)),?_⟩
    intro a ha
    have := none a ha; have := diff a ha; have := right a ha; grind
  rcases aboveWallD w x with none|⟨u,hu,xu,right⟩
  · refine ⟨l+1,by simp [samplesD]; exact .inr (.inr (.inr (.inl ⟨l,hl,rfl⟩))),?_⟩
    intro a ha
    have := none a ha; have := diff a ha; have := left a ha; grind
  refine ⟨(l+u)/2,?_,?_⟩
  · simp only [samplesD,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inr (.inr ⟨l,hl,u,hu,rfl⟩)
  intro a ha
  have := left a ha; have := diff a ha; have := right a ha; grind

/-- An explicitly finite Cartesian product, used for the effective version. -/
def tuplesD {K : Type} : {n : Nat} → CutsD K n → List (VecD K n)
  | 0, _ => [fun i => Fin.elim0 i]
  | n+1, W => (W 0).flatMap fun a =>
      (tuplesD (n:=n) (fun i => W i.succ)).map fun f => Fin.cases a f

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] in
theorem tuples_memD (W : CutsD K d) (p : VecD K d) :
    p ∈ tuplesD W ↔ ∀ i, p i ∈ W i := by
  induction d with
  | zero =>
    exact ⟨fun _ i => Fin.elim0 i,fun _ => by
      rw [tuplesD,List.mem_singleton]; exact funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [tuplesD,List.mem_flatMap]
    constructor
    · rintro ⟨a,ha,h⟩
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ha
      · exact (ih _ f).mp hf j
    intro h
    refine ⟨p 0,h 0,List.mem_map.mpr ⟨fun j => p j.succ,(ih _ _).mpr (fun j => h _),?_⟩⟩
    funext i
    exact Fin.cases rfl (fun j => rfl) i

def samplePointsD (W : CutsD K d) := tuplesD (fun i => samplesD (W i))

theorem sample_cellD (W : CutsD K d) (x : VecD K d) :
    ∃ y ∈ samplePointsD W, SameCellD W x y := by
  let h := fun i => sample_bandD (W i) (x i)
  exact ⟨fun i => Classical.choose (h i),
    (tuples_memD _ _).mpr (fun i => (Classical.choose_spec (h i)).1),
    fun i => (Classical.choose_spec (h i)).2⟩

end RN
