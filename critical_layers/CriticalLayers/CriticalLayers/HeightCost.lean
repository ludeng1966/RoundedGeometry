import CriticalLayers.HeightEncode

/-! The product gives the exact number of messages for a fixed numerical
matrix. A single grid family with fixed pins and field witnesses sharpness. -/
open Lean.Grind Std RN
namespace CriticalLayers.Profile
open Station FiltrationCode
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {n : Nat} {H : Matrix K n} {B : Bits n} {i j k : Fin n} {r : K} {full : Bool}
variable [DecidableLE K] [DecidableLT K] [DecidableEq K]
variable {z : K × Fin n}


variable {q d : Nat}

def fill (full : Bool) (B : Bits n) : Bits n := fun i j =>
  if full=false ∧ i=j then true else B i j

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] [DecidableLT K] [DecidableEq K] in
theorem fill_standard (full : Bool) (ok : Coherent H B) :
    Standard H full (fill full B) := by
  have e {r} (i j) : link H B r i j → link H (fill full B) r i j := by
    unfold link within fill
    split <;> grind
  have alt {r} (i j) (h : link H (fill full B) r i j) : i=j ∨ link H B r i j := by
    unfold link within fill at *
    split at h <;> grind
  refine ⟨⟨?_,?_⟩,fun h i => by simp [fill,h]⟩
  · intro t nt i j h
    rcases alt i j h with eq|m
    · subst j; exact h
    exact e j i (ok.rev nt m)
  intro t nt i j k h v
  rcases alt i j h with eq|m
  · subst j; exact v
  rcases alt j k v with eq|p
  · subst k; exact h
  exact e i k (ok.join nt m p)

def CanRecover (H : Matrix K n) (full : Bool) (q : Nat) :=
  ∃ f : Fin q → Bits n, ∀ B, Coherent H B → ∃ m,
    ∀ i j, (full=true ∨ i≠j) → f m i j = B i j

def CanQuery (H : Matrix K n) (full : Bool) (q : Nat)
    (build : Bits n → VecD K d → Prop) (p : Fin n → VecD K d) :=
  ∃ f : Fin q → K → Fin n → Fin n → Prop, ∀ B, Coherent H B → ∃ m,
    ∀ t, 0 ≤ t → ∀ i j, (full=true ∨ i≠j) →
      (f m t i j ↔ ArcD (SafeMargin (build B) t) (p i) (p j))

variable (g : Good H)
include g

theorem recover_iff (full : Bool) (q : Nat) :
    CanRecover H full q ↔ cost H full ≤ q := by
  classical
  obtain ⟨A⟩ := completion_count g full
  constructor
  · rintro ⟨f,h⟩
    have get (z : Completion H full) := h z.val z.property.1
    apply size_bound A (fun z => Classical.choose (get z))
    intro p s eq
    apply Subtype.ext
    funext i j
    by_cases m : full=true ∨ i≠j
    · rw [← Classical.choose_spec (get p) i j m,← Classical.choose_spec (get s) i j m,eq]
    have n : full=false := by grind
    have e : i=j := by grind
    rw [e,p.property.2 n,s.property.2 n]
  intro bound
  obtain ⟨B,h⟩ := (Good.exists_bits g.nonneg).mpr g
  obtain ⟨send,read,inv⟩ := alphabet A ⟨_,fill_standard full h⟩ bound
  refine ⟨fun k => (read k).val,?_⟩
  intro B ok
  refine ⟨send ⟨_,fill_standard full ok⟩,?_⟩
  intro i j ne
  dsimp only
  rw [inv]
  change fill full B i j = B i j
  unfold fill; split <;> grind

theorem query_iff {build : Bits n → VecD K d → Prop} {p : Fin n → VecD K d}
    (h : ∀ B, Coherent H B → Realizes H B (build B) p) :
    CanQuery H full q build p ↔ cost H full ≤ q := by
  classical
  rw [← recover_iff g]
  constructor
  · rintro ⟨f,m⟩
    refine ⟨fun z i j => decide (f z (H i j) i j),?_⟩
    intro B w
    obtain ⟨z,gz⟩ := m B w
    refine ⟨z,?_⟩
    intro i j ne
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff,gz _ (g.nonneg _ _) i j ne,h B w _ (g.nonneg _ _)]
    unfold link within
    grind
  rintro ⟨f,m⟩
  refine ⟨fun z => link H (f z),?_⟩
  intro B w
  obtain ⟨z,gz⟩ := m B w
  refine ⟨z,?_⟩
  intro t nt i j ne
  dsimp only
  simp only [h B w t nt,link,gz _ _ ne]

theorem sharp (complete : CompleteD K) :
    ∃ (lo hi : VecD K (n+1)) (W : CutsD K (n+1)) (p : Fin n → VecD K (n+1))
        (c : VecD K (n+1) → K) (build : Bits n → VecD K (n+1) → Prop),
      (∀ i j, p i = p j → i=j) ∧
      (∀ B, OnGrid W (build B) ∧ (∀ x, build B x → InsideBoxD lo hi x) ∧
        FieldOf (build B) c ∧ (Realizes H B (build B) p ↔ Tests H B)) ∧
      ∀ full q, CanQuery H full q build p ↔ cost H full ≤ q := by
  obtain ⟨lo,hi,W,p,c,build,inj,geom,ok⟩ := universal complete H g.nonneg
  refine ⟨lo,hi,W,p,c,build,inj,fun B => ⟨(geom B).1,(geom B).2.1,(geom B).2.2,
    (ok B).1.trans (tests_iff g.nonneg).symm⟩,?_⟩
  exact fun _ _ => query_iff g (fun B => (ok B).1.mpr)

theorem bound (complete : CompleteD K) (full : Bool) :
    cost H full ≤ Solver.alphabetSize n full := by
  obtain ⟨_,_,_,p,c,build,_,geom,ok⟩ := sharp g complete
  have h : Recovery K n (Solver.alphabetSize n full) full := by
    cases full
    · exact off_upper (Nat.le_refl _)
    · exact full_upper (Nat.le_refl _)
  obtain ⟨f,read⟩ := h
  classical
  apply (ok full _).mp
  refine ⟨fun m t i j => ∃ nt, f _ p c m ⟨t,nt⟩ i j,?_⟩
  intro B _
  obtain ⟨m,q⟩ := read _ p c (build B) (geom B).2.2.1
  exact ⟨m,fun t nt i j ne =>
    ⟨fun ⟨_,w⟩ => (q ⟨t,nt⟩ i j ne).mp w,fun w => ⟨nt,(q ⟨t,nt⟩ i j ne).mpr w⟩⟩⟩

end CriticalLayers.Profile
