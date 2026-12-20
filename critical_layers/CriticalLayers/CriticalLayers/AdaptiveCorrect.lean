import CriticalLayers.AdaptiveCode

/-! Every integer in the computed range is used. Encoding a decoded
integer gives the same integer. The solver interface reuses the exact
rational reports, and preserves missing paths and zero-height paths. -/
open Lean.Grind Std RN
namespace CriticalLayers.Profile
open Station FiltrationCode
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {n : Nat} {H : Matrix K n} {B : Bits n} {i j k : Fin n} {r : K} {full : Bool}
variable [DecidableLE K] [DecidableLT K] [DecidableEq K]
variable {z : K × Fin n}


omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] [DecidableLE K] [DecidableLT K] [DecidableEq K] in
theorem unchanged (ok : Standard H full B) : fill full B = B := by
  funext i j
  unfold fill
  split
  · next eq => rw [eq.2,ok.2 eq.1]
  rfl

theorem full_range (g : Good H) {t : Nat} (l : t < messages H full) :
    Standard H full (unrank H full t) ∧ rank H full (unrank H full t) = t := by
  have read (Q : Completion H full) : unrank H full (rank H full Q.val) = Q.val :=
    (round_trip g Q.property.1 _).trans (unchanged Q.property)
  obtain ⟨D⟩ := completion_count g full
  have bound (Q : Completion H full) : rank H full Q.val < cost H full := by
    rw [← messages_eq]
    exact smaller g Q.property.1 _
  have unique (Q U : Completion H full) (e : rank H full Q.val = rank H full U.val) : Q=U := by
    apply Subtype.ext
    rw [← read Q,e,read]
  rw [messages_eq] at l
  obtain ⟨Q,e⟩ := fills_alphabet D (fun Q => rank H full Q.val) bound unique t l
  change rank H full Q.val = t at e
  rw [← e,read Q]
  exact ⟨Q.property,rfl⟩

open Solver

def sendLocal (T : Table n) (full : Bool) :=
  rank (heights T) full (flagsOf T)

def reportAt (H : Heights n) (B : Bits n) : Table n :=
  fun i j => restore (H i j) (B i j)

def readLocal (H : Heights n) (full : Bool) (t : Nat) :=
  reportAt H (unrank H full t)

variable {T : Table n} {R : Heights n}

theorem table_properties (w : check T = true) :
    Good (heights T) ∧ Coherent (heights T) (flagsOf T) := by
  obtain ⟨h,r⟩ := (check_iff T).mp w
  have low : ∀ i j, 0 ≤ heights T i j := fun i j => (h i j).1
  have ok := (tests_iff low).mp r
  exact ⟨(Good.exists_bits low).mp ⟨_,ok⟩,ok⟩

theorem local_codec (w : check T = true) (full : Bool) :
    sendLocal T full < messages (heights T) full ∧
      ∀ i j, (full=true ∨ i≠j) →
        readLocal (heights T) full (sendLocal T full) i j = T i j := by
  obtain ⟨g,h⟩ := table_properties w
  refine ⟨smaller g h full,?_⟩
  intro i j ne
  rw [readLocal,sendLocal,round_trip g h]
  have e : fill full (flagsOf T) i j = flagsOf T i j := by unfold fill; split <;> grind
  rw [reportAt,e]
  exact ((check_iff _).mp w).1 i j |>.2

theorem report_eq (g : Good R) (B : Bits n) :
    heights (reportAt R B) = R ∧ flagsOf (reportAt R B) = B ∧
    (∀ i j, sound (reportAt R B i j)) := by
  have w (i j) :
      Solver.value (reportAt R B i j) = R i j ∧ hit (reportAt R B i j) = B i j := by
    unfold reportAt restore
    split <;> simp only [Solver.value,hit] <;> grind
  refine ⟨funext (fun i => funext (fun j => (w i j).1)),
    funext (fun i => funext (fun j => (w i j).2)),?_⟩
  intro i j
  rw [sound,(w i j).1,(w i j).2]
  exact ⟨g.nonneg i j,rfl⟩

theorem local_inverse (g : Good R) {t : Nat} (l : t < messages R full) :
    let T := readLocal R full t
    check T = true ∧ heights T = R ∧ sendLocal T full = t := by
  obtain ⟨ok,e⟩ := full_range g l
  obtain ⟨h,f,v⟩ := report_eq g (unrank R full t)
  dsimp only [readLocal]
  refine ⟨(check_iff _).mpr ⟨v,?_⟩,h,?_⟩
  · rw [h,f]
    exact (tests_iff g.nonneg).mpr ok.1
  rw [sendLocal,h,f]
  exact e

omit [DecidableLE K] [DecidableLT K] [DecidableEq K] in
theorem local_program (complete : CompleteD K) {d : Nat} (dim : 0 < d)
    (P : Unified.Program d) (p : Fin n → VecD Rat d) (full : Bool) :
    let T := answers P p
    sendLocal T full < messages (heights T) full ∧
      ∀ i j, (full=true ∨ i≠j) →
        readLocal (heights T) full (sendLocal T full) i j = T i j :=
  local_codec (check_program complete dim P p) full

end CriticalLayers.Profile
