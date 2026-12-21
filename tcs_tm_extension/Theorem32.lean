import SliceLeaf

/-! Zero-radius solver and phase-compression node theorem for the
existing bit codec. With only one slice the second boundary of the
single evaluated seam is virtual and all its row ports are dead. -/
open Lean.Grind Std RN Unified
namespace Wiring.Phase.Guards.Front
open Unified.Rails.Endpoint Wiring.RealAxis
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {F : Rank.Format} {σ : Bool}
open Wiring.Phase.Slices DAG
variable {s : Bits.Stream}

def plan (I : Instance) : Plan (Letter I) :=
  if H I = 0 then .seam ((extract I).seam 0) else (extract I).build (H I)

def nodeLimit (I : Instance) :=
  let g := extract I
  let n := H I
  1 + min (2*n) ((g.runs n).length * (2*(2*steps n+281)*70^(g.D n)+4))

theorem plan_spec (I : Instance) :
    (plan I).trace = (extract I).word 0 (lengthY I) ∧ (plan I).cost ≤ nodeLimit I := by
  by_cases e : H I=0
  · simp [plan,e,lengthY,Plan.trace,Input.word,Plan.cost,nodeLimit]
  have z := (extract I).build_ok (H I)
  rw [plan,ite_eq_right e,lengthY,Nat.max_eq_right (by omega)]
  exact ⟨z.1,Nat.le_trans z.2 (Nat.le_add_left ..)⟩

def answerState (ok : I.Legal) (σ : Bool) :=
  Slices.evaluate (g:=extract I) (rowList I) (leaf ok σ) (plan I)

theorem answerState_ok (ok : I.Legal) (σ : Bool) :
    Slices.Valid (network I σ) 0 (lengthY I) (answerState ok σ) :=
  evaluate_ok (g:=extract I) (rows_full I) (leaf ok σ) (leaf_ok ok σ)
    (plan I) (plan_spec I).1 (by unfold lengthY; omega)

abbrev Output := Nat × Bool

def solve (ok : I.Legal) (σ : Bool) : Output :=
  let st := answerState ok σ
  (finalCount (rowList I) st,finalReach st)

def solveBits (σ : Bool) (s : Bits.Stream) : Option Output := do
  let I ← readBits3 s
  if h : Classify.legal I then some (solve ((Classify.legal_iff I).mp h) σ) else none

def Correct (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K] (I : Instance) (σ : Bool) (out : Output) : Prop :=
  Margin.Components (tracks (K:=K) I σ) out.1 ∧
    (out.2 = true ↔ SameComponentD (tracks I σ) (embedPointD (K:=K) I.source)
      (embedPointD I.target))

theorem solve_ok (complete : CompleteD K) (ok : I.Legal) (σ : Bool) :
    Correct K I σ (solve ok σ) := by
  obtain ⟨count,read⟩ := (answerState_ok ok σ).result (rows_full I)
  rw [full_span] at count read
  obtain ⟨a,b⟩ := root_geometry ok complete σ count
  exact ⟨a,read.trans b⟩

theorem no_answer (s : Bits.Stream) (σ : Bool) :
    solveBits σ s = none ↔ ¬ ∃ I, readBits3 s = some I ∧ I.Legal := by
  cases e : readBits3 s with
  | none => simp [solveBits,e]
  | some I =>
    by_cases h : Classify.legal I
    · simp [solveBits,e,h,(Classify.legal_iff I).mp h]
    exact by simp [solveBits,e,h,← Classify.legal_iff]

theorem phase_compression (complete : CompleteD K) (decoded : readBits3 s = some I)
    (ok : I.Legal) (σ : Bool) :
    solveBits σ s = some (solve ok σ) ∧ Correct K I σ (solve ok σ) ∧
    ((extract I).runs (H I)).length ≤ cap I ∧ (plan I).cost ≤ nodeLimit I ∧
    (ports (rowList I)).length = 2*I.body.words.length+2 ∧
    (hubs (rowList I)).length = 3*I.body.words.length+2 := by
  refine ⟨?_,solve_ok complete ok σ,(guard_certificate decoded ok).2.1,(plan_spec I).2,?_,?_⟩
  · simp [solveBits,decoded,(Classify.legal_iff I).mpr ok]
  · simp [ports_size,rowList]
  simp [hubs_size,rowList]

end Wiring.Phase.Guards.Front
