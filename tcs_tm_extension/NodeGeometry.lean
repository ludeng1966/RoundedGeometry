import NodeLength

/-! A node table on the real guard stream. A single layout suffices
for both tracks. It can also be built from the letter-free output
of the measured source compiler. -/
open Lean.Grind Std RN Unified
namespace Wiring.Phase.Guards.Front
open Wiring.Phase.Slices DAG Unified.Rails.Endpoint
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {s : Bits.Stream} {σ : Bool}

def circuit (I : Instance) := Graph.build (plan I)

def circuitBits (w : Bits.Stream) : Option Graph.Root := do
  let I ← readBits3 w
  if Classify.legal I then some (circuit I) else none

def replay (I : Instance) (σ : Bool) (r : Graph.Root) : Output :=
  withMemo (faces I) fun f =>
    let single := fastLeaf I σ f (H I) (probeFlag I σ) (extract I).marks
    let u := (r.eval (Graph.summaries (rowList I) single)).getD ⟨[],0⟩
    (finalCount (rowList I) u,finalReach u)

theorem retained (I : Instance) : Graph.Retained (plan I) := by
  unfold plan
  split
  · trivial
  exact Graph.retain_build ..

theorem circuit_size (I : Instance) : (circuit I).code.size = (plan I).cost := by
  simpa [circuit,Graph.build] using Graph.layout_size (retained I) #[] 0

theorem circuit_safe (I : Instance) : (circuit I).Safe (lengthY I) := by
  have a := (Graph.build_ok (rowList I)
    (fastLeaf I false (faces I) (H I) (probeFlag I false) (extract I).marks) (plan I)).1
  rw [(plan_spec I).1,Input.word_length] at a
  exact a

theorem circuit_last (I : Instance) : (circuit I).addr=(circuit I).code.size := by
  have h {α : Type} (P : Plan α) : (Graph.build P).addr=(Graph.build P).code.size := by
    cases P with
    | empty => rfl
    | seam _ | join _ _ => simp [Graph.build,Graph.layout,Graph.append]
    | share p c =>
      cases c with
      | zero => rfl
      | bit b u =>
        simp only [Graph.build,Graph.layout]
        split
        · rfl
        cases u <;> simp [Graph.powers,Graph.append]
  exact h _

theorem replay_ok (ok : I.Legal) (σ : Bool) : replay I σ (circuit I) = solve ok σ := by
  rw [← cached_eq ok]
  simp only [replay,circuit,cached,cachedState,withMemo_eq,(Graph.build_ok _ _ _).2.2]

theorem circuit_read (h : readBits3 s = some I) (ok : I.Legal) :
    circuitBits s = some (circuit I) ∧
    Graph.build (Cost.makePlan (Cost.width s.length) (extract I) (H I)).1 = circuit I := by
  constructor
  · simp [circuitBits,h,(Classify.legal_iff _).mpr ok]
  rw [(Cost.compiler_ok h ok).1,circuit,Graph.build,Graph.build,Graph.without_letters]

theorem circuit_reject (s : Bits.Stream) :
    circuitBits s=none ↔ ¬∃I,readBits3 s=some I ∧ I.Legal := by
  cases h : readBits3 s with
  | none => simp [circuitBits,h]
  | some I =>
    cases a : Classify.legal I <;> simp [circuitBits,h,← Classify.legal_iff,a]

theorem circuit_bits (h : readBits3 s = some I) (ok : I.Legal) :
    (circuit I).code.size < 2^(s.length+2) ∧ lengthY I < 2^(s.length+2) := by
  obtain ⟨u,v⟩ := Cost.y_bound h ok
  have e := (plan_spec I).2
  dsimp only [nodeLimit] at e
  rw [circuit_size,Nat.pow_succ]
  omega

theorem circuit_correct (complete : CompleteD K) (h : readBits3 s=some I) (ok : I.Legal) :
    let r := circuit I
    circuitBits s=some r ∧ r.Safe (lengthY I) ∧ r.addr=r.code.size ∧
    r.code.size = nodes s I ∧ r.code.size ≤ 571*Cost.volume I ∧
    ∀ σ, (Cost.runBits σ s).1=some (replay I σ r) ∧ Correct K I σ (replay I σ r) := by
  refine ⟨(circuit_read h ok).1,circuit_safe I,circuit_last I,
    (circuit_size I).trans (nodes_eq h ok).symm,?_,?_⟩
  · rw [circuit_size];exact Cost.plan_volume I
  intro σ
  rw [replay_ok ok]
  exact ⟨(Cost.run_ok h ok σ).1,solve_ok complete ok σ⟩

end Wiring.Phase.Guards.Front
