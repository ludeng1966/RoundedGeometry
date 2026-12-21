import PhasePoly

/-! Theorem 3.2 on the bit codec of RoundedGeometry 2.4. The clock
is the explicit source-level record/bit-cell model of PhaseMachine.
All semantic statements concern the physical clip, including ties,
zero-width axes, coincident probes and repeated rows. -/
open Lean.Grind Std RN Unified
namespace Wiring.Phase.Guards.Front
open Unified.Rails.Endpoint Wiring.RealAxis
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {F : Rank.Format} {σ : Bool}
open Cost Slices DAG
variable {s : Bits.Stream}

theorem reject_iff (σ : Bool) (s : Bits.Stream) :
    (runBits σ s).1 = none ↔ ¬ ∃ I, readBits3 s = some I ∧ I.Legal := by
  rw [Cost.run_exact,cachedBits_eq,no_answer]

theorem rejection_cost (σ : Bool) (s : Bits.Stream) (h : (runBits σ s).1 = none) :
    bitCharge σ s ≤ startMax 1 * slot 1 * (s.length+1)^7 :=
  Nat.le_trans (run_none σ ((reject_iff σ s).mp h)).2 (failure_poly.2 _)

theorem decomposition (h : readBits3 s = some I) (ok : I.Legal) :
    let g := extract I
    let m := H I
    (initial (Cost.width s.length) g m).1 = g.runs m ∧ g.maximal 0 m (g.runs m) ∧
    spans I ≤ 28*(1+bands I 0+I.body.words.length*(bands I 1+bands I 2)) ∧
    (∀ r ∈ g.runs m, (g.levelsAt r.start r.seams).Nodup ∧
      ∀ d, d ∈ g.levelsAt r.start r.seams ↔ g.activeSpacing r.start r.seams d) ∧
    (∀ d, depth I ≤ d ↔ ∀ r ∈ g.runs m, (g.levelsAt r.start r.seams).length ≤ d) ∧
    (heightCells (Cost.width s.length) g (g.runs m)).1 = depth I ∧
    depth I ≤ 4*s.length ∧
    stitch (g.split m) = g.word 0 m ∧ SplitAt (Levels (steps m) (depth I)) (g.split m) := by
  obtain ⟨a,b,c⟩ := (extract I).stratification (H I)
  obtain ⟨_,_,u,v,_⟩ := guard_certificate h ok
  exact ⟨(initial_ok h ok (room _)).1,a,span_blocks h ok,b,c,
    (height_cells h ok (room _) (contained I)).1,depth_le h ok,u,v⟩

def nodes (s : Bits.Stream) (I : Instance) :=
  (makePlan (Cost.width s.length) (extract I) (H I)).1.cost

theorem nodes_eq (h : readBits3 s = some I) (ok : I.Legal) :
    nodes s I = (plan I).cost := by
  rw [nodes,(compiler_ok h ok).1,skeletal_cost]

theorem theorem_3_2 (complete : CompleteD K) (h : readBits3 s = some I)
    (ok : I.Legal) (σ : Bool) :
    (runBits σ s).1 = some (solve ok σ) ∧ cachedBits σ s = (runBits σ s).1 ∧
    Correct K I σ (solve ok σ) ∧ (solve ok σ).1 < 2^(2*s.length+3) ∧
    nodes s I ≤ nodeLimit I ∧
    nodes s I ≤ 571 * volume I ∧
    bitCharge σ s ≤ bitMax s.length (nodes s I) ∧
    bitCharge σ s ≤ volume I * (Cost.polynomial 1 * (s.length+1)^11) ∧
    ∀ d, depth I ≤ d → nodes s I ≤ fixedMax s.length d ∧
      bitCharge σ s ≤ bitMax 1 (fixedMax 1 d)*(s.length+1)^13 := by
  rw [nodes_eq h ok]
  exact ⟨(run_ok h ok σ).1,(Cost.run_exact σ s).symm,solve_ok complete ok σ,output_bits h ok σ,
    (plan_spec I).2,plan_volume I,charge_ok h ok σ,degree_bound h ok σ,
    fun _ b => ⟨fixed_depth h ok b,bounded_depth h ok b σ⟩⟩

theorem from_bits (complete : CompleteD K) (σ : Bool) (s : Bits.Stream) :
    match (runBits σ s).1 with
    | none => (¬ ∃ I, readBits3 s = some I ∧ I.Legal) ∧
        bitCharge σ s ≤ startMax 1 * slot 1 * (s.length+1)^7
    | some x => ∃ I, readBits3 s = some I ∧ I.Legal ∧ Correct K I σ x ∧
        nodes s I ≤ 571*volume I ∧ bitCharge σ s ≤ volume I*Cost.polynomial s.length := by
  cases e : (runBits σ s).1 with
  | none => exact ⟨(reject_iff σ s).mp e,rejection_cost σ s e⟩
  | some x =>
    have g : ∃ I, readBits3 s = some I ∧ I.Legal := by
      apply Classical.byContradiction
      intro t
      rw [(reject_iff σ s).mpr t] at e
      contradiction
    obtain ⟨I,h,ok⟩ := g
    have a := theorem_3_2 complete h ok σ
    obtain rfl := Option.some.inj (e.symm.trans a.1)
    exact ⟨I,h,ok,a.2.2.1,a.2.2.2.2.2.1,volume_charge h ok σ⟩

end Wiring.Phase.Guards.Front
