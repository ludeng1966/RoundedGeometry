import Theorem32Full

/-! Practical reporting path. This evaluates cached rows and the
certified budget without interpreting every serial arithmetic cell. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}

structure Stats where
  slices : Nat
  runs : Nat
  levels : Nat
  nodes : Nat
  bound : Nat
  deriving Repr

def stats (s : Bits.Stream) (I : Instance) : Stats :=
  let g := extract I
  let n := H I
  let r := g.runs n
  let d := g.height r
  let m := (plan I).cost
  ⟨n+1,r.length,d,m,bitMax s.length m⟩

def report (s : Bits.Stream) (σ : Bool) : Option (Output × Stats) := do
  let I ← readBits3 s
  if Classify.legal I then some (cached I σ,stats s I) else none

theorem report_exact (s : Bits.Stream) (σ : Bool) :
    (report s σ).map Prod.fst = (runBits σ s).1 := by
  rw [run_exact]
  cases h : readBits3 s with
  | none => simp [report,cachedBits,h]
  | some I => cases e : Classify.legal I <;> simp [report,cachedBits,h,e]

theorem report_bounds {out : Output} {z : Stats} (e : report s σ = some (out,z)) :
    ∃ I, readBits3 s = some I ∧ I.Legal ∧ z.slices = Hs I ∧ z.runs = spans I ∧
      z.levels = depth I ∧ z.nodes = Front.nodes s I ∧ z.nodes ≤ 571*volume I ∧
      bitCharge σ s ≤ z.bound ∧ z.bound ≤ volume I * polynomial s.length := by
  obtain ⟨I,h,v⟩ := Option.bind_eq_some_iff.mp e
  by_cases b : Classify.legal I
  · rw [ite_eq_left b] at v
    cases Option.some.inj v
    have ok := (Classify.legal_iff _).mp b
    refine ⟨I,h,ok,rfl,rfl,rfl,(nodes_eq h ok).symm,plan_volume I,charge_ok h ok σ,?_⟩
    exact bill_volume I s.length
  rw [ite_eq_right b] at v
  contradiction

end Wiring.Phase.Guards.Front.Cost
