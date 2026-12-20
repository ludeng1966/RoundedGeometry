import Unified.PromiseSides

/-! An explicit legality check for the star and the two fixed probes.
The shared format, when it exists, is determined by the first axis. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Classify
open Wiring Bits Upper
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {s : Stream} {a b : VecD Rat 3} {i j d : Nat}

open Wiring.Frame

local instance fmtDecide : DecidableEq Rank.Format := by
  rintro ⟨p,l,h,u,v⟩ ⟨q,b,d,e,g⟩
  rw [Rank.Format.mk.injEq]
  infer_instance

local instance guarded (F : Rank.Format) (i : Fin 3) (a : Unified.Gate 3) :
    Decidable (GuardAt F i a) := by
  unfold GuardAt FiniteRank
  infer_instance


def rowOK (F : Rank.Format) : List (Unified.Gate 3) → Bool
  | [a,b] => decide (GuardAt F 1 a ∧ GuardAt F 2 b)
  | _ => false

theorem row_iff (F : Rank.Format) (w : List (Unified.Gate 3)) :
    rowOK F w = true ↔ ∃ a b, w=[a,b] ∧ GuardAt F 1 a ∧ GuardAt F 2 b := by
  match w with
  | [] => simp [rowOK]
  | [_] => simp [rowOK]
  | [_,_] => simp [rowOK,and_assoc]
  | _::_::_::_ => simp [rowOK]

local instance finiteInput (F : Rank.Format) (a : Rat) :
    Decidable (Unified.Inside F a) := by unfold Unified.Inside; infer_instance

def legal (u : Instance) : Bool :=
  let F := u.body.input 0
  decide (∀ i, u.body.input i=F) &&
  u.body.words.all (rowOK F) &&
  decide (∀ i, Unified.Inside F (u.body.lo i) ∧ Unified.Inside F (u.body.hi i) ∧
    u.body.lo i ≤ u.source i ∧ u.source i ≤ u.body.hi i ∧
    u.body.lo i ≤ u.target i ∧ u.target i ≤ u.body.hi i)

theorem legal_iff (u : Instance) : legal u = true ↔ u.Legal := by
  simp only [legal,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,row_iff,Instance.Legal,StarBox]
  constructor
  · rintro ⟨⟨h,g⟩,v⟩
    exact ⟨_,h,g,v⟩
  rintro ⟨F,h,g,v⟩
  have e := h 0
  subst F
  exact ⟨⟨h,g⟩,v⟩

def recognized (s : Stream) : Bool :=
  match readBits3 s with
  | none => false
  | some I => legal I && side false s && !side true s

theorem recognized_iff (complete : CompleteD K) (s : Stream) :
    recognized s = true ↔ ∃ I, readBits3 s = some I ∧ I.Legal ∧ SupOne (I.R (K:=K)) := by
  cases h : readBits3 s with
  | none => simp [recognized,h]
  | some I =>
    simp only [recognized,h,Bool.and_eq_true,legal_iff,Bool.not_eq_true',
      ← Bool.not_eq_true,test_below complete h,test_above complete h,
      Option.some.injEq,exists_eq_left',promise_iff complete,and_assoc]

def classify (s : Stream) : Option Bool :=
  if recognized s then some (Upper.separate s) else none

theorem classify_iff (complete : CompleteD K) (s : Stream) (b : Bool) :
    classify s = some b ↔ CodeClass K s b := by
  constructor
  · intro h
    unfold classify at h
    split at h
    · rename_i a
      obtain ⟨I,m,u,v⟩ := (recognized_iff complete _).mp a
      have eq := Option.some.inj h
      rw [Upper.separate_eq] at eq
      exact ⟨I,m,u,v,(decision_iff complete m).symm.trans (by rw [eq])⟩
    contradiction
  intro h
  have ans := promised_result complete h
  obtain ⟨I,m,u,v,_⟩ := h
  have ok := (recognized_iff complete s).mpr ⟨I,m,u,v⟩
  simp [classify,ok,Upper.separate_eq,ans]

theorem outside (complete : CompleteD K) (s : Stream) :
    classify s = none ↔ ¬ CodeClass K s true ∧ ¬ CodeClass K s false := by
  rw [← classify_iff complete,← classify_iff complete]
  cases classify s with
  | none => simp
  | some b => cases b <;> simp

end Classify


end Endpoint
end Rails
end Unified
