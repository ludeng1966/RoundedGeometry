import RN32Proof.RationalMargin
open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]

-- The two encodings may have different scales, clips, pins and optimal radii.
-- No sample point or rank vector is built into this statement.
theorem trajectory_open_iff (complete : CompleteD K) {s : Stmt} {D : DenQ} {g : Scene s}
    {n : Int} {p b : String} (hn : 0 ≤ n) (ok : checkQ D g n ["open",p,b]) (r : K) :
    ReachQ D g r ↔ r < valQ D n := by
  have h : (¬ ReachQ D g (valQ (K:=K) D n)) ∧ ∀ t, t < valQ D n → ReachQ D g t :=
    checkQ_sound D complete hn ok
  constructor
  · intro path
    by_cases lt : r < valQ D n
    · exact lt
    exact False.elim (h.1 (downMargin path (by grind)))
  · exact h.2 r

theorem trajectory_contrast (complete : CompleteD K) {s t : Stmt} {D E : DenQ}
    {g : Scene s} {h : Scene t} {n m : Int} {p b u v : String} (hn : 0 ≤ n) (hm : 0 ≤ m)
    (a : checkQ D g n ["open",p,b]) (c : checkQ E h m ["open",u,v])
    (lt : valQ (K:=K) E m < valQ D n) :
    ReachQ D g (valQ (K:=K) E m) ∧ ¬ ReachQ E h (valQ (K:=K) E m) := by
  exact ⟨(trajectory_open_iff complete hn a _).mpr lt,
    fun path => by have := (trajectory_open_iff complete hm c _).mp path;grind⟩
end RN
