import Unified.PromiseDecision

/-!
An explicit depth-first stack for the preceding recurrence. Local
incidence and closed-cube tests are the base operation. The machine
shares the read-only instance. The space theorem below counts the
control stack, not the bit cost of the rational primitives.
-/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Upper

open Wiring
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {V : CutsD Rat 3} {a b : VecD Rat 3}

variable {I : Instance} {i j d m : Nat}

/-- The two return addresses for a midpoint test. -/
structure Return where
  first : Bool
  depth : Nat
  left : Nat
  right : Nat
  mid : Nat

inductive Job where
  | ask (d i j : Nat)
  | scan (d i j m : Nat)
  | done (value : Bool)

abbrev Stack := List Return
abbrev State := Job × Stack

def advance (I : Instance) : State → State
  | (.ask 0 i j, S) => (.done (shortLeg I i j),S)
  | (.ask (d+1) i j, S) => (.scan d i j (nodes I).size,S)
  | (.scan _ _ _ 0, S) => (.done false,S)
  | (.scan d i j (m+1), S) => (.ask d i m,⟨true,d,i,j,m⟩::S)
  | (.done false, u::S) => (.scan u.depth u.left u.right u.mid,S)
  | (.done true, ⟨true,d,i,j,m⟩::S) => (.ask d m j,⟨false,d,i,j,m⟩::S)
  | (.done true, ⟨false,_,_,_,_⟩::S) => (.done true,S)
  | (.done b, []) => (.done b,[])

inductive Runs (I : Instance) : State → State → Prop where
  | refl (c : State) : Runs I c c
  | step (c : State) : Runs I c (advance I c)
  | link {u v w : State} : Runs I u v → Runs I v w → Runs I u w

theorem some_succ (p : Nat → Bool) (m : Nat) :
    someIndex p (m+1) = (p m || someIndex p m) := by
  rw [someIndex,someIndex,every]
  cases p m <;> rfl

theorem scan_runs (I : Instance) (d : Nat)
    (child : ∀ i j S, Runs I (.ask d i j,S) (.done (bounded I d i j),S))
    (i j m : Nat) (S : Stack) :
    Runs I (.scan d i j m,S)
      (.done (someIndex (fun k => bounded I d i k && bounded I d k j) m),S) := by
  induction m with
  | zero => exact .step _
  | succ m ih =>
    rw [some_succ]
    have l := child i m (⟨true,d,i,j,m⟩::S)
    have first := (Runs.step (I:=I) (.scan d i j (m+1),S)).link l
    cases e : bounded I d i m with
    | false =>
      rw [e] at first
      exact (first.link (.step _)).link ih
    | true =>
      rw [e] at first
      have r := child m j (⟨false,d,i,j,m⟩::S)
      have second := (first.link (.step _)).link r
      cases v : bounded I d m j with
      | false =>
        rw [v] at second
        exact (second.link (.step _)).link ih
      | true =>
        rw [v] at second
        exact second.link (.step _)

theorem ask_runs (I : Instance) (d i j : Nat) (S : Stack) :
    Runs I (.ask d i j,S) (.done (bounded I d i j),S) := by
  induction d generalizing i j S with
  | zero => exact .step _
  | succ d ih =>
    rw [bounded]
    exact (Runs.step (I:=I) _).link (scan_runs I d ih i j (nodes I).size S)

theorem done_fixed (I : Instance) (b : Bool) :
    advance I (.done b,[]) = (.done b,[]) := by cases b <;> rfl

theorem Runs.terminal {u v : State} (h : Runs I u v)
    {b : Bool} (eq : u=(.done b,[])) : v=(.done b,[]) := by
  induction h with
  | refl => exact eq
  | step => rw [eq,done_fixed]
  | link _ _ l r => exact r (l eq)


def Room (D slots : Nat) : Job → Prop
  | .ask d i j => d+slots ≤ D ∧ i ≤ 2^D ∧ j ≤ 2^D
  | .scan d i j m => d+1+slots ≤ D ∧ i ≤ 2^D ∧ j ≤ 2^D ∧ m ≤ 2^D
  | .done _ => slots ≤ D

def Saved (D : Nat) : Stack → Prop
  | [] => True
  | u::S => Room D S.length (.scan u.depth u.left u.right u.mid) ∧ Saved D S

def Fits (D : Nat) (c : State) := Room D c.2.length c.1 ∧ Saved D c.2

theorem fits_step {c : State} {D : Nat} (h : Fits D c)
    (g : (nodes I).size ≤ 2^D) : Fits D (advance I c) := by
  obtain ⟨job,S⟩ := c
  cases job with
  | ask d i j =>
    cases d <;> simp only [Fits,advance,Room] at * <;> exact ⟨by omega,h.2⟩
  | scan d i j m =>
    cases m with
    | zero =>
      simp only [Fits,advance,Room] at *
      exact ⟨by omega,h.2⟩
    | succ m =>
      simp only [Fits,advance,Room,Saved,List.length_cons] at *
      exact ⟨by omega,by omega,h.2⟩
  | done b =>
    cases S with
    | nil =>
      rw [done_fixed]
      exact h
    | cons u S =>
      obtain ⟨w,d,i,j,m⟩ := u
      cases b <;> cases w <;> simp only [Fits,advance,Room,Saved,List.length_cons] at *
      · exact h.2
      · exact h.2
      · exact ⟨by omega,h.2.2⟩
      exact ⟨by omega,h.2⟩

theorem Runs.fits {u v : State} {D : Nat} (r : Runs I u v) (h : Fits D u)
    (g : (nodes I).size ≤ 2^D) : Fits D v := by
  induction r with
  | refl => exact h
  | step => exact fits_step h g
  | link _ _ l m => exact m (l h)

def initial (D : Nat) : State := (.ask D 0 1,[])

theorem initial_fits (D : Nat) : Fits D (initial D) := by
  have := n_plus_one D
  simp only [Fits,initial,Room,Saved,List.length_nil,and_true]
  omega

theorem control_bound {c : State} {D : Nat} (h : Fits D c) : c.2.length ≤ D := by
  obtain ⟨job,S⟩ := c
  cases job <;> simp only [Fits,Room] at * <;> omega

end Upper

end Endpoint
end Rails
end Unified
