import Unified.PromiseScan

/-! Refinement of the control machine. A transition no longer calls
the global universal test for an entire disturbance cube. It computes
at most two sample tests and comparisons with one wall on each axis. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Upper
open Wiring Bits
variable {I : Instance} {s : Stream} {i j u v d m n : Nat}

abbrev Micro := State × Cursor

def inject (n : Nat) (a : State) : Micro := (a,ready n)

def tick (n : Nat) (I : Instance) (a : Micro) : Micro :=
  match a with
  | ((.ask 0 i j,xs),0,v) => inject n (.done (answer I i j v),xs)
  | ((.ask 0 i j,xs),k+1,v) => ((.ask 0 i j,xs),k,combine v (checksAt I i j k))
  | (v,_) => inject n (advance I v)

def microIter (n : Nat) (I : Instance) : Nat → Micro → Micro
  | 0, x => x
  | k+1, x => microIter n I k (tick n I x)

def Leads (n : Nat) (I : Instance) (x y : Micro) :=
  ∃ k, microIter n I k x = y

theorem micro_add (n : Nat) (I : Instance) (a b : Nat) (x : Micro) :
    microIter n I (a+b) x = microIter n I b (microIter n I a x) := by
  induction a generalizing x with
  | zero => simp [microIter]
  | succ a ih => rw [Nat.succ_add,microIter,ih]; rfl

theorem Leads.join {x y z : Micro} (a : Leads n I x y) (b : Leads n I y z) :
    Leads n I x z := by
  obtain ⟨k,rfl⟩ := a
  obtain ⟨l,rfl⟩ := b
  exact ⟨k+l,micro_add _ _ _ _ _⟩

theorem base_runs (n : Nat) (I : Instance) (i j k : Nat) (v : Flags) (xs : Stack) :
    microIter n I (k+1) ((.ask 0 i j,xs),k,v) =
      inject n (.done (finish I i j (k,v)),xs) := by
  induction k generalizing v with
  | zero => rw [summary_zero]; rfl
  | succ k ih =>
    rw [microIter,tick,ih,summary_succ]

theorem realize (h : readBits3 s = some I) {a b : State} (r : Runs I a b) :
    Leads s.length I (inject s.length a) (inject s.length b) := by
  induction r with
  | refl => exact ⟨0,rfl⟩
  | link _ _ x y => exact x.join y
  | step c =>
    obtain ⟨q,xs⟩ := c
    cases q with
    | ask d i j =>
      cases d with
      | zero =>
        refine ⟨span s.length + 1,?_⟩
        rw [advance,← summary_start h]
        exact base_runs _ _ _ _ _ _ _
      | succ => exact ⟨1,rfl⟩
    | scan => exact ⟨1,rfl⟩
    | done => exact ⟨1,rfl⟩

def Aligned (I : Instance) (w : Micro) :=
  match w.1.1 with
  | .ask 0 i j => finish I i j w.2 = shortLeg I i j
  | _ => True

def Sound (n : Nat) (I : Instance) (w : Micro) :=
  Runs I (initial (depthBound n)) w.1 ∧ w.2.1 ≤ span n ∧ Aligned I w

theorem reset (h : readBits3 s = some I) {a : State}
    (r : Runs I (initial (depthBound s.length)) a) :
    Sound s.length I (inject s.length a) := by
  refine ⟨r,Nat.le_refl _,?_⟩
  obtain ⟨q,xs⟩ := a
  cases q with
  | ask d i j =>
    cases d
    · exact summary_start h i j
    exact True.intro
  | scan | done => exact True.intro

theorem sound_tick (h : readBits3 s = some I) {a : Micro}
    (g : Sound s.length I a) : Sound s.length I (tick s.length I a) := by
  obtain ⟨⟨q,xs⟩,k,v⟩ := a
  obtain ⟨r,c,e⟩ := g
  have z := reset h (r.link (.step _))
  cases q with
  | ask d i j =>
    cases d with
    | zero =>
      change finish I i j (k,v) = shortLeg I i j at e
      change k ≤ _ at c
      cases k with
      | zero =>
        rw [summary_zero] at e
        rw [tick,e]
        exact z
      | succ k =>
        rw [tick]
        exact ⟨r,show k ≤ _ by omega,(summary_succ _ _ _ _ _).symm.trans e⟩
    | succ => exact z
  | scan | done => exact z

def beginState (n : Nat) := inject n (initial (depthBound n))
def endState (n : Nat) (b : Bool) := inject n (.done b,[])

theorem micro_sound (h : readBits3 s = some I) (k : Nat) :
    Sound s.length I (microIter s.length I k (beginState s.length)) := by
  induction k with
  | zero => exact reset h (.refl _)
  | succ k ih => rw [micro_add]; exact sound_tick h ih

theorem micro_done (n : Nat) (I : Instance) (b : Bool) (k : Nat) :
    microIter n I k (endState n b) = endState n b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [microIter,show tick n I (endState n b)=endState n b by
      change inject _ (advance I (.done b,[])) = _
      rw [done_fixed]; rfl,ih]

theorem stable_output (h : readBits3 s = some I) :
    ∃ k, ∀ t, k ≤ t → microIter s.length I t (beginState s.length) =
      endState s.length (decideOne s) := by
  obtain ⟨k,l⟩ := realize h (terminate h)
  refine ⟨k,?_⟩
  intro t g
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le g
  unfold beginState
  rw [micro_add,l]
  exact micro_done _ _ _ _

end Upper


end Endpoint
end Rails
end Unified
