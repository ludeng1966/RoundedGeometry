import TotalSpectra

/-! Stack and countdown for the two side tests. The primitive at depth
zero is Classify.short, including its local exact-rational membership
tests. Bounds below concern serialized persistent search state only. -/
open Lean.Grind Std RN
namespace Unified.Rails.Endpoint.Total
open Bits Classify Upper
variable {I : Instance} {s : Stream} {q : Bool}
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]

def step (q : Bool) (I : Instance) (a : State) : State :=
  match a.1 with
  | .ask 0 i j => (.done (short q I i j),a.2)
  | _ => advance I a

def run (q : Bool) (I : Instance) : Nat → State → State
  | 0, x => x
  | k+1, x => run q I k (step q I x)

theorem run_add (q : Bool) (I : Instance) (i j : Nat) (x : State) :
    run q I (i+j) x = run q I j (run q I i x) := by
  induction i generalizing x with
  | zero => simp [run]
  | succ i ih => rw [Nat.succ_add,run,ih]; rfl

def Reaches (q : Bool) (I : Instance) (x y : State) :=
  ∃ k, run q I k x = y

theorem Reaches.join {x y z : State} (a : Reaches q I x y) (b : Reaches q I y z) :
    Reaches q I x z := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  exact ⟨u+v,run_add _ _ _ _ _⟩

theorem once (q : Bool) (I : Instance) (x : State) : Reaches q I x (step q I x) :=
  ⟨1,rfl⟩

theorem search (q : Bool) (I : Instance) (d i j : Nat) (S : Stack) :
    Reaches q I (.ask d i j,S) (.done (path q I d i j),S) := by
  induction d generalizing i j S with
  | zero => exact once _ _ _
  | succ d ih =>
    rw [path]
    apply (once q I (.ask (d+1) i j,S)).join
    suffices go : ∀ m, Reaches q I (.scan d i j m,S)
        (.done (someIndex (fun k => path q I d i k && path q I d k j) m),S) from go _
    intro m
    induction m with
    | zero => exact once _ _ _
    | succ m rest =>
      rw [some_succ]
      have left := (once q I (.scan d i j (m+1),S)).join
        (ih i m (⟨true,d,i,j,m⟩::S))
      cases e : path q I d i m with
      | false =>
        rw [e] at left
        exact (left.join (once _ _ _)).join rest
      | true =>
        rw [e] at left
        have right := (left.join (once _ _ _)).join (ih m j (⟨false,d,i,j,m⟩::S))
        cases f : path q I d m j with
        | false =>
          rw [f] at right
          exact (right.join (once _ _ _)).join rest
        | true =>
          rw [f] at right
          exact right.join (once _ _ _)

theorem space {D : Nat} {a : State} (g : Fits D a) (cap : (nodes I).size ≤ 2^D) :
    Fits D (step q I a) := by
  obtain ⟨job,xs⟩ := a
  cases job with
  | ask d i j =>
    cases d
    · have h := control_bound g
      exact ⟨h,g.2⟩
    exact fits_step g cap
  | scan | done => exact fits_step g cap

def ticks (n : Nat) := 2^(budget n+1)
def state (q : Bool) (I : Instance) (n k : Nat) := run q I k (initial (depthBound n))

theorem states (q : Bool) (h : readBits3 s = some I) (k : Nat) :
    let x := state q I s.length k
    x.2.length ≤ 6*s.length+26 ∧ (stateBits x).length ≤ budget s.length ∧
    (stateBits x ++ binary.put (ticks s.length-k)).length ≤ 3*budget s.length+5 := by
  have cap := graph_count I (read_charge h)
  rw [← (nodes_spec I).1] at cap
  have ok : Fits (depthBound s.length) (state q I s.length k) := by
    unfold state
    induction k with
    | zero => exact initial_fits _
    | succ k ih => rw [run_add]; exact space ih cap
  have u := state_size ok
  change (stateBits (state q I s.length k)).length ≤ budget s.length at u
  have v := counter_size (d:=budget s.length+1) (Nat.sub_le (ticks s.length) k)
  refine ⟨by rw [← linear_depth]; exact control_bound ok,u,?_⟩
  rw [List.length_append]
  omega

theorem injective {a b : State} (e : stateBits a = stateBits b) : a=b := by
  obtain ⟨u,x,ha⟩ := reversible a []
  obtain ⟨v,y,hb⟩ := reversible b []
  rw [e,y] at x
  have := Option.some.inj x
  cases Prod.mk.inj this |>.1
  exact ha.symm.trans hb

theorem halt (q : Bool) (h : readBits3 s = some I) :
    state q I s.length (ticks s.length) = (.done (side q s),[]) := by
  apply injective
  refine cutoff _ (tapes (budget s.length)) ?_
    (fun k => stateBits (state q I s.length k)) (fun k => tape_mem (states q h k).2.1) ?_ ?_
  · rw [ticks,← tape_count]; omega
  · intro i j e
    have z := injective e
    unfold state at z ⊢
    rw [run_add,run_add q I j,z]
  obtain ⟨k,e⟩ := search q I (depthBound s.length) 0 1 []
  refine ⟨k,?_⟩
  intro t le
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le le
  have fixed (b : Bool) : run q I u (.done b,[]) = (.done b,[]) := by
    clear le
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [run,show step q I (.done b,[]) = (.done b,[]) from done_fixed I b,ih]
  unfold state initial
  rw [run_add,e,fixed,side,h]

def boundedSide (q : Bool) (s : Stream) : Bool :=
  match readBits3 s with
  | none => false
  | some I =>
    match (state q I s.length (ticks s.length)).1 with
    | .done b => b
    | _ => false

theorem bounded_eq (q : Bool) (s : Stream) : boundedSide q s = side q s := by
  cases h : readBits3 s with
  | none => simp [boundedSide,h,side]
  | some I => simp only [boundedSide,h,halt q h]

def decideTotal (sup : Bool) (s : Stream) : Bool :=
  match readBits3 s with
  | none => false
  | some I => legal I && boundedSide false s &&
      !(if sup then boundedSide true s else separate s)

theorem total_correct (complete : CompleteD K) (s : Stream) :
    (decideTotal false s = true ↔ HalfOpen K s) ∧
    (decideTotal true s = true ↔ Supremum K s) := by
  have eq (b : Bool) : decideTotal b s = accept b s := by
    cases h : readBits3 s <;> simp [decideTotal,accept,bounded_eq,h]
  rw [eq,eq]
  exact ⟨half_decision complete s,sup_decision complete s⟩

end Unified.Rails.Endpoint.Total
