import Unified.PromiseStack

/-! Reversible encoding of the active control record and all suspended
calls. No rational vertex or path is kept on the search stack. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Upper

open Wiring
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {V : CutsD Rat 3} {a b : VecD Rat 3}

open Bits
variable {I : Instance} {s : Stream} {d : Nat}

abbrev Lane := (Bool × Bool) × Nat × Nat × Nat × Nat
def laneCode := pair (pair flag flag) (pair binary (pair binary (pair binary binary)))
def stateCode := pair laneCode (sequence laneCode)

def packJob : Job → Lane
  | .ask d i j => ((false,false),d,i,j,0)
  | .scan d i j m => ((false,true),d,i,j,m)
  | .done b => ((true,b),0,0,0,0)

def unpackJob : Lane → Job
  | ((false,false),d,i,j,_) => .ask d i j
  | ((false,true),d,i,j,m) => .scan d i j m
  | ((true,b),_,_,_,_) => .done b

def packFrame (r : Return) : Lane :=
  ((r.first,false),r.depth,r.left,r.right,r.mid)

def unpackFrame : Lane → Return
  | ((b,_),d,i,j,m) => ⟨b,d,i,j,m⟩

def packState (c : State) := (packJob c.1,c.2.map packFrame)
def unpackState (a : Lane × List Lane) : State := (unpackJob a.1,a.2.map unpackFrame)

def stateBits (c : State) := stateCode.put (packState c)

theorem state_inverse (c : State) : unpackState (packState c) = c := by
  obtain ⟨q,S⟩ := c
  have h : unpackFrame ∘ packFrame = id := rfl
  simp only [packState,unpackState,List.map_map,h,List.map_id]
  cases q <;> rfl

theorem reversible (c : State) (tail : Stream) :
    ∃ data, stateCode.get (stateBits c ++ tail) = some (data,tail) ∧ unpackState data = c :=
  ⟨packState c,stateCode.inverse _ _,state_inverse c⟩

theorem counter_size {i : Nat} (h : i ≤ 2^d) :
    (binary.put i).length ≤ 2*d+3 := by
  rw [binary_width]
  by_cases n : i=0
  · rw [n,show Nat.log2 0=0 by rfl]; omega
  have m := (Nat.log2_lt (k:=d+1) n).mpr (by rw [Nat.pow_succ]; omega)
  omega

theorem lane_size {k i j m : Nat} {a b : Bool} (hk : k ≤ d)
    (hi : i ≤ 2^d) (hj : j ≤ 2^d) (hm : m ≤ 2^d) :
    (laneCode.put ((a,b),k,i,j,m)).length ≤ 8*d+14 := by
  have := counter_size (i:=k) (d:=d) (by have := n_plus_one d; omega)
  have := counter_size hi; have := counter_size hj; have := counter_size hm
  rw [laneCode,pair_size,pair_size,pair_size,pair_size,pair_size]
  have a0 : (flag.put a).length=1 := rfl
  have b0 : (flag.put b).length=1 := rfl
  omega

theorem active_size {q : Job} {n : Nat} (g : Room d n q) :
    (laneCode.put (packJob q)).length ≤ 8*d+14 := by
  have := n_plus_one d
  cases q <;> simp only [Room,packJob] at * <;> apply lane_size <;> omega

theorem saved_size {S : Stack} (h : Saved d S) :
    ∀ r ∈ S, (laneCode.put (packFrame r)).length ≤ 8*d+14 := by
  induction S with
  | nil => simp
  | cons a S ih =>
    intro r m
    rw [Saved,Room] at h
    rcases List.mem_cons.mp m with rfl|u
    · unfold packFrame
      apply lane_size <;> omega
    exact ih h.2 _ u

theorem state_size {c : State} (g : Fits d c) :
    (stateBits c).length ≤ (d+1)*(8*d+15) := by
  have q := active_size g.1
  have s := rows_bound laneCode (m:=8*d+14) (c.2.map packFrame) (by
    intro r m
    obtain ⟨u,l,rfl⟩ := List.mem_map.mp m
    exact saved_size g.2 _ l)
  rw [List.length_map,show 8*d+14+1=8*d+15 by omega] at s
  have m := Nat.mul_le_mul_right (8*d+15) (control_bound g)
  rw [stateBits,stateCode,packState,pair_size,Nat.succ_mul]
  omega

def budget (n : Nat) :=
  let d := depthBound n
  (d+1)*(8*d+15)

theorem all_states (h : readBits3 s = some I) {c : State}
    (u : Runs I (initial (depthBound s.length)) c) :
    c.2.length ≤ 6*s.length+26 ∧ (stateBits c).length ≤ budget s.length := by
  have size := graph_count I (read_charge h)
  rw [← (nodes_spec I).1] at size
  have m := u.fits (initial_fits _) size
  exact ⟨by rw [← linear_depth]; exact control_bound m,state_size m⟩

theorem terminate (h : readBits3 s = some I) :
    Runs I (initial (depthBound s.length)) (.done (decideOne s),[]) := by
  rw [decideOne,h]
  exact ask_runs I _ _ _ _

theorem stack_upper (complete : CompleteD K) {b : Bool} (h : CodeClass K s b) :
    ∃ I, readBits3 s = some I ∧
      Runs I (initial (depthBound s.length)) (.done b,[]) ∧
      ∀ c, Runs I (initial (depthBound s.length)) c →
        c.2.length ≤ 6*s.length+26 ∧ (stateBits c).length ≤ budget s.length := by
  have a := promised_result complete h
  obtain ⟨I,r,_⟩ := h
  refine ⟨I,r,?_,fun _ q => all_states r q⟩
  rw [← a]; exact terminate r

end Upper

end Endpoint
end Rails
end Unified
