import Unified.PromiseManyOne

/-! A streaming implementation of the output map. The machine executes
one branch per draft rule, emits each output bit separately, and never
expands the exponentially many anchors. The initial draft and the
rule instructions are arithmetic macros; these are not TM bit steps. -/
open Wiring Wiring.Frame
namespace Unified
namespace Rails
namespace Endpoint
namespace Writer
open Bits

def blockBits (f : Formula) (ws : List Word) : Stream :=
  ws.flatMap fun w => true :: rowCode.put (rowData f w)

def queueBits (f : Formula) (q : List Rule) :=
  blockBits f ((q.filter (fun r => decide (Issued f false r))).flatMap (emit f 0)) ++ [false]

def ruleBits (f : Formula) (r : Rule) : Stream :=
  if Issued f false r then blockBits f (emit f 0 r) else []

def preamble (f : Formula) :=
  headerCode.put (formatData (Fmt f)) ++ positionsCode.put (positions f) ++
    blockBits f [lead f false,lead f true,shaft f]

theorem rows_code (f : Formula) (ws : List Word) :
    (sequence rowCode).put (ws.map (rowData f)) = blockBits f ws ++ [false] := by
  change rowsPut rowCode _ = _
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,rowsPut,ih]
    simp [blockBits]

theorem queue_step (f : Formula) (r : Rule) (q : List Rule) :
    queueBits f (r::q) = ruleBits f r ++ queueBits f q := by
  by_cases g : Issued f false r <;>
    simp [queueBits,ruleBits,g,blockBits,List.flatMap_append]

theorem start_bits (f : Formula) :
    preamble f ++ queueBits f (draft f) = emitBits f := by
  change _ = headerCode.put _ ++ (positionsCode.put _ ++
    (sequence rowCode).put ((table f).map (rowData f)))
  rw [rows_code]
  simp [preamble,blockBits,queueBits,table,words,rules,fields]

theorem block_size (f : Formula) (ws : List Word) (g : ∀ w ∈ ws, w ∈ table f) :
    (blockBits f ws).length ≤ ws.length*(8*width f+9) := by
  induction ws with
  | nil => simp [blockBits]
  | cons h t ih =>
    have a := row_size f h (g h (by simp))
    have b := ih (fun w l => g w (List.mem_cons_of_mem _ l))
    unfold blockBits at *
    rw [List.flatMap_cons,List.length_append,List.length_cons,List.length_cons,Nat.succ_mul]
    omega

def room (f : Formula) := 25*width f+76+4*(8*width f+9)

theorem preamble_size (f : Formula) : (preamble f).length ≤ room f := by
  have h := block_size f [lead f false,lead f true,shaft f] (by simp [table])
  simp only [List.length_cons,List.length_nil] at h
  have := header_size f
  have := position_size f
  rw [preamble,List.length_append,List.length_append,room]; omega

theorem rule_size (f : Formula) (r : Rule) :
    (ruleBits f r).length ≤ room f := by
  rw [ruleBits]; split
  · rename_i k
    have m : ∀ w ∈ emit f 0 r, w ∈ table f := by
      intro w h
      have a : w ∈ words f false 0 := words_iff.mpr ⟨r,k,h⟩
      simp [table,a]
    exact Nat.le_trans (block_size f _ m)
      (Nat.le_trans (Nat.mul_le_mul_right _ (emit_length f 0 r)) (by unfold room; omega))
  exact Nat.zero_le _

structure State where
  queue : List Rule
  buf : Stream
  tape : Stream
  live : Bool

def start (f : Formula) : State := ⟨draft f,preamble f,[],true⟩
def halt (w : Stream) : State := ⟨[],[],w.reverse,false⟩

def step (f : Formula) : State → State
  | ⟨q,b::buf,t,true⟩ => ⟨q,buf,b::t,true⟩
  | ⟨r::q,[],t,true⟩ => ⟨q,ruleBits f r,t,true⟩
  | ⟨[],[],t,true⟩ => ⟨[],[],false::t,false⟩
  | c => c

def iter (f : Formula) : Nat → State → State
  | 0, s => s
  | n+1, s => iter f n (step f s)

def work (f : Formula) (q : List Rule) (w : Stream) :=
  (w ++ queueBits f q).length + q.length

theorem run_bits (f : Formula) (q : List Rule) (w t : Stream) :
    iter f (work f q w) ⟨q,w,t,true⟩ = halt (t.reverse ++ (w ++ queueBits f q)) := by
  induction q generalizing w t with
  | nil =>
    induction w generalizing t with
    | nil => simp [work,queueBits,blockBits,iter,step,halt]
    | cons b w ih =>
      rw [show work f [] (b::w) = work f [] w + 1 by simp [work],iter,step,ih]
      simp
  | cons r q ih =>
    induction w generalizing t with
    | nil =>
      rw [show work f (r::q) [] = work f q (ruleBits f r)+1 by
        simp only [work,queue_step,List.nil_append,List.length_cons]; omega,iter,step,ih]
      simp [queue_step]
    | cons b w k =>
      rw [show work f (r::q) (b::w) = work f (r::q) w + 1 by
        simp only [work,List.cons_append,List.length_cons]; omega,iter,step,k]
      simp
end Writer


end Endpoint
end Rails
end Unified
