import Unified.PromiseWriter
import Unified.PromiseQReduction

/-! The writer runs under a fixed quadratic clock derived from the input
length alone. The bound includes the draft dispatches and every output
bit, and is independent of the truth value of the input. -/
open Wiring Wiring.Frame
namespace Unified
namespace Rails
namespace Endpoint
namespace Writer
open Bits

def draftBound (n m : Nat) := 23*n+20*m+56
def clock (n m : Nat) := bitBound n m + draftBound n m

theorem time_eq (f : Formula) : work f (draft f) (preamble f) =
    (emitBits f).length + (draft f).length := by rw [work,start_bits]

theorem time_bound (f : Formula) :
    work f (draft f) (preamble f) ≤ clock f.n f.m := by
  rw [time_eq]
  exact Nat.add_le_add (quadratic f) (draft_length f)

theorem mono {n m a b : Nat} (g : n ≤ a) (h : m ≤ b) :
    clock n m ≤ clock a b := by
  unfold clock bitBound draftBound
  exact Nat.add_le_add (Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega)))
    (by omega)

theorem iter_add (f : Formula) (m n : Nat) (s : State) :
    iter f (m+n) s = iter f n (iter f m s) := by
  induction m generalizing s with
  | zero => simp [iter]
  | succ m ih => rw [Nat.succ_add,iter,ih]; rfl

theorem iter_halt (f : Formula) (w : Stream) (n : Nat) :
    iter f n (halt w) = halt w := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem enough (f : Formula) {n : Nat} (h : clock f.n f.m ≤ n) :
    iter f n (start f) = halt (emitBits f) := by
  have a := Nat.le_trans (time_bound f) h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [iter_add,start,run_bits,start_bits,List.reverse_nil,List.nil_append,iter_halt]

theorem step_bound (f : Formula) (s : State) (h : s.buf.length ≤ room f) :
    (step f s).buf.length ≤ room f ∧ (step f s).queue.length ≤ s.queue.length ∧
    (step f s).tape.length ≤ s.tape.length+1 := by
  obtain ⟨q,w,t,g⟩ := s
  cases g
  · cases q <;> cases w <;> simp [step] <;> exact h
  cases w with
  | nil => cases q <;> simp [step,rule_size]
  | cons b w =>
    change (b::w).length ≤ _ at h
    rw [List.length_cons] at h
    simp [step]; omega

theorem iter_step (f : Formula) (m : Nat) (s : State) :
    iter f (m+1) s = step f (iter f m s) := iter_add f m 1 s

theorem counters (f : Formula) (k : Nat) :
    let s := iter f k (start f)
    s.buf.length ≤ room f ∧ s.queue.length ≤ draftBound f.n f.m ∧
    s.tape.length ≤ k := by
  induction k with
  | zero => exact ⟨preamble_size f,draft_length f,Nat.le_refl 0⟩
  | succ k ih =>
    rw [iter_step]
    obtain ⟨a,b,c⟩ := step_bound f _ ih.1
    exact ⟨a,Nat.le_trans b ih.2.1,Nat.le_trans c (Nat.succ_le_succ ih.2.2)⟩

def generate (f : Formula) (k : Nat) := (iter f k (start f)).tape.reverse

theorem generate_eq (f : Formula) {n : Nat} (h : clock f.n f.m ≤ n) :
    generate f n = emitBits f := by
  simp [generate,enough f h,halt]

def writeNormal (s : Stream) :=
  generate (Source.normalize s) (clock (s.length+1) (s.length+2))

def writeTree (s : Stream) :=
  generate (Q.toFormula s) (clock (2*s.length+1) (4*s.length+2))

theorem normal_eq (s : Stream) : writeNormal s = manyOne s :=
  generate_eq _ (mono (Source.dimensions s).1 (Source.dimensions s).2)

theorem tree_eq (s : Stream) : writeTree s = Q.reduce s :=
  generate_eq _ (mono (Q.program_cost s).1 (Q.program_cost s).2)

theorem narrow (f : Formula) (k : Nat) :
    (iter f k (start f)).buf.length ≤ 57*(105*f.n+48*f.m+525)+112 := by
  apply Nat.le_trans (counters f k).1
  have := unary_bounds f
  unfold room; omega

end Writer


end Endpoint
end Rails
end Unified
