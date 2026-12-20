import Unified.PromiseTheorem

/-! A bound by itself does not justify dereferencing a vertex.
This invariant is preserved in the active job and every return frame. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Upper
open Wiring Bits
variable {I : Instance} {s : Stream} {i j u v d m n : Nat}

def ValidJob (I : Instance) : Job → Prop
  | .ask _ i j => i < (nodes I).size ∧ j < (nodes I).size
  | .scan _ i j k => i < (nodes I).size ∧ j < (nodes I).size ∧ k ≤ (nodes I).size
  | .done _ => True

def ValidStack (I : Instance) : Stack → Prop
  | [] => True
  | a::xs => a.left < (nodes I).size ∧ a.right < (nodes I).size ∧
      a.mid < (nodes I).size ∧ ValidStack I xs

def Valid (I : Instance) (c : State) := ValidJob I c.1 ∧ ValidStack I c.2

theorem valid_start (I : Instance) (d : Nat) : Valid I (initial d) := by
  simp [Valid,initial,ValidJob,ValidStack,nodes,View.cons]

theorem valid_advance {c : State} (h : Valid I c) : Valid I (advance I c) := by
  obtain ⟨q,xs⟩ := c
  cases q with
  | ask d i j =>
    cases d <;> simp only [Valid,ValidJob,advance] at * <;> grind
  | scan d i j k =>
    cases k <;> simp only [Valid,ValidJob,ValidStack,advance] at * <;> grind
  | done b =>
    cases xs with
    | nil => rwa [done_fixed]
    | cons r xs =>
      obtain ⟨w,d,i,j,k⟩ := r
      cases b <;> cases w <;> simp only [Valid,ValidJob,ValidStack,advance] at * <;> grind

theorem Runs.valid {c t : State} (r : Runs I c t) (h : Valid I c) : Valid I t := by
  induction r with
  | refl => exact h
  | step => exact valid_advance h
  | link _ _ a b => exact b (a h)

def SmallPoint (n : Nat) (I : Instance) (u : Nat) :=
  u < (nodes I).size ∧
  let p := (nodes I).fetch u
  (∀ i, FitsRat (8*n+12) (p i)) ∧
    ∀ v, v < (cube I.body p).size → ∀ i, FitsRat (16*n+28) ((cube I.body p).fetch v i)

theorem queried (h : readBits3 s = some I) {xs : Stack}
    (r : Runs I (initial (depthBound s.length)) (.ask 0 i j,xs)) :
    SmallPoint s.length I i ∧ SmallPoint s.length I j := by
  have m := (r.valid (valid_start _ _)).1
  exact ⟨⟨m.1,(coordinates h).2 i m.1⟩,⟨m.2,(coordinates h).2 j m.2⟩⟩

end Upper


end Endpoint
end Rails
end Unified
