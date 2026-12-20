import BooleanReading

namespace Wiring
variable {f : Formula} {e : Nat → Bool} {a : Assignment}

/-- Boolean reference evaluator. It enumerates the two restricted
assignments at each quantifier and has no geometric oracle. -/
def testMatrix (f : Formula) (e : Nat → Bool) : Bool :=
  (List.range f.m).all fun c => (List.range 3).any fun i => e (f.variableAt c i) == f.positive c i
def bindBit (e : Nat → Bool) (j : Nat) (v : Bool) := fun i => if i=j then v else e i

def runPrefix (f : Formula) : Nat → (Nat → Bool) → Bool
  | 0, e => testMatrix f e
  | j+1, e =>
    let a := runPrefix f j (bindBit e j true)
    let b := runPrefix f j (bindBit e j false)
    if f.universal j then a && b else a || b

def evaluate (f : Formula) := runPrefix f f.n (fun _ => false)

theorem matrix_iff (g : ∀ i, e i = true ↔ a i) : testMatrix f e = true ↔ Matrix f a := by
  simp only [testMatrix,Matrix,literal,List.all_eq_true,List.any_eq_true,List.mem_range,beq_iff_eq,← g]
  simp only [show ∀ v w : Bool, (v = true ↔ w = true) ↔ v = w from by decide]

theorem prefix_iff (f : Formula) (j : Nat) (g : ∀ i, e i = true ↔ a i) :
    runPrefix f j e = true ↔ Eval f j a := by
  induction j generalizing e a with
  | zero => exact matrix_iff g
  | succ j ih =>
    have one (v : Bool) (i : Nat) : bindBit e j v i = true ↔ assign a j v i := by
      unfold bindBit assign; split <;> simp [g]
    cases u : f.universal j <;> simp [runPrefix,Eval,u,ih (one true),ih (one false)]

theorem evaluate_iff (f : Formula) : evaluate f = true ↔ Truth f :=
  prefix_iff f f.n (by simp)

end Wiring
