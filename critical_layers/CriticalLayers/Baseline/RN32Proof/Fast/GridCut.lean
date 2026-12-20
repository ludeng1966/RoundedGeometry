import RN32Proof.ShiftIsomorphism
namespace RN

def gridBoundary (span : Seg) (height threshold : Int) :=
  if span.a ≤ span.b ∧ bin span.a = bin span.b then
    let offset := wall2 threshold - (if threshold%2 = 0 then 0 else 1) - 2*(q span.a+q height)
    let stepSize := 2 * stride (expn span.a.natAbs)
    min (span.b+1) (max span.a (span.a + offset/stepSize + 1))
  else boundary span height threshold

theorem gridBoundary_eq (span : Seg) (height threshold : Int) :
    gridBoundary span height threshold = boundary span height threshold := by
  unfold gridBoundary
  split
  case isFalse => rfl
  rename_i same
  let delta := stride (expn span.a.natAbs)
  let offset := wall2 threshold - (if threshold%2 = 0 then 0 else 1) - 2*(q span.a+q height)
  let first := span.a + offset/(2*delta) + 1
  let result := min (span.b+1) (max span.a first)
  have positive : 0 < 2*delta := Int.mul_pos (by decide) (Int.pow_pos (by decide))
  have bounds := boundary_bounds span height threshold same.1
  have search (rank : Int) (low : span.a ≤ rank) (high : rank ≤ span.b) :
      boundary span height threshold ≤ rank ↔ first ≤ rank := by
    rw [← boundary_spec span threshold same.1 height rank low high,affine same.2 low high]
    have div := Int.ediv_lt_iff_lt_mul (a:=offset) (b:=rank-span.a) positive
    rw [Int.mul_left_comm] at div
    unfold first
    unfold offset delta at *
    by_cases parity : threshold%2 = 0 <;> simp only [parity,ite_true,ite_false] at div ⊢ <;> omega
  change result = _
  have live := same.1
  have limits : span.a ≤ result ∧ result ≤ span.b+1 := by unfold result; omega
  by_cases order : result < boundary span height threshold
  · have := search result limits.1 (by omega)
    unfold result at *
    omega
  · by_cases rev : boundary span height threshold < result
    · have := search (boundary span height threshold) bounds.1 (by omega)
      unfold result at *
      omega
    · omega

def gridCut (stmt : Stmt) (rail : Bool) (axis word : Nat) (height : Int) : Seg :=
  let span := stmt.axes[axis]!.span rail
  let interval := stmt.words[word]![axis-1]!
  ⟨gridBoundary span height (interval.a-1),gridBoundary span height interval.b - 1⟩

theorem gridCut_eq (stmt : Stmt) (rail : Bool) (axis word : Nat) (height : Int) :
    gridCut stmt rail axis word height = cut stmt rail axis word height := by
  simp only [gridCut,gridBoundary_eq,cut]

def gridCell (stmt : Stmt) (rail : Bool) (height : Int) (word : Nat) : Box (Dim stmt) :=
  fun axis => if axis.val = 0 then ⟨height,height⟩ else gridCut stmt rail axis.val word height

theorem gridCell_eq (stmt : Stmt) (rail : Bool) (height : Int) (word : Nat) :
    gridCell stmt rail height word = cell stmt rail height word := by
  funext axis
  simp only [gridCell,gridCut_eq,cell]

end RN
