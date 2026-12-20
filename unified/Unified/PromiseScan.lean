import Unified.PromiseAddresses

/-! One index and three live Booleans suffice to scan both endpoint
cubes and both face directions. Padding does not evaluate out-of-range
entries. Each valid cube test scans the explicit word list only. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Upper
open Wiring Bits
variable {I : Instance} {s : Stream} {i j u v d m n : Nat}

variable {a b : VecD Rat 3}

def mask (n : Nat) (t : Nat → Bool) (k : Nat) :=
  if k < n then t k else true

theorem every_mask (f : Nat → Bool) (h : n ≤ m) :
    every (mask n f) m = every f n := by
  apply Bool.eq_iff_iff.mpr
  rw [every_iff,every_iff]
  constructor
  · intro e j l
    simpa [mask,l] using e j (by omega)
  intro e j _
  unfold mask
  split
  · apply e; assumption
  rfl

theorem every_and (f g : Nat → Bool) (m : Nat) :
    every (fun k => f k && g k) m = (every f m && every g m) := by
  apply Bool.eq_iff_iff.mpr
  simp only [every_iff,Bool.and_eq_true]
  exact ⟨fun u => ⟨fun i h => (u i h).1,fun i h => (u i h).2⟩,fun u i h => ⟨u.1 i h,u.2 i h⟩⟩

def testCube (g : Program 3) (a : VecD Rat 3) : Nat → Bool :=
  let q := cube g a
  mask q.size (fun k =>
    let p := q.fetch k
    !decide (∀ z, a z-1 ≤ p z ∧ p z ≤ a z+1) || g.diagram.test p)

def testAxis (g : Program 3) (a b : VecD Rat 3) (z : Fin 3) : Nat → Bool :=
  let q := slid g z
  mask q.size (fun k =>
    let t := q.fetch k
    decide ((b z ≤ t → a z ≤ t) ∧ (t ≤ b z → t ≤ a z)))

def testFace (g : Program 3) (a b : VecD Rat 3) (k : Nat) :=
  (List.finRange 3).all fun z => testAxis g a b z k

def span (n : Nat) := 2^(depthBound n)

theorem scan_cube (h : readBits3 s = some I) (a : VecD Rat 3) :
    every (testCube I.body a) (span s.length) = safe I.body a := by
  apply every_mask
  rw [span,linear_depth]
  exact Nat.le_trans ((indices h).2.2 a) (Nat.pow_le_pow_right (by decide) (by omega))

theorem scan_axis (h : readBits3 s = some I) (a b : VecD Rat 3) (z : Fin 3) :
    every (testAxis I.body a b z) (span s.length) =
    every (fun k =>
      let t := (slid I.body z).fetch k
      decide ((b z ≤ t → a z ≤ t) ∧ (t ≤ b z → t ≤ a z))) (slid I.body z).size := by
  apply every_mask
  rw [span,linear_depth]
  have := (indices h).2.1 z
  exact Nat.le_trans (m:=2^(s.length+4)) (by omega) (Nat.pow_le_pow_right (by decide) (by omega))

theorem scan_face (h : readBits3 s = some I) (a b : VecD Rat 3) :
    every (testFace I.body a b) (span s.length) = face I.body a b := by
  have u : face I.body a b =
      ((List.finRange 3).all fun z => every (testAxis I.body a b z) (span s.length)) := by
    simp only [scan_axis h,face]
  rw [u]
  apply Bool.eq_iff_iff.mpr
  simp only [every_iff,testFace,List.all_eq_true,List.mem_finRange,true_implies]
  exact ⟨fun q z k l => q k l z,fun q k l z => q z k l⟩

abbrev Flags := Bool × Bool × Bool
abbrev Cursor := Nat × Flags

def checksAt (I : Instance) (i j k : Nat) : Flags :=
  let a := (nodes I).fetch i
  let b := (nodes I).fetch j
  (testCube I.body a k && testCube I.body b k,testFace I.body a b k,testFace I.body b a k)

def combine (u v : Flags) : Flags := (u.1 && v.1,u.2.1 && v.2.1,u.2.2 && v.2.2)
def summary (I : Instance) (i j n : Nat) : Flags :=
  (every (fun k => (checksAt I i j k).1) n,
   every (fun k => (checksAt I i j k).2.1) n,
   every (fun k => (checksAt I i j k).2.2) n)

def ready (n : Nat) : Cursor := (span n,true,true,true)
def answer (I : Instance) (i j : Nat) (a : Flags) :=
  a.1 && (decide (∀ z, (nodes I).fetch i z=(nodes I).fetch j z) || (a.2.1 || a.2.2))

def finish (I : Instance) (i j : Nat) (c : Cursor) :=
  answer I i j (combine c.2 (summary I i j c.1))

theorem summary_start (h : readBits3 s = some I) (i j : Nat) :
    finish I i j (ready s.length) = shortLeg I i j := by
  simp only [finish,ready,summary,checksAt,every_and,scan_cube h,scan_face h,combine,
    Bool.true_and,answer,shortLeg,incidence]

theorem fold_step (p : Nat → Bool) (k : Nat) :
    every p (k+1) = (p k && every p k) := by rw [every]; cases p k <;> rfl

theorem summary_succ (I : Instance) (i j k : Nat) (v : Flags) :
    finish I i j (k+1,v) = finish I i j (k,combine v (checksAt I i j k)) := by
  simp only [finish,summary,combine,fold_step,Bool.and_assoc]

theorem summary_zero (I : Instance) (i j : Nat) (v : Flags) :
    finish I i j (0,v) = answer I i j v := by
  simp [finish,summary,combine,every]

end Upper


end Endpoint
end Rails
end Unified
