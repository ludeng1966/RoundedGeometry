import PhaseNumbers

/-! Source-level trace of the phase compiler. A job is one invocation
of a dispatcher, an endpoint scan, a direct seam, a split into at most
35 stretches, a powering schedule, or an assembly step. Direct spans
charge each emitted seam separately. -/
namespace Wiring.Phase.Guards.Input
open DAG
variable {g : Input} {a n k e t d p : Nat} {S : List Nat}

def scanJobs (_ n : Nat) := n+1

def repeatJobs (p : Nat) (f : Nat → Nat → Nat) (a n : Nat) :=
  if 2*p ≤ n then
    let t := n/p*p
    2 + f a p + f (a+t) (n-t)
  else 1 + f a n

def assembleJobs (f : Nat → Nat → Nat) : List Run → Nat
  | [] => 0
  | r::rs => 2 + f r.start r.seams + assembleJobs f rs

def splitJobs (g : Input) (t : Nat) (f : Nat → Nat → Nat) (a n : Nat) :=
  1 + assembleJobs f (partitionBy (g.lattice a t) 35 a n)

def jobs (g : Input) (e : Nat) : Nat → List Nat → Nat → Nat → Nat
  | 0, _, a, n => repeatJobs 2 scanJobs a n
  | d+1, S, a, n =>
    let t := coarsest e S
    let part := if t ≤ e+1 then scanJobs else g.splitJobs (t-1) (g.jobs e d (S.erase t))
    repeatJobs (periodSteps e t) part a n

def segmentJobs (g : Input) (d a n : Nat) :=
  1 + g.jobs (level g.fmt (g.anchor a)) d (g.levelsAt a n) a n

def compilerJobs (g : Input) (n : Nat) :=
  let rs := g.runs n
  let k := steps n
  let d := g.height rs
  if 2*n ≤ rs.length*(2*(2*k+281)*70^d+4) then scanJobs 0 n
  else assembleJobs (g.segmentJobs d) rs

def FitsJobs (g : Input) (f : Nat → Nat → Nat) (part : Nat → Nat → Plan g.Table)
    (b : Nat) := ∀ a n, f a n ≤ 4*(part a n).cost + b

theorem scan_fit (g : Input) : g.FitsJobs scanJobs g.raw 1 := by
  intro a n
  have b := (Plan.direct_ok (g.word a n)).2
  rw [word_length] at b
  unfold scanJobs raw; omega

theorem assemble_fit {f : Nat → Nat → Nat} {part : Nat → Nat → Plan g.Table}
    (h : g.FitsJobs f part 3) (R : List Run) :
    assembleJobs f R ≤ 4*(g.assemble part R).cost := by
  induction R with
  | nil => simp [assembleJobs]
  | cons r rs ih =>
    have := h r.start r.seams
    simp only [assembleJobs,assemble,Plan.cost]
    omega

theorem split_fit {f : Nat → Nat → Nat} {part : Nat → Nat → Plan g.Table}
    (h : g.FitsJobs f part 2) (t : Nat) :
    g.FitsJobs (g.splitJobs t f) (g.subdivide t part) 1 := by
  intro a n
  have e : g.FitsJobs f part 3 := fun i j => Nat.le_trans (h i j) (by omega)
  have b := assemble_fit e (partitionBy (g.lattice a t) 35 a n)
  unfold splitJobs subdivide; omega

theorem repeat_fit {f : Nat → Nat → Nat} {part : Nat → Nat → Plan g.Table}
    (h : g.FitsJobs f part 1) (k p : Nat) :
    g.FitsJobs (repeatJobs p f) (repeatPlan (g:=g) k p part) 2 := by
  intro a n
  unfold repeatJobs repeatPlan
  split
  · simp only [Plan.cost]
    have := h a p; have := h (a+n/p*p) (n-n/p*p)
    omega
  have := h a n
  omega

theorem jobs_fit (g : Input) (k e d : Nat) (S : List Nat) :
    g.FitsJobs (g.jobs e d S) (g.recurse k e d S) 2 := by
  induction d generalizing S with
  | zero =>
    intro a n
    rw [jobs,recurse]
    exact repeat_fit (g.scan_fit) _ _ a n
  | succ d ih =>
    intro a n
    rw [jobs,recurse]
    dsimp only
    split
    · exact repeat_fit (g.scan_fit) _ _ a n
    exact repeat_fit (split_fit (ih _) _) _ _ a n

theorem segment_fit (g : Input) (k d : Nat) :
    g.FitsJobs (g.segmentJobs d) (g.segment k d) 3 := by
  intro a n
  have := g.jobs_fit k (level g.fmt (g.anchor a)) d (g.levelsAt a n) a n
  unfold segmentJobs segment
  omega

theorem compiler_fit (g : Input) (n : Nat) :
    g.compilerJobs n ≤ 4*(g.build n).cost + 1 := by
  unfold compilerJobs build
  dsimp only
  split
  · exact g.scan_fit _ _
  exact Nat.le_trans (assemble_fit (g.segment_fit _ _) _) (Nat.le_add_right ..)

end Wiring.Phase.Guards.Input
