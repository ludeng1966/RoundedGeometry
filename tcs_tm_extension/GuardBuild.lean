import GuardCertificate

/-! Construct the plan as data without materializing the expanded
trace. Only short direct scans and marked seams call the leaf builder
in the compressed branch. -/
namespace Wiring.Phase.Guards.Input
open Rank DAG
open Frame (pow2 pos2)
variable {g : Input} {a n d k e t p : Nat} {S : List Nat}

def Good (g : Input) (cost a n : Nat) (P : Plan g.Table) :=
  P.trace = g.word a n ∧ P.cost ≤ cost

def raw (g : Input) (a n : Nat) := Plan.direct (g.word a n)

theorem raw_ok (g : Input) (a : Nat) (h : n ≤ 7) : g.Good 14 a n (g.raw a n) := by
  obtain ⟨r,s⟩ := Plan.direct_ok (g.word a n)
  rw [word_length] at s
  exact ⟨r,by unfold raw; omega⟩

def repeatPlan (k p : Nat) (part : Nat → Nat → Plan g.Table) (a n : Nat) : Plan g.Table :=
  if 2*p ≤ n then
    let m := n/p
    .join (.share (part a p) (binary k m)) (part (a+m*p) (n-m*p))
  else part a n

theorem repeat_ok {cost : Nat} {part : Nat → Nat → Plan g.Table} (w : n < 2^k)
    (pos : 0 < p) (period : Period p (g.word a n))
    (ok : ∀ i j, a ≤ i → i+j ≤ a+n → j < 2*p → g.Good cost i j (part i j)) :
    g.Good (2*cost+2*k+1) a n (repeatPlan (g:=g) k p part a n) := by
  unfold repeatPlan
  split
  · rename_i l
    have le := Nat.div_mul_le_self n p
    have small := Nat.mod_lt n pos
    rw [Nat.mod_eq_sub_div_mul] at small
    obtain ⟨f,b⟩ := ok a p (by omega) (by omega) (by omega)
    obtain ⟨h,u⟩ := ok (a+n/p*p) (n-n/p*p) (by omega) (by omega) (by omega)
    obtain ⟨code,size⟩ := binary_ok (Nat.lt_of_le_of_lt (Nat.div_le_self n p) w) (g.word a p)
    have left := g.slice a n (i:=0) (j:=p) (by omega)
    simp only [List.drop_zero,Nat.add_zero] at left
    have right := g.slice a n (i:=n/p*p) (j:=n-n/p*p) (by omega)
    have len : ((g.word a n).drop (n/p*p)).length = n-n/p*p := by simp
    have rt : (g.word a n).drop (n/p*p) = g.word (a+n/p*p) (n-n/p*p) := by
      rw [← right,← len,List.take_length]
    constructor
    · simp only [Plan.trace,f,h,code]
      rw [← left,← rt]
      exact repeated period (by simpa)
    simp only [Plan.cost]
    omega
  rename_i l
  obtain ⟨h,b⟩ := ok a n (by omega) (by omega) (by omega)
  exact ⟨h,by omega⟩

def assemble (g : Input) (part : Nat → Nat → Plan g.Table) : List Run → Plan g.Table
  | [] => .empty
  | r::rs =>
    let tail := assemble g part rs
    let next := if r.next then Plan.seam (g.seam (r.start+r.seams)) else .empty
    .join (part r.start r.seams) (.join next tail)

theorem assemble_ok {cost : Nat} (g : Input) (part : Nat → Nat → Plan g.Table)
    (R : List Run) (ok : ∀ r ∈ R, g.Good cost r.start r.seams (part r.start r.seams)) :
    (g.assemble part R).trace = stitch (g.blocks R) ∧
    (g.assemble part R).cost ≤ R.length * (cost+4) := by
  induction R with
  | nil => exact ⟨rfl,by simp [assemble,Plan.cost]⟩
  | cons r rs ih =>
    obtain ⟨x,y⟩ := ok r (by simp)
    obtain ⟨v,w⟩ := ih (fun u m => ok u (by simp [m]))
    unfold blocks at v ⊢
    cases e : r.next <;>
      simp only [assemble,e,↓reduceIte,Bool.false_eq_true,Plan.trace,Plan.cost,
        List.map_cons,stitch,x,v,List.length_cons,Nat.succ_mul rs.length] <;> exact ⟨trivial,by omega⟩

def lattice (g : Input) (a t i : Nat) :=
  (phase (pow2 t) (g.Y i) - phase (pow2 t) (g.Y a)).toNat

theorem lattice_rise (g : Input) (a t i j : Nat) (h : i ≤ j) :
    g.lattice a t i ≤ g.lattice a t j := by
  have := phase_mono (pos2 t) (g.rising h)
  unfold lattice; omega

theorem lattice_limit (g : Input) (w : g.Y (a+n) - g.Y a < 16*pow2 t) :
    g.lattice a t (a+n) < g.lattice a t a + 35 := by
  have p := pos2 t
  have m := (Int.ediv_lt_iff_lt_mul p).mp
    (show g.Y a / pow2 t < g.Y a / pow2 t + 1 by omega)
  have v : g.Y (a+n)/pow2 t < g.Y a / pow2 t + 17 := by
    rw [Int.ediv_lt_iff_lt_mul p,Int.add_mul]
    rw [Int.add_mul,Int.one_mul] at m
    omega
  unfold lattice phase
  repeat' first | omega | split

theorem lattice_eq {i j : Nat} (l : a ≤ i)
    (eq : g.lattice a t i = g.lattice a t (i+j)) :
    ∀ z, pow2 t ∣ z →
      (g.Y i < z ↔ g.Y (i+j) < z) ∧ (g.Y i = z ↔ g.Y (i+j) = z) := by
  have u := phase_mono (pos2 t) (g.rising l)
  have v := phase_mono (pos2 t) (g.rising (show a ≤ i+j by omega))
  unfold lattice at eq
  exact fun _ m => same_cell (pos2 t) (by omega) m

def subdivide (g : Input) (t : Nat) (part : Nat → Nat → Plan g.Table) (a n : Nat) :=
  g.assemble part (partitionBy (g.lattice a t) 35 a n)

theorem subdivide_ok {cost : Nat} {part : Nat → Nat → Plan g.Table}
    (w : g.Y (a+n) - g.Y a < 16*pow2 t)
    (ok : ∀ i j, a ≤ i → i+j ≤ a+n →
      (∀ z, pow2 t ∣ z → (g.Y i < z ↔ g.Y (i+j) < z) ∧ (g.Y i = z ↔ g.Y (i+j) = z)) →
      g.Good cost i j (part i j)) :
    g.Good (35*(cost+4)) a n (g.subdivide t part a n) := by
  obtain ⟨len,exactly,groups⟩ := g.partition_ok (g.lattice a t) (g.lattice_rise _ _) 35 a n
    (g.lattice_limit w)
  have q := g.assemble_ok (cost:=cost) part (partitionBy (g.lattice a t) 35 a n)
    (fun r m => by
      obtain ⟨x,y,z⟩ := groups r m
      exact ok r.start r.seams x y (lattice_eq x z))
  exact ⟨q.1.trans exactly,Nat.le_trans q.2 (Nat.mul_le_mul_right _ len)⟩

end Wiring.Phase.Guards.Input
