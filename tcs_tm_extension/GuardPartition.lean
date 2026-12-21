import GuardLevels

/-! First-stage partition, by binary search on a monotone aggregate.
Its variation pays once for each block or stationary collar, plus two
per marked slice. Output runs are represented by endpoints only. -/
namespace Wiring.Phase.Guards.Input
open Rank DAG
variable {g : Input} {a n e k i j : Nat}

def sum {α : Type} (L : List α) (f : α → Nat) := (L.map f).sum

theorem sum_order {α : Type} (L : List α) (f h : α → Nat)
    (inc : ∀ x ∈ L, f x ≤ h x) :
    sum L f ≤ sum L h ∧ (sum L f = sum L h → ∀ x ∈ L, f x = h x) := by
  induction L with
  | nil => simp [sum]
  | cons x xs ih =>
    have := inc x (by simp)
    obtain ⟨u,v⟩ := ih (fun t m => inc t (by simp [m]))
    simp only [sum,List.map_cons,List.sum_cons] at u v ⊢
    refine ⟨by omega,?_⟩
    intro eq y hy
    rcases List.mem_cons.mp hy with rfl|z
    · omega
    exact v (by omega) y z

def pin (i m : Nat) := if i < m then 0 else if i = m then 1 else 2

theorem pin_mono (l : i ≤ j) (m : Nat) : pin i m ≤ pin j m := by
  unfold pin; repeat' first | omega | split

def change (g : Input) (i : Nat) (c : Rule) := (g.color c 0 - g.color c i).toNat
def score (g : Input) (i : Nat) :=
  (g.block i - g.block 0).toNat + sum g.rules (g.change i) + sum g.marks (pin i)

def runBound (g : Input) (n : Nat) :=
  (g.block n - g.block 0).toNat + sum g.rules (fun c => allowance g.fmt c.axis) +
  2*g.marks.length + 1

theorem score_bound (g : Input) (n : Nat) : g.score n < g.runBound n := by
  have u := (sum_order g.rules (g.change n) (fun c => allowance g.fmt c.axis)
    (fun c _ => by
      have := tag_size g.fmt c.axis (g.pos c n) (g.pos c 0)
      unfold change color; omega)).1
  have m (L : List Nat) : sum L (pin n) ≤ 2*L.length := by
    induction L with
    | nil => simp [sum]
    | cons t r ih =>
      have v : pin n t ≤ 2 := by unfold pin; repeat' first | omega | split
      simp only [sum,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
      omega
  have := m g.marks; unfold score runBound; omega

theorem order (g : Input) (l : i ≤ j) : g.score i ≤ g.score j ∧
    (g.score i = g.score j → g.block i = g.block j ∧
      (∀ c ∈ g.rules, g.color c i = g.color c j) ∧ (∀ m ∈ g.marks, pin i m = pin j m)) := by
  have t : g.block i ≤ g.block j := band_mono _ (by unfold anchor; omega)
  have z : g.block 0 ≤ g.block i := band_mono _ (by unfold anchor; omega)
  have r := sum_order g.rules (g.change i) (g.change j) (fun c _ => by
    have := g.colors c l; unfold change; omega)
  have m := sum_order g.marks (pin i) (pin j) (fun x _ => pin_mono l x)
  unfold score
  refine ⟨by omega,?_⟩
  intro eq
  refine ⟨by omega,?_,m.2 (by omega)⟩
  intro c h
  have w := r.2 (by omega) c h
  have := g.colors c (Nat.zero_le i); have := g.colors c l
  unfold change at w; omega

theorem clean_of_equal (h : g.score a = g.score (a+n)) :
    g.Clean a n (level g.fmt (g.anchor a)) := by
  have same (i) (l : a ≤ i) (r : i ≤ a+n) : g.score a = g.score i := by
    have := (g.order l).1; have := (g.order r).1; omega
  have bd (i) (l : a ≤ i) (r : i ≤ a+n) := ((g.order l).2 (same i l r)).1
  refine ⟨bd,fun i l r => (same_level (bd i l r)).symm,
    fun c m i l r => ((g.order l).2 (same i l r)).2.1 c m,?_⟩
  intro i l r
  have marks := ((g.order (show i ≤ i+1 by omega)).2
    ((same i l (by omega)).symm.trans (same _ (by omega) (by omega)))).2.2
  unfold marked
  apply ite_eq_right
  rintro (m|m)
  · have := marks i m
    simp [pin,show ¬ i+1 < i by omega] at this
  have := marks (i+1) m
  simp [pin] at this

/-- First coordinate counts seams strictly before the next change.
The second counts outer midpoint evaluations. -/
def seekBy (label : Nat → Nat) (a n : Nat) : Nat × Nat :=
  let start := label a
  bisect (fun t => decide (label (a+t+1) = start)) (steps n) 0 n

theorem seek_ok (label : Nat → Nat) (rise : ∀ i j, i ≤ j → label i ≤ label j) (a n : Nat) :
    let t := seekBy label a n
    t.1 ≤ n ∧ t.2 ≤ steps n ∧ label a = label (a+t.1) ∧
    (t.1 < n → label a < label (a+t.1+1)) := by
  let p := fun i => decide (label (a+i+1) = label a)
  have mono : ∀ i j, i ≤ j → j < n → p j = true → p i = true := by
    intro i j ij _ h
    have := rise _ _ (show a ≤ a+i+1 by omega)
    have := rise _ _ (show a+i+1 ≤ a+j+1 by omega)
    simp only [p,decide_eq_true_eq] at h ⊢; omega
  obtain ⟨l,w,ok⟩ := prefix_ok p n mono
  change (seekBy label a n).1 ≤ n at l
  change ∀ i, i < n → (i < (seekBy label a n).1 ↔ p i = true) at ok
  refine ⟨l,w,?_,?_⟩
  · by_cases h : (seekBy label a n).1 = 0
    · simp [h]
    have u := (ok ((seekBy label a n).1-1) (by omega)).mp (by omega)
    simp only [p,decide_eq_true_eq,show a+((seekBy label a n).1-1)+1 = a+(seekBy label a n).1 by omega] at u
    exact u.symm
  intro h
  have u := ok _ h
  simp only [p,decide_eq_true_eq] at u
  have := rise _ _ (show a ≤ a+(seekBy label a n).1+1 by omega)
  omega

structure Run where
  start : Nat
  seams : Nat
  next : Bool
  deriving Repr

def partitionBy (label : Nat → Nat) : Nat → Nat → Nat → List Run
  | 0, _, _ => []
  | fuel+1, a, n =>
    let m := (seekBy label a n).1
    if m < n then ⟨a,m,true⟩ :: partitionBy label fuel (a+m+1) (n-m-1)
    else [⟨a,n,false⟩]

def blocks (g : Input) (runs : List Run) : Blocks g.Table := runs.map fun r =>
  (g.word r.start r.seams,if r.next then [g.seam (r.start+r.seams)] else [])

theorem break_word (g : Input) (a : Nat) (h : i < n) :
    g.word a i ++ g.seam (a+i) :: g.word (a+i+1) (n-i-1) = g.word a n := by
  have b : i < (g.word a n).length := by simpa
  have left := g.slice a n (i:=0) (j:=i) (by omega)
  simp only [List.drop_zero,Nat.add_zero] at left
  have right := g.slice a n (i:=i+1) (j:=n-i-1) (by omega)
  rw [show n-i-1 = ((g.word a n).drop (i+1)).length by simp; omega,List.take_length,
    ← Nat.add_assoc,List.length_drop,word_length,show n-(i+1) = n-i-1 by omega] at right
  have mid : (g.word a n)[i] = g.seam (a+i) := by simp [word]
  rw [← left,← right,← mid,← List.drop_eq_getElem_cons b,List.take_append_drop]

theorem partition_ok (g : Input) (label : Nat → Nat) (rise : ∀ i j, i ≤ j → label i ≤ label j) (fuel a n : Nat) (enough : label (a+n) < label a + fuel) :
    let R := partitionBy label fuel a n
    R.length ≤ fuel ∧ stitch (g.blocks R) = g.word a n ∧
    ∀ r ∈ R, a ≤ r.start ∧ r.start+r.seams ≤ a+n ∧ label r.start = label (r.start+r.seams) := by
  induction fuel generalizing a n with
  | zero =>
    have := rise _ _ (show a ≤ a+n by omega); omega
  | succ fuel ih =>
    let m := (seekBy label a n).1
    obtain ⟨l,_,eq,gt⟩ := seek_ok label rise a n
    by_cases h : m < n
    · have inc := gt h
      have need : label (a+m+1+(n-m-1)) < label (a+m+1) + fuel := by
        rw [show a+m+1+(n-m-1)=a+n by omega]
        change label a < label (a+m+1) at inc
        omega
      obtain ⟨bound,s,ok⟩ := ih (a+m+1) (n-m-1) need
      simp only [partitionBy,show (seekBy label a n).1 = m from rfl,ite_eq_left h,List.length_cons]
      refine ⟨by omega,?_,?_⟩
      · rw [blocks,List.map_cons,stitch]
        unfold blocks at s
        simp only [s,↓reduceIte,List.cons_append,List.nil_append]
        exact g.break_word a h
      intro r t
      rcases List.mem_cons.mp t with rfl|u
      · exact ⟨Nat.le_refl _,Nat.add_le_add_left l _,eq⟩
      obtain ⟨v,w,t⟩ := ok r u
      exact ⟨by omega,by omega,t⟩
    have same : (seekBy label a n).1 = n := by unfold m at h; omega
    rw [same] at eq
    simp [partitionBy,same,blocks,stitch,eq]

end Wiring.Phase.Guards.Input
