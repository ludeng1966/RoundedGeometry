import GuardGrid

/-! A seam exposes both slices. Its table stores all order, adjacency,
tie and clipping data needed for the rank predicates. Marked seams also
expose their original index, so attached probe data can be arbitrary. -/
namespace Wiring.Phase.Guards
open Rank DAG

structure Input where
  fmt : Format
  origin : Int
  rules : List Rule
  marks : List Nat

namespace Input
variable {g : Input} {a n e k top i j : Nat} {S : List Nat} {c : Rule}

def anchor (g : Input) (j : Nat) := g.origin+(j:Int)
def Y (g : Input) (j : Nat) := tick g.fmt (g.anchor j)
def pos (g : Input) (c : Rule) (j : Nat) := rankAt g.fmt c (g.Y j)
def scale (g : Input) (c : Rule) (j : Nat) := level g.fmt (g.pos c j)
def color (g : Input) (c : Rule) (j : Nat) := tag g.fmt c.axis (g.pos c j)
def block (g : Input) (j : Nat) := band g.fmt (g.anchor j)
def marked (g : Input) (j : Nat) : Option Nat :=
  if j ∈ g.marks ∨ j+1 ∈ g.marks then some j else none

abbrev Key (g : Input) := {c // c ∈ g.rules} × Bool
abbrev Table (g : Input) := Option Nat × Int ×
  (g.Key → Int × Bool × Bool) × (g.Key → g.Key → Int)

def read (g : Input) (j : Nat) (u : g.Key) := g.pos u.1.val (j+u.2.toNat)
def seam (g : Input) (j : Nat) : g.Table :=
  (g.marked j,g.anchor j%2,
   fun u => (g.read j u%2,decide (g.read j u = u.1.val.axis.a),
              decide (g.read j u = u.1.val.axis.b)),
   fun u v => if u.1.val.axis = v.1.val.axis then cmp (g.read j u) (g.read j v) else 0)

def word (g : Input) (a n : Nat) := (List.range n).map (fun i => g.seam (a+i))

@[simp] theorem word_length (g : Input) (a n : Nat) : (g.word a n).length = n := by
  simp [word]

theorem slice (g : Input) (a n : Nat) (h : i+j ≤ n) :
    ((g.word a n).drop i).take j = g.word (a+i) j := by
  apply List.ext_getElem
  · simp; omega
  intro t l r
  simp only [List.getElem_take,List.getElem_drop,word,List.getElem_map,List.getElem_range,
    Nat.add_assoc]

theorem rising (g : Input) (l : i ≤ j) : g.Y i ≤ g.Y j :=
  tick_mono _ (by unfold anchor; omega)
theorem falling (g : Input) (c : Rule) (l : i ≤ j) : g.pos c j ≤ g.pos c i :=
  anti _ _ (g.rising l)
theorem colors (g : Input) (c : Rule) (l : i ≤ j) : g.color c j ≤ g.color c i :=
  (tag_step _ _ (g.falling c l)).1

structure Clean (g : Input) (a n e : Nat) : Prop where
  band : ∀ i, a ≤ i → i ≤ a+n → g.block a = g.block i
  spacing : ∀ i, a ≤ i → i ≤ a+n → level g.fmt (g.anchor i) = e
  labels : ∀ c ∈ g.rules, ∀ i, a ≤ i → i ≤ a+n → g.color c a = g.color c i
  unmarked : ∀ i, a ≤ i → i < a+n → g.marked i = none

theorem Clean.sub (p : g.Clean a n e) (b : a ≤ i) (u : i+j ≤ a+n) : g.Clean i j e :=
  ⟨fun t l r => (p.band i b (by omega)).symm.trans (p.band t (by omega) (by omega)),
    fun t l r => p.spacing t (by omega) (by omega),
    fun c m t l r => (p.labels c m i b (by omega)).symm.trans (p.labels c m t (by omega) (by omega)),
    fun t l r => p.unmarked t (by omega) (by omega)⟩

theorem Clean.diff (p : g.Clean a n e) (l : a ≤ i) (r : i+j ≤ a+n) :
    g.Y (i+j) - g.Y i = (j:Int)*unit e := by
  have eq : Wiring.Phase.Guards.band g.fmt (g.anchor i) = Wiring.Phase.Guards.band g.fmt (g.anchor (i+j)) :=
    (p.band i l (by omega)).symm.trans (p.band _ (by omega) r)
  unfold Y
  rw [linear_tick eq,p.spacing i l (by omega),
    show g.anchor (i+j)-g.anchor i = (j:Int) by unfold anchor; omega]

/-- Only the two endpoint cuts are consulted. -/
def Covers (g : Input) (a n e : Nat) (S : List Nat) : Prop :=
  ∀ c ∈ g.rules, g.pos c a ≠ g.pos c (a+n) → e < g.scale c (a+n) → g.scale c (a+n) ∈ S

theorem Clean.scale_eq (p : g.Clean a n e) (m : c ∈ g.rules)
    (l : a ≤ i) (r : i ≤ a+n) : g.scale c i = g.scale c (a+n) := by
  have u := g.falling c r
  by_cases eq : g.pos c (a+n) = g.pos c i
  · simp only [scale,eq]
  have w : tag g.fmt c.axis (g.pos c (a+n)) = tag g.fmt c.axis (g.pos c i) :=
    (p.labels c m _ (by omega) (by omega)).symm.trans (p.labels c m i l r)
  have t : Free g.fmt c.axis (g.pos c (a+n)) (g.pos c i) := collar (range g.fmt c (g.Y (a+n))).1 (range g.fmt c (g.Y i)).2
    (show g.pos c (a+n) < g.pos c i by omega) w
  exact (same_level (t.all (g.pos c i) (by omega) (by omega))).symm

theorem Covers.sub (q : g.Covers a n e S) (p : g.Clean a n e)
    (l : a ≤ i) (r : i+j ≤ a+n) : g.Covers i j e S := by
  intro c m change coarse
  have eq := p.scale_eq m (i:=i+j) (by omega) r
  rw [eq] at coarse ⊢
  have := g.falling c l; have := g.falling c r
  have := g.falling c (show i ≤ i+j by omega)
  exact q c m (by omega) coarse

theorem Clean.periodic (p : g.Clean a n e) (q : g.Covers a n e S)
    (h : e ≤ top) (bound : ∀ t ∈ S, t ≤ top) :
    Period (periodSteps e top) (g.word a n) := by
  let b := periodSteps e top
  have drift (i) (l : a ≤ i) (r : i+b ≤ a+n) : g.Y (i+b) - g.Y i = 2*unit top :=
    (p.diff l r).trans (period_tick h)
  have mv (i) (l : a ≤ i) (r : i+b ≤ a+n) (c) (m : c ∈ g.rules) :
      Motion g.fmt c (g.Y i) (g.Y (i+b)) := by
    apply motion (g.rising (by omega))
      ((p.labels c m (i+b) (by omega) r).symm.trans (p.labels c m i l (by omega)))
    intro different
    rw [drift i l r]
    apply aligned
    change g.scale c (i+b) ≤ top
    by_cases v : e < g.scale c (i+b)
    · exact bound _ (q.sub p l r c m (Ne.symm (Int.ne_of_lt different)) v)
    omega
  intro t r
  rw [word_length] at r
  change b+t < n at r
  simp only [word,List.getElem_map,List.getElem_range]
  change g.seam (a+(b+t)) = g.seam (a+t)
  rw [show a+(b+t)=a+t+b by omega]
  have par : g.anchor (a+t+b)%2 = g.anchor (a+t)%2 := by
    unfold anchor b periodSteps; omega
  have cells (u : g.Key) : Motion g.fmt u.1.val (g.Y (a+t+u.2.toNat)) (g.Y (a+t+b+u.2.toNat)) := by
    rw [show a+t+b+u.2.toNat=a+t+u.2.toNat+b by omega]
    exact mv _ (by omega) (by cases u.2 <;> simp <;> omega) _ u.1.property
  have shift (u : g.Key) : g.Y (a+t+b+u.2.toNat)-g.Y (a+t+u.2.toNat) = 2*unit top := by
    rw [show a+t+b+u.2.toNat=a+t+u.2.toNat+b by omega]
    exact drift _ (by omega) (by cases u.2 <;> simp <;> omega)
  rw [seam,seam,par,p.unmarked (a+t) (by omega) (by omega),
    p.unmarked (a+t+b) (by omega) (by omega)]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext ?_) (funext ?_)))
  · intro u
    exact Prod.ext (cells u).odd.symm (Prod.ext
      (by apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact (cells u).ends.1.symm)
      (by apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact (cells u).ends.2.symm))
  intro u
  funext v
  dsimp only
  split
  · rename_i axes
    exact (compare_shift (cells u) (cells v) axes ((shift u).trans (shift v).symm)).symm
  rfl

end Input
end Wiring.Phase.Guards
