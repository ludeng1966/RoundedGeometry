import GuardBands

/-! Cut order on a seam, including interactions between frozen
and moving thresholds. The two anchor origins may differ. -/
namespace Wiring.Phase.Guards
open Rank
open Frame (pow2 pos2 pow2_mono pow2_add pow2_step)
variable {F : Format} {x y z a b i j : Int} {c d : Rule} {top : Nat}

theorem unit_pos (e : Nat) : 0 < unit e := pos2 _

theorem bracket (F : Format) (c : Rule) (y : Int) (l : c.axis.a ≤ last F c y)
    (r : last F c y < c.axis.b) (h : band F (last F c y) = band F (last F c y+1)) :
    y+tick F (last F c y) < threshold F c.w ∧
    threshold F c.w ≤ y+tick F (last F c y)+unit (level F (last F c y)) := by
  have v := (locate_ok F c y).2.2.2
  have m := v (last F c y) l (by omega)
  have n := v (last F c y+1) (by omega) (by omega)
  have t := linear_tick h
  rw [show last F c y+1-last F c y = 1 by omega,Int.one_mul] at t
  omega

theorem bounds (c : Rule) (F : Format) (x : Int) :
    rankAt F c x - 1 ≤ last F c x ∧ last F c x ≤ rankAt F c x := by
  unfold rankAt; cases c.bump <;> simp <;> omega

theorem rigid (m n h : Int) (p : 0 < h)
    (l : m*h < n*h+h) (r : n*h < m*h+h) : m=n := by
  by_cases e : m=n
  · exact e
  rcases (show m+1 ≤ n ∨ n+1 ≤ m by omega) with k|k
  · have g := Int.mul_le_mul_of_nonneg_right k (Int.le_of_lt p)
    rw [Int.add_mul,Int.one_mul] at g; omega
  have g := Int.mul_le_mul_of_nonneg_right k (Int.le_of_lt p)
  rw [Int.add_mul,Int.one_mul] at g; omega

structure Motion (F : Format) (c : Rule) (x y : Int) : Prop where
  down : rankAt F c y ≤ rankAt F c x
  moving : rankAt F c y < rankAt F c x →
    Free F c.axis (rankAt F c y) (rankAt F c x) ∧
    y-x = (rankAt F c x - rankAt F c y) * unit (level F (rankAt F c y)) ∧
    rankAt F c x % 2 = rankAt F c y % 2

theorem motion (ord : x ≤ y) (eq : tag F c.axis (rankAt F c y) = tag F c.axis (rankAt F c x))
    (aligned : rankAt F c y < rankAt F c x →
      ∃ n : Int, y-x = (2*n)*unit (level F (rankAt F c y))) :
    Motion F c x y := by
  refine ⟨anti F c ord,?_⟩
  intro m
  have g := collar (range F c y).1 (range F c x).2 m eq
  have l := g.left; have r := g.right
  have := bounds c F x; have := bounds c F y
  have u := g.all (last F c x) (by omega) (by omega)
  have v := g.all (last F c y) (by omega) (by omega)
  have ax := bracket F c x (by omega) (by omega)
    (u.symm.trans (g.all _ (by omega) (by omega)))
  have ay := bracket F c y (by omega) (by omega)
    (v.symm.trans (g.all _ (by omega) (by omega)))
  have lin := linear_tick (v.symm.trans u)
  rw [← same_level u] at ax
  rw [← same_level v] at ay lin
  obtain ⟨n,w⟩ := aligned m
  have k := rigid (last F c x - last F c y) (2*n) _ (unit_pos (level F (rankAt F c y)))
    (by omega) (by omega)
  have d : rankAt F c x - rankAt F c y = 2*n := by unfold rankAt; omega
  exact ⟨g,by rw [d,w],by omega⟩

theorem Motion.odd (h : Motion F c x y) : rankAt F c x%2 = rankAt F c y%2 := by
  by_cases e : rankAt F c x = rankAt F c y
  · rw [e]
  exact (h.moving (by have := h.down; omega)).2.2

theorem Motion.ends (h : Motion F c x y) :
    (rankAt F c x = c.axis.a ↔ rankAt F c y = c.axis.a) ∧
    (rankAt F c x = c.axis.b ↔ rankAt F c y = c.axis.b) := by
  have := h.down
  by_cases e : rankAt F c x = rankAt F c y
  · simp [e]
  have g := (h.moving (by omega)).1
  have := g.left; have := g.right; omega

/-- A stationary threshold would have to be bracketed at both times
inside a single spacing. Motion by at least one spacing excludes this. -/
theorem match_shift (p : Motion F c x y) (q : Motion F d a b)
    (axes : c.axis = d.axis) (drift : y-x = b-a)
    (m : rankAt F c y < rankAt F c x)
    (left : rankAt F c y ≤ rankAt F d a + 1)
    (right : rankAt F d b ≤ rankAt F c x + 1) :
    rankAt F c x - rankAt F c y = rankAt F d a - rankAt F d b := by
  obtain ⟨g,eq,_⟩ := p.moving m
  have := p.down; have := q.down
  have pos := unit_pos (level F (rankAt F c y))
  by_cases mv : rankAt F d b < rankAt F d a
  · obtain ⟨v,eq',_⟩ := q.moving mv
    let z := max (rankAt F c y) (rankAt F d b)
    have same := (g.all z (by unfold z; omega) (by unfold z; omega)).trans
      (v.all z (by unfold z; omega) (by unfold z; omega)).symm
    rw [← same_level same] at eq'
    exact rigid _ _ _ pos (by omega) (by omega)
  have la := g.left; have rb := g.right
  rw [axes] at la rb
  have := bounds d F a
  have same := g.all (last F d a) (by omega) (by omega)
  have next := same.symm.trans (g.all (last F d a + 1) (by omega) (by omega))
  have stationary : last F d b = last F d a := by
    unfold rankAt at mv
    have w := q.down
    unfold rankAt at w
    omega
  have br := bracket F d a (by omega) (by omega) next
  have br' := bracket F d b (by omega) (by omega) (by rw [stationary]; exact next)
  rw [stationary] at br'
  rw [← same_level same] at br
  have t := Int.mul_le_mul_of_nonneg_right
    (show 1 ≤ rankAt F c x - rankAt F c y by omega) (Int.le_of_lt pos)
  rw [Int.one_mul] at t
  omega

/-- A two-sided comparison records equality, order and both unit gaps. -/
def cmp (i j : Int) := max (-2) (min 2 (i-j))

theorem compare_shift (p : Motion F c x y) (q : Motion F d a b)
    (axes : c.axis = d.axis) (drift : y-x = b-a) :
    cmp (rankAt F c x) (rankAt F d a) = cmp (rankAt F c y) (rankAt F d b) := by
  have := p.down; have := q.down
  unfold cmp
  by_cases l : rankAt F c y ≤ rankAt F d a+1
  · by_cases r : rankAt F d b ≤ rankAt F c x+1
    · by_cases m : rankAt F c y < rankAt F c x
      · have := match_shift p q axes drift m l r; omega
      by_cases n : rankAt F d b < rankAt F d a
      · have := match_shift q p axes.symm drift.symm n r l; omega
      omega
    omega
  omega

end Wiring.Phase.Guards
