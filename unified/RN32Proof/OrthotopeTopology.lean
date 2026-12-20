import RN32Proof.RN32Dyadic
namespace RN
structure Seg where
  a : Int
  b : Int
  deriving Inhabited, Repr, DecidableEq
def Seg.has (r : Seg) (i : Int) := r.a ≤ i && i ≤ r.b
def Seg.live (r : Seg) := r.a ≤ r.b
def overlap (x y : Seg) := x.a ≤ y.b && y.a ≤ x.b
def near (x y : Seg) := x.a ≤ y.b+1 && y.a ≤ x.b+1
def owns (x y : Seg) := overlap x y ||
  (x.b+1 == y.a && x.b%2 == 0) || (y.b+1 == x.a && x.a%2 == 0)

-- Order coordinates: wall i is 2i+1, centre i is 2i.
def hull (r : Seg) (z : Int) := 2*r.a-1 ≤ z ∧ z ≤ 2*r.b+1
def body (r : Seg) (z : Int) := hull r z ∧
  (z = 2*r.a-1 → r.a%2 = 0) ∧ (z = 2*r.b+1 → r.b%2 = 0)
theorem axis_vote (x y : Seg) (hx : x.live) (hy : y.live) :
    (∃ z, body x z ∧ hull y z) ↔ owns x y := by
  simp only [body,hull,owns,overlap,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq,Seg.live] at *
  constructor
  · rintro ⟨z,h⟩; omega
  · rintro ((h|h)|h)
    · exact ⟨2*max x.a y.a,by omega⟩
    · exact ⟨2*x.b+1,by omega⟩
    · exact ⟨2*x.a-1,by omega⟩

variable {d : Nat}
abbrev Box (d : Nat) := Fin d → Seg
def meets (x y : Box d) := ∃ z : Fin d → Int, ∀ i, body (x i) (z i) ∧ hull (y i) (z i)
theorem directed (x y : Box d) (hx : ∀ i, (x i).live) (hy : ∀ i, (y i).live) :
    meets x y ↔ ∀ i, owns (x i) (y i) := by
  constructor
  · rintro ⟨z,h⟩ i; exact (axis_vote _ _ (hx i) (hy i)).mp ⟨_,h i⟩
  · intro h
    have w := fun i => (axis_vote _ _ (hx i) (hy i)).mpr (h i)
    exact ⟨_,fun i => Classical.choose_spec (w i)⟩
theorem contact (x y : Box d) (hx : ∀ i, (x i).live) (hy : ∀ i, (y i).live) :
    meets x y ∨ meets y x ↔ (∀ i, owns (x i) (y i)) ∨ (∀ i, owns (y i) (x i)) := by
  rw [directed x y hx hy,directed y x hy hx]

def face (x y : Box d) := (∀ i, ∃ z, hull (x i) z ∧ hull (y i) z) ∧
  ∀ i j, (¬ ∃ z, 2*(x i).a-1 < z ∧ z < 2*(x i).b+1 ∧ 2*(y i).a-1 < z ∧ z < 2*(y i).b+1) →
    (¬ ∃ z, 2*(x j).a-1 < z ∧ z < 2*(x j).b+1 ∧ 2*(y j).a-1 < z ∧ z < 2*(y j).b+1) → i = j
theorem face_iff (x y : Box d) (hx : ∀ i, (x i).live) (hy : ∀ i, (y i).live) :
    face x y ↔ (∀ i, near (x i) (y i)) ∧
      ∀ i j, ¬ overlap (x i) (y i) → ¬ overlap (x j) (y j) → i = j := by
  have a (i : Fin d) : (∃ z, hull (x i) z ∧ hull (y i) z) ↔ near (x i) (y i) := by
    have u := hx i; have v := hy i
    simp only [hull,near,Seg.live,Bool.and_eq_true,decide_eq_true_eq] at *
    constructor
    · rintro ⟨z,h⟩; omega
    · intro h; exact ⟨2*max (x i).a (y i).a-1,by omega⟩
  have b (i : Fin d) : (∃ z, 2*(x i).a-1 < z ∧ z < 2*(x i).b+1 ∧
      2*(y i).a-1 < z ∧ z < 2*(y i).b+1) ↔ overlap (x i) (y i) := by
    have u := hx i; have v := hy i
    simp only [overlap,Seg.live,Bool.and_eq_true,decide_eq_true_eq] at *
    constructor
    · rintro ⟨z,h⟩; omega
    · intro h; exact ⟨2*max (x i).a (y i).a,by omega⟩
  simp only [face,a,b]
end RN
