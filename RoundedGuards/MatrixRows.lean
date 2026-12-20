import Slice
namespace Wiring
variable {f : Formula} {L : Layout f} {p q : Post} {b c : Bridge} {x y r s : Int} {j k a i : Nat}
variable {D : Stops}

/-- A surviving lane can be a literal row or the fourth (bypass) row. -/
def Cross (L : Layout f) (D : Stops) (c : Nat) :=
  ∃ i, i ≤ 3 ∧ Through L D (.lane c i)
def AllCross (L : Layout f) (D : Stops) := ∀ c, c < f.m → Cross L D c

abbrev StationInk := Nat → Port → Bool

structure InkRules (L : Layout f) (D : Stops) (u : StationInk) : Prop where
  wire : ∀ j g, ValidBridge f (.wire j g) → Through L D (.wire j g) →
    u (j+1) g.parent = u j g.child
  leaf : AllCross L D → u 0 .low = u 0 .high

/-- Colour each junction before the first failed clause like the entry.
All later junctions receive the exit colour. -/
noncomputable def junction (L : Layout f) (D : Stops) (u : StationInk) (i : Nat) : Bool :=
  open Classical in
  if ∀ c, c < i → Cross L D c then u 0 .low else u 0 .high

def jointIndex (i : Nat) (far : Bool) :=
  if far = decide (i%2 = 0) then i+1 else i

noncomputable def postInk (L : Layout f) (D : Stops) (u : StationInk) : Post → Bool
  | .station j a => u j a
  | .clause i b => junction L D u (jointIndex i b)
  | .back => u 0 .high

variable {u : StationInk}

theorem joint_zero : junction L D u 0 = u 0 .low := by
  unfold junction
  rw [ite_eq_left (by intro c h; omega)]

theorem joint_last (v : InkRules L D u) : junction L D u f.m = u 0 .high := by
  unfold junction
  split
  · exact v.leaf (by assumption)
  rfl

theorem joint_same (h : Cross L D i) : junction L D u i = junction L D u (i+1) := by
  have w : (∀ c, c < i → Cross L D c) ↔ ∀ c, c < i+1 → Cross L D c := by
    constructor
    · intro k c hc
      by_cases e : c = i
      · exact e.symm ▸ h
      exact k c (by omega)
    exact fun k c hc => k c (by omega)
  unfold junction
  split <;> split <;> grind

theorem seam_index {b : Bool} (h : seam f i b = true) :
    jointIndex i b = jointIndex (i+1) b := by
  simp only [seam,Bool.and_eq_true,beq_iff_eq] at h
  rw [h.2]
  unfold jointIndex
  simp only [ite_true]
  have : decide (i%2=0) ≠ decide ((i+1)%2=0) := by
    by_cases k : i%2 = 0
    · simp [k,show (i+1)%2 ≠ 0 by omega]
    simp [k,show (i+1)%2 = 0 by omega]
  rw [ite_eq_right this]

theorem InkRules.extend (v : InkRules L D u) : Compatible L D (postInk L D u) := by
  constructor
  · intro p q _ _ e
    rcases e with ⟨rfl,rfl⟩|⟨i,b,rfl,rfl,m⟩
    · exact joint_zero.symm
    simp only [postInk,seam_index m]
  intro b valid pass
  cases b with
  | wire j g => exact v.wire j g valid pass
  | lane i l =>
    have eq := joint_same (u:=u) (L:=L) (D:=D) (i:=i) ⟨l,valid.2,pass⟩
    simp only [bridgeLeft,bridgeRight,postInk,jointIndex]
    split <;> split <;> grind
  | bottom =>
    have := f.pairs
    have := f.even
    have k : jointIndex (f.m-1) false = f.m := by
      unfold jointIndex
      rw [ite_eq_left (by simp [show (f.m-1)%2 ≠ 0 by omega])]
      omega
    simp only [bridgeLeft,bridgeRight,postInk,k,joint_last v]
  | top => rfl

/-- Any post relation closed under actual seams and intact links has the
matrix passage if all clauses can be crossed. Instantiated below with walks. -/
structure PostPaths (L : Layout f) (D : Stops) (R : Post → Post → Prop) : Prop where
  flip : ∀ {a b}, R a b → R b a
  trans : ∀ {a b c}, R a b → R b c → R a c
  joins : ∀ p q, ValidPost f p → ValidPost f q → Joins f p q → R p q
  links : ∀ b, ValidBridge f b → Through L D b → R (bridgeLeft f b) (bridgeRight b)

theorem matrix_chain {R : Post → Post → Prop} (h : PostPaths L D R)
    (start : Through L D .bottom) (finish : Through L D .top) (cross : AllCross L D) :
    R (.station 0 .low) (.station 0 .high) := by
  have pairs := f.pairs
  have access (c : Nat) (hc : c < f.m) : ∀ b, R (.station 0 .low) (.clause c b) := by
    induction c with
    | zero =>
      have feed := h.joins (.station 0 .low) (.clause 0 false)
        (by simp [ValidPost]) hc (.inl ⟨rfl,rfl⟩)
      obtain ⟨j,hj,ok⟩ := cross 0 hc
      have pass := h.links (.lane 0 j) ⟨hc,hj⟩ ok
      intro b
      cases b
      · exact feed
      exact h.trans feed (h.flip pass)
    | succ c ih =>
      let b := decide (c%2 = 0)
      have seamOk : seam f c b = true := by simp [seam,b,hc]
      have prev := h.trans (ih (by omega) b)
        (h.joins _ (.clause (c+1) b) (by show c < f.m; omega) hc
          (.inr ⟨c,b,rfl,rfl,seamOk⟩))
      obtain ⟨j,hj,ok⟩ := cross (c+1) hc
      have pass := h.links (.lane (c+1) j) ⟨hc,hj⟩ ok
      intro d
      cases e : b <;> rw [e] at prev <;> cases d
      · exact prev
      · exact h.trans prev (h.flip pass)
      · exact h.trans prev pass
      exact prev
  have out := h.trans (access (f.m-1) (by omega) false) (h.links .bottom trivial start)
  exact h.trans out (h.flip (h.links .top trivial finish))

end Wiring
