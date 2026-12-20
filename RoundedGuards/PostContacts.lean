import PostGeometry
namespace Wiring
variable {f : Formula} {L : Layout f} {p q : Post} {b c : Bridge} {x y r s : Int} {j k a i : Nat}

private theorem column_near {a b : Port}
    (u : InPost L (.station j a) x r) (v : InPost L (.station k b) y s)
    (h : Planar x r y s) : j = k ∧ a = b := by
  have eq : j = k := by
    have lo := L.order j k
    have hi := L.order k j
    simp only [InPost,ValidPost,Planar,Next,left,right] at u v h
    rcases (show j < k ∨ j = k ∨ k < j by omega) with e|e|e
    · have := lo e v.1.1; omega
    · exact e
    · have := hi e u.1.1; omega
  subst k
  exact ⟨rfl,station_sep u.1 v.1 u.2.2.2.1 u.2.2.2.2 v.2.2.2.1 v.2.2.2.2 h.2⟩

private theorem feed_near {a : Port} {b : Bool}
    (u : InPost L (.station j a) x r) (v : InPost L (.clause i b) y s)
    (h : Planar x r y s) : Joins f (.station j a) (.clause i b) := by
  have bounds := L.bounds u.1.1
  have col := station_size u.1
  have eq : i = 0 ∧ b = false := by
    have hi := v.2.2.2.2
    have lo : Port.lo f j a ≤ r := u.2.2.2.1
    simp only [high,row] at hi
    have step := h.2
    unfold Next at step
    split at hi <;> omega
  obtain ⟨rfl,rfl⟩ := eq
  have jj : j = 0 := by
    by_cases z : j = 0
    · exact z
    have := L.order 0 j (by omega) u.1.1
    simp only [InPost,left,right,Planar,Next] at u v h
    omega
  subst j
  have side : a = .low := by
    cases a <;> simp [InPost,low,high,Port.lo,t,H,Planar,Next] at u v h ⊢ <;> omega
  subst a
  exact .inl ⟨rfl,rfl⟩

private theorem seam_near {b : Bool} (u : InPost L (.clause i b) x r)
    (v : InPost L (.clause j b) y s) (h : Next r s) (lt : i < j) :
    Joins f (.clause i b) (.clause j b) := by
  have lo := u.2.2.2.1
  have hi := v.2.2.2.2
  simp only [low,high,row] at lo hi
  unfold Next at h
  have a : j = i+1 ∧ seam f i b = true := by
    split at lo <;> split at hi <;> grind
  exact .inr ⟨i,b,rfl,by rw [a.1],a.2⟩

private theorem clause_near {b d : Bool}
    (u : InPost L (.clause i b) x r) (v : InPost L (.clause j d) y s)
    (h : Planar x r y s) : Mates f (.clause i b) (.clause j d) := by
  have eq : b = d := by
    have := L.bounds (j:=0) (by omega)
    cases b <;> cases d <;> simp [InPost,left,right,Planar,Next] at u v h ⊢ <;> omega
  subst d
  rcases (show i = j ∨ i < j ∨ j < i by omega) with e|e|e
  · subst j; exact .inl rfl
  · exact .inr (.inl (seam_near u v h.2 e))
  exact .inr (.inr (seam_near v u h.2.flip e))

private theorem back_near (u : InPost L .back x r) (v : InPost L p y s)
    (h : Next x y) : p = .back := by
  have := L.space
  have := L.near
  have := L.bounds (j:=0) (by omega)
  cases p with
  | back => rfl
  | station k a =>
    have := L.bounds v.1.1
    simp only [InPost,Next,left,right] at u v h; omega
  | clause j b =>
    cases b <;> simp only [InPost,Next,left,right] at u v h <;> omega

theorem post_contact (u : InPost L p x r) (v : InPost L q y s)
    (h : Planar x r y s) : Mates f p q := by
  cases p with
  | back => exact .inl (back_near u v h.1).symm
  | station i a =>
    cases q with
    | back => exact .inl (back_near v u h.1.flip)
    | station j b =>
      obtain ⟨rfl,rfl⟩ := column_near u v h
      exact .inl rfl
    | clause => exact .inr (.inl (feed_near u v h))
  | clause i b =>
    cases q with
    | back => exact .inl (back_near v u h.1.flip)
    | station => exact .inr (.inr (feed_near v u h.flip))
    | clause => exact clause_near u v h

end Wiring
