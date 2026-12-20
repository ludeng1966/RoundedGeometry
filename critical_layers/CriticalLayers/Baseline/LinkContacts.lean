import PostContacts
namespace Wiring
variable {f : Formula} {L : Layout f} {p q : Post} {b c : Bridge} {x y r s : Int} {j k a i : Nat}

theorem gate_height {g : Gate} (v : ValidBridge f (.wire j g)) :
    0 ≤ Gate.height f j g ∧ Gate.height f j g ≤ H f := by
  have a := v.1
  cases g <;> simp only [Gate.height,t,H] <;> omega

theorem gate_injective {a b : Gate} (h : j < f.n)
    (e : Gate.height f j a = Gate.height f j b) : a = b := by
  cases a <;> cases b <;> simp [Gate.height,t,H] at e ⊢ <;> omega

theorem height_even (f : Formula) (b : Bridge) : height f b % 2 = 0 := by
  cases b with
  | wire j g => cases g <;> simp only [height,Gate.height,t,H] <;> omega
  | lane | bottom | top => simp only [height,row,H,bottom] <;> omega

theorem post_outside (v : InPost L p y s) (u : ValidBridge f b)
    (n : Next (height f b) s) : y ≤ west L b ∨ east L b ≤ y := by
  have := L.space
  have := L.near
  have := L.bounds (j:=0) (by omega)
  have := f.pairs
  unfold Next at n
  cases b with
  | wire j g =>
    have a := L.bounds (j:=j+1) u.1
    have b := L.bounds (j:=j) (by have := u.1; omega)
    simp only [west,east,bridgeLeft,bridgeRight,left,right]
    cases p with
    | station k r =>
      by_cases hj : k ≤ j
      · have := L.mono hj (by have := u.1; omega)
        simp only [InPost,left,right] at v; omega
      have := L.mono (j:=j+1) (k:=k) (by omega) v.1.1
      simp only [InPost,left,right] at v; omega
    | clause i side => cases side <;> simp only [InPost,left,right] at v <;> omega
    | back => simp only [InPost,left,right] at v; omega
  | lane j i =>
    simp only [west,east,bridgeLeft,bridgeRight,left,right]
    cases p with
    | station k a =>
      have := station_size v.1
      have lo : Port.lo f k a ≤ s := v.2.2.2.1
      simp only [height,row] at n; omega
    | clause c side => cases side <;> simp only [InPost,left,right] at v <;> omega
    | back => simp only [InPost,left,right] at v; omega
  | top =>
    simp only [west,east,bridgeLeft,bridgeRight,left,right]
    cases p with
    | station k a =>
      have := L.bounds v.1.1
      simp only [InPost,left,right] at v; omega
    | clause c side =>
      have hi := v.2.2.2.2
      simp only [high,row] at hi
      simp only [height,H] at n
      split at hi <;> omega
    | back => simp only [InPost,left,right] at v; omega
  | bottom =>
    simp only [west,east,bridgeLeft,bridgeRight,left,right]
    cases p with
    | station k a =>
      have := L.bounds v.1.1
      simp only [InPost,left,right] at v; omega
    | clause i side => cases side <;> simp only [InPost,left,right] at v <;> omega
    | back => simp only [InPost,left,right] at v; omega

/-- The only contact between a post and the open interior of a link is
one horizontal rank from the corresponding, occupied endpoint. -/
theorem link_post (u : InLink L b x r) (v : InPost L p y s) (h : Planar x r y s) :
    (y = west L b ∧ x = y+1) ∨ (y = east L b ∧ x = y-1) := by
  obtain ⟨a,l,w,rfl⟩ := u
  have := post_outside v a h.2
  have z := h.1
  unfold Next at z
  omega

private theorem near_wire {g : Gate} (u : InLink L (.wire j g) x r)
    (v : InLink L c y s) (e : r = s) (h : Next x y) : c = .wire j g := by
  have uj := u.1.1
  have r0 := gate_height u.1
  have u0 := L.bounds (j:=j) (by omega)
  have := f.pairs
  simp only [InLink,west,east,bridgeLeft,bridgeRight,left,right,height] at u
  unfold Next at h
  cases c with
  | wire k a =>
    have vk := v.1.1
    simp only [InLink,west,east,bridgeLeft,bridgeRight,left,right,height] at v
    have eq : j = k := by
      rcases (show j < k ∨ j = k ∨ k < j by omega) with l|l|l
      · have := L.mono (j:=j+1) (k:=k) l (by omega); omega
      · exact l
      · have := L.mono (j:=k+1) (k:=j) l (by omega); omega
    subst k
    rw [gate_injective (a:=a) (b:=g) uj (by omega)]
  | lane | top | bottom =>
    simp only [InLink,west,east,bridgeLeft,bridgeRight,left,right,height,row,bottom] at v; omega

private theorem near_lane {l : Nat} (u : InLink L (.lane j l) x r)
    (v : InLink L c y s) (e : r = s) (h : Next x y) : c = .lane j l := by
  have n := L.near
  unfold Next at h
  have m := u.1.2
  simp only [InLink,west,east,bridgeLeft,bridgeRight,left,right,height,row] at u
  cases c with
  | wire k a =>
    have := gate_height v.1
    simp only [InLink,height] at v; omega
  | lane k b =>
    have := v.1.2
    simp only [InLink,height,row] at v
    rw [show j = k by omega,show l = b by omega]
  | top | bottom =>
    simp only [InLink,west,east,bridgeLeft,bridgeRight,left,right,height,H] at v; omega

theorem link_contact (u : InLink L b x r) (v : InLink L c y s) (h : Planar x r y s) :
    b = c ∧ r = s := by
  have e : r = s := by
    have := height_even f b
    have := height_even f c
    have := u.2.2.2
    have := v.2.2.2
    have h' := h.2
    unfold Next at h'
    omega
  refine ⟨?_,e⟩
  match b,c with
  | .wire .., _ => exact (near_wire u v e h.1).symm
  | _, .wire .. => exact near_wire v u e.symm h.1.flip
  | .lane .., _ => exact (near_lane u v e h.1).symm
  | _, .lane .. => exact near_lane v u e.symm h.1.flip
  | .top,.top | .bottom,.bottom => rfl
  | .top,.bottom | .bottom,.top =>
    simp only [InLink,height,H,bottom] at u v; omega

end Wiring
