import CriticalLayers.Network

/-! Necessity is proved for the erosion of the union. The two corner
tests below can use different words. Two distinct non-low coordinates
force the same unoriented edge and hence the same port. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
variable {V J : Type} {n m : Nat} [DecidableEq V] [DecidableEq J]
variable {L : Layout V J n m} {G : Net V J} {i j k : V} {e : J}
variable {x y z : VecD K (n+m+1)} {r t u : K}

omit [LE K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Lane.flip (h : Lane L G r x i j) : Lane L G r x j i := by
  obtain ⟨a,b,c⟩ := h
  rw [Lane,← Net.live_rev a,← G.symmetric i j a]
  exact ⟨G.reverse i j a,fun _ u v => b _ v u,c⟩

theorem Lane.edge (h : Lane L G r x i j) : active G r i j := ⟨h.1,window_bound h.2.2⟩

theorem forced_pair (body : Body L G r x) (ne : i ≠ j)
    (a : 6 ≤ x (L.X i)+r) (b : 6 ≤ x (L.X j)+r) : Lane L G r x i j := by
  obtain ⟨v,_,room|⟨w,lane⟩⟩ := body
  · have := room i
    have := room j
    grind
  have := lane.2.1 i
  have := lane.2.1 j
  have h : (i=v ∧ j=w) ∨ (i=w ∧ j=v) := by grind
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact lane
  exact lane.flip

theorem in_box_iff (r0 : 0 ≤ r) {b : Bool} :
    SafeMargin (InBox L b 0) r x ↔ InBox L b r x := by
  constructor
  · intro h
    obtain ⟨a,g,j⟩ := h (fun k => x k-r) (fun _ => by grind)
    obtain ⟨c,m,q⟩ := h (fun k => x k+r) (fun _ => by grind)
    exact ⟨by grind,fun i => by have := g i; have := m i; grind,
      fun e => by have := j e; have := q e; grind⟩
  rintro ⟨a,g,j⟩ y near
  exact ⟨by have := near 0; grind,fun i => by have := g i; have := near (L.X i); grind,
    fun e => by have := j e; have := near (L.Y e); grind⟩

theorem forced_high (r0 : 0 ≤ r) (safe : SafeMargin (Region L G) r x) :
    ∃ i, 10 < x (L.X i)-r := by
  obtain ⟨i,h,_⟩ := (safe (fun k => x k-r) (fun _ => by grind)).2
  exact ⟨i,by grind⟩

def corner (L : Layout V J n m) (x : VecD K (n+m+1)) (r t : K) :=
  L.pack (x 0) (fun k => x (L.X k)+r) (fun e => x (L.Y e)+t)

theorem corner_near (r0 : 0 ≤ r) (l : -r ≤ t) (h : t ≤ r) :
    ClosedBallD x r (corner L x r t) := by
  unfold ClosedBallD
  refine L.coords ?_ ?_ ?_
  · simp only [corner,Layout.at_anchor]; grind
  · intro i; simp only [corner,Layout.at_x]; grind
  intro j; simp only [corner,Layout.at_y]; grind

theorem forced_gate (r0 : 0 ≤ r) (safe : SafeMargin (Region L G) r x)
    (ne : i ≠ j) (a : 6 ≤ x (L.X i)+r) (b : 6 ≤ x (L.X j)+r) :
    Lane L G r x i j := by
  have corner_ok (t : K) (l : -r ≤ t) (h : t ≤ r) :
      Lane L G 0 (corner L x r t) i j := by
    have f := (safe _ (corner_near (L:=L) r0 l h)).2
    apply forced_pair f ne
    · simp only [corner,Layout.at_x]; grind
    simp only [corner,Layout.at_x]; grind
  obtain ⟨edge,other,_⟩ := corner_ok 0 (by grind) (by grind)
  refine ⟨edge,?_,(window_iff r0).mpr ?_⟩
  · intro k hk nk
    have z := other k hk nk
    simp only [corner,Layout.at_x] at z
    grind
  intro u l h
  have z := (corner_ok (u-x (L.Y (G.port i j))) (by grind) (by grind)).2.2
  simp only [corner,Layout.at_y] at z
  rwa [show x (L.Y (G.port i j)) + (u-x (L.Y (G.port i j))) = u by grind] at z

theorem at_most_one_other (r0 : 0 ≤ r) (safe : SafeMargin (Region L G) r x)
    (a : 10 < x (L.X i)-r) (b : j ≠ i) (c : 6 ≤ x (L.X j)+r) :
    ∀ k, k ≠ i → k ≠ j → x (L.X k)+r < 6 :=
  (forced_gate r0 safe (Ne.symm b) (by grind) c).2.1

theorem erosion_iff (r0 : 0 ≤ r) :
    SafeMargin (Region L G) r x ↔ InBox L G.inside r x ∧ Body L G r x := by
  constructor
  · intro safe
    obtain ⟨i,h⟩ := forced_high r0 safe
    refine ⟨(in_box_iff r0).mp (fun y k => (safe y k).1),i,h,?_⟩
    by_cases extra : ∃ j, j ≠ i ∧ 6 ≤ x (L.X j)+r
    · obtain ⟨j,m,a⟩ := extra
      exact .inr ⟨j,forced_gate r0 safe (Ne.symm m) (by grind) a⟩
    left
    intro k ne
    by_cases t : 6 ≤ x (L.X k)+r
    · exact False.elim (extra ⟨k,ne,t⟩)
    grind
  rintro ⟨box,i,h,p⟩ y near
  refine ⟨(in_box_iff r0).mpr box y near,i,by have := near (L.X i); grind,?_⟩
  rcases p with room|⟨j,a,no,gate⟩
  · exact .inl (fun k m => by have := near (L.X k); have := room k m; grind)
  have := near (L.Y (G.port i j))
  exact .inr ⟨j,a,fun k m b => by have := near (L.X k); have := no k m b; grind,
    window_point gate this.1 this.2⟩

theorem radius_cap (r0 : 0 ≤ r) (safe : SafeMargin (Region L G) r x) : r ≤ 3 := by
  have := ((erosion_iff r0).mp safe).1.1
  grind

end Station
end CriticalLayers
