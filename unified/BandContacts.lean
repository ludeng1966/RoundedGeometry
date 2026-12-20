import RootProbes

namespace Wiring
open Pillar
variable {f : Formula} {j i : Nat} {a b k l z w r s : Int}
variable {G : Geometry f} {p q : Site} {u v : Port} {E : Site → Site → Prop}

private theorem edge_wire {L : Layout f} {b : Bridge} {x z : Int} (a : InLink L b x z)
    (xn : Next x (L.col f.n)) (lo : -1 ≤ z) :
    z = 0 ∨ z = H f := by
  have fn := L.order 0 f.n f.depth (by omega)
  have := L.near
  unfold Next at xn
  cases b with
  | wire j g =>
    have v := a.1
    have lt := v.1
    have eq : j+1 = f.n := by
      by_cases m : j+1 = f.n
      · exact m
      have := L.order (j+1) f.n (by omega) (by omega)
      simp only [InLink,west,bridgeLeft,right] at a
      omega
    have root : f.universal j = false := by
      rw [show j = f.n-1 by omega]; exact f.outer
    have gate := v.2
    cases g <;> simp [InLink,Gate.parent,height,Gate.height,root] at a gate <;> grind
  | lane | top | bottom => simp only [InLink,height,row,west,bridgeLeft,right] at a; omega

private theorem root_row (a : Floor G p) (xn : Next p.x ((G.lay p.k).col f.n))
    (v : Port) (lo : Port.lo f f.n v ≤ p.z+phase p.k) (hi : p.z+phase p.k ≤ Port.hi f f.n v)
    (ok : ValidPost f (.station f.n v)) : RootTouch G p := by
  let y := Site.mk p.k ((G.lay p.k).col f.n) p.z
  have sy : Station G f.n v y :=
    ⟨a.1,ok,a.2.1.support f.n,rfl,(live_band a.2.1).mpr ⟨lo,hi⟩⟩
  have edge : Facet p y :=
    ⟨⟨by unfold y Next; grind,xn,by unfold y Next; grind⟩,.inr (.inl ⟨rfl,rfl⟩)⟩
  exact (at_root sy).before (.step a.inSet sy.inSet edge)

theorem floor_fill (a : Floor G p) (b : Fill G q) (h : Touch p q) : RootTouch G p := by
  have near : Next p.x ((G.lay p.k).col f.n) := by
    rw [G.fixed (j:=f.n) (by omega) a.1 b.1 ((root_index a.1).trans (root_index b.1).symm),
      ← b.2.2.1]
    exact h.2.1
  have low : -1 ≤ p.z+phase p.k := by
    have := ((live_band a.2.1).mp (lift_band h.1 a.2.1 b.2.2.2)).1
    have n := h.2.2
    unfold Next at n
    omega
  rcases a.2.2 with ⟨post,p0⟩|⟨link,v,_⟩
  · cases post with
    | station => exact station_fill (live_station a.1 a.2.1 p0) b h
    | clause c side =>
      have := (G.lay p.k).order 0 f.n f.depth (by omega)
      have := (G.lay p.k).gap
      unfold Next at near
      cases side <;> simp only [InPost,left,right] at p0 <;> omega
    | back =>
      have := (G.lay p.k).bounds (j:=f.n) (by omega)
      unfold Next at near
      simp only [InPost,left,right] at p0; omega
  rcases edge_wire v near low with e|e
  · exact root_row a near .low (by simp [Port.lo,e])
      (by simp only [Port.hi,t]; omega) (by simp [ValidPost])
  exact root_row a near .high (by simp only [Port.lo,t]; omega)
    (by simp [Port.hi,e]) (by simp [ValidPost])

theorem contact_fill (a : Occupied G p) (b : Fill G q) (h : Touch p q) : RootTouch G p := by
  rcases a with ⟨_,_,u⟩|u
  · exact station_fill u b h
  exact floor_fill u b h

theorem fill_transition (a : Occupied G p) (b : Fill G q) (h : Touch p q) :
    Walk Facet (Filled G) p q := by
  rcases contact_fill a b h with m|m
  · exact (m.include (fun _ n => Or.inl n)).join
      ((fill_path (panel G).1 b).include (fun _ n => Or.inr n))
  exact (m.include (fun _ n => Or.inl n)).join
    ((fill_path (panel G).2 b).include (fun _ n => Or.inr n))

theorem filled_no_shortcuts (a : Filled G p) (b : Filled G q) (h : Touch p q) :
    Walk Facet (Filled G) p q := by
  rcases a with u|u <;> rcases b with v|v
  · exact (no_shortcuts u v h).include (fun _ a => .inl a)
  · exact fill_transition u v h
  · exact (fill_transition v u h.flip).rev
  exact (fill_path u v).include (fun _ a => .inr a)

theorem filled_either (track : Track E) :
    Walk E (Filled G) p q ↔ Walk Facet (Filled G) p q :=
  ⟨fun h => h.refine (fun _ _ a b e => filled_no_shortcuts a b (track.upper _ _ e)),
   fun h => h.mono (fun _ h => h) track.lower⟩

theorem root_surgery (G : Geometry f) (track : Track E) :
    ∃ k, Count (Filled G) (Walk E (Filled G)) (k+1) ∧
      (Walk E (Occupied G) (entry G) (exit G) →
        Count (Occupied G) (Walk E (Occupied G)) (k+1)) ∧
      (¬ Walk E (Occupied G) (entry G) (exit G) →
        Count (Occupied G) (Walk E (Occupied G)) (k+2)) := by
  apply add_band (finite_occupied G) (entry_ok G).inSet (exit_ok G).inSet (panel G).1 (panel G).2
  · exact fun _ h => (fill_path h (panel G).1).mono (fun _ h => h) track.lower
  intro x y sx by' ne
  have h : Touch x y := by
    rcases ne with rfl|e|e
    · exact Touch.self _
    · exact track.upper _ _ e
    exact (track.upper _ _ e).flip
  exact (contact_fill sx by' h).imp (on_either_track track).mpr (on_either_track track).mpr

end Wiring
