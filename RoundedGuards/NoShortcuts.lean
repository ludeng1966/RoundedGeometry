import ColumnPaths

namespace Wiring
open Pillar
variable {f : Formula} {j i : Nat} {a b k l z w r s : Int}
variable {G : Geometry f} {p q : Site} {u v : Port} {E : Site → Site → Prop}

def site (k x r : Int) : Site := ⟨k,x,r-phase k⟩

theorem at_row (p : Site) : site p.k p.x (p.z+phase p.k) = p := by
  simp [site]

theorem slice_occ {x : Int} (ak : Anchor f k) (lk : Live k)
    (c : Slice (G.lay k) (G.holes k) x r) : Occupied G (site k x r) :=
  .inr ⟨ak,lk,by simpa only [site,Int.sub_add_cancel] using c⟩

theorem live_step {x y : Int} (ak : Anchor f k) (lk : Live k)
    (a : Slice (G.lay k) (G.holes k) x r) (b : Slice (G.lay k) (G.holes k) y s)
    (h : Side x r y s) : Walk Facet (Occupied G) (site k x r) (site k y s) := by
  apply Walk.step (slice_occ ak lk a) (slice_occ ak lk b)
  simp only [Facet,Touch,site,Next]
  unfold Side Planar Next at h
  grind

theorem in_slice_path (a : Floor G p) (b : Floor G q) (h : Touch p q) :
    Walk Facet (Occupied G) p q := by
  have eq := a.2.1.next b.2.1 h.1
  have m : Slice (G.lay p.k) (G.holes p.k) q.x (q.z+phase p.k) := by rw [eq]; exact b.2.2
  have step : Planar p.x (p.z+phase p.k) q.x (q.z+phase p.k) :=
    ⟨h.2.1,by have t := h.2.2; unfold Next at *; omega⟩
  have finish : site p.k q.x (q.z+phase p.k) = q := by rw [eq,at_row]
  have e : Walk Facet (Occupied G)
      (site p.k p.x (p.z+phase p.k)) (site p.k q.x (q.z+phase p.k)) := by
    rcases slice_corner a.2.2 m step with u|u
    · exact (live_step a.1 a.2.1 a.2.2 u
        ⟨⟨step.1,by unfold Next; grind⟩,.inr rfl⟩).join
        (live_step a.1 a.2.1 u m ⟨⟨by unfold Next; grind,step.2⟩,.inl rfl⟩)
    exact (live_step a.1 a.2.1 a.2.2 u
      ⟨⟨by unfold Next; grind,step.2⟩,.inl rfl⟩).join
      (live_step a.1 a.2.1 u m ⟨⟨step.1,by unfold Next; grind⟩,.inr rfl⟩)
  rwa [at_row,finish] at e

theorem mixed_path (a : Floor G p) (b : Station G j v q) (h : Touch p q) :
    Walk Facet (Occupied G) p q := by
  obtain ⟨up,_⟩ := b.lift h.1 a.1 a.2.1
  have w := in_slice_path a (up.inSet.floor a.2.1)
    ⟨by unfold Next; grind,h.2⟩
  exact w.join (.step up.inSet b.inSet ⟨⟨h.1,by unfold Next; grind,by unfold Next; grind⟩,
    .inr (.inr ⟨rfl,rfl⟩)⟩)

/-- Contact theorem for the whole three-dimensional array, before
imposing any choice of literal values or deletion masks. -/
theorem no_shortcuts (a : Occupied G p) (b : Occupied G q) (h : Touch p q) :
    Walk Facet (Occupied G) p q := by
  rcases a with ⟨i,u,a⟩|a <;> rcases b with ⟨j,v,b⟩|b
  · obtain ⟨rfl,rfl,same⟩ := station_contact a b h
    exact station_path a b same
  · exact (mixed_path b a h.flip).rev
  · exact mixed_path a b h
  exact in_slice_path a b h

theorem on_either_track (track : Track E) :
    Walk E (Occupied G) p q ↔ Walk Facet (Occupied G) p q :=
  ⟨fun h => h.refine (fun _ _ a b e => no_shortcuts a b (track.upper _ _ e)),
   fun h => h.mono (fun _ h => h) track.lower⟩

abbrev Ink := Int → StationInk

structure Legal (G : Geometry f) (u : Ink) : Prop where
  fixed : ∀ {k l j}, j ≤ f.n → Anchor f k → Anchor f l → idx j k = idx j l → u k j = u l j
  live : ∀ k, Anchor f k → Live k → InkRules (G.lay k) (G.holes k) (u k)

def Colour (G : Geometry f) (I : Ink) (p : Site) (b : Bool) :=
  (∃ j v, Station G j v p ∧ I p.k j v = b) ∨
  Anchor f p.k ∧ Live p.k ∧
    Paint (G.lay p.k) (G.holes p.k) (postInk (G.lay p.k) (G.holes p.k) (I p.k))
      p.x (p.z+phase p.k) b

variable {I : Ink} {c d : Bool}

theorem Occupied.colour (a : Occupied G p) (I : Ink) : ∃ c, Colour G I p c := by
  rcases a with ⟨j,v,h⟩|⟨ak,lk,b⟩
  · exact ⟨_,.inl ⟨j,v,h,rfl⟩⟩
  obtain ⟨c,m⟩ := b.paint (postInk (G.lay p.k) (G.holes p.k) (I p.k))
  exact ⟨c,.inr ⟨ak,lk,m⟩⟩

theorem Legal.lift (valid : Legal G I) (a : Colour G I p c)
    (ak : Anchor f k) (lk : Live k) (near : Next k p.k) :
    Paint (G.lay k) (G.holes k) (postInk (G.lay k) (G.holes k) (I k)) p.x (p.z+phase k) c := by
  rcases a with ⟨j,v,h,rfl⟩|⟨_,l,m⟩
  · obtain ⟨up,e⟩ := h.lift near ak lk
    exact .inl ⟨.station j v,up.inPost lk,congrFun (valid.fixed h.2.1.1 h.1 ak e).symm v⟩
  rw [lk.next l near]; exact m

theorem Legal.contact (valid : Legal G I) (a : Colour G I p c) (b : Colour G I q d)
    (h : Touch p q) : c = d := by
  have liftBoth (k) (ak : Anchor f k) (lk : Live k)
      (np : Next k p.k) (nq : Next k q.k) : c = d :=
    (valid.live k ak lk).extend.equal (valid.lift a ak lk np) (valid.lift b ak lk nq)
      ⟨h.2.1,by have w := h.2.2; unfold Next at *; omega⟩
  rcases a with ⟨i,u,m,rfl⟩|⟨ak,lk,_⟩
  · rcases b with ⟨j,v,n,rfl⟩|⟨ak,lk,_⟩
    · obtain ⟨rfl,rfl,e⟩ := station_contact m n h
      exact congrFun (valid.fixed m.2.1.1 m.1 n.1 e) _
    exact liftBoth q.k ak lk h.1.flip (by unfold Next; grind)
  exact liftBoth p.k ak lk (by unfold Next; grind) h.1

theorem Legal.invariant (valid : Legal G I) (track : Track E) (h : Walk E (Occupied G) p q)
    (a : Colour G I p c) (b : Colour G I q d) : c = d :=
  h.paint (Colour G I) (fun _ u => u.colour I)
    (fun _ _ => track.lower _ _ ⟨Touch.self _,.inl ⟨rfl,rfl⟩⟩)
    (fun _ _ _ _ e _ _ u v => valid.contact u v (track.upper _ _ e)) c d a b

end Wiring
