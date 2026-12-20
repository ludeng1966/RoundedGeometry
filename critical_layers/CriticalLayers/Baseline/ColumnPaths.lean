import RankGraph
namespace Wiring
open Pillar
variable {f : Formula} {j i : Nat} {a b k l z w r s : Int}
variable {G : Geometry f} {p q : Site} {u v : Port} {E : Site → Site → Prop}

/-- A station or the added full-height band, in one connected block. -/
def Column (G : Geometry f) (j : Nat) (a r s : Int) (p : Site) :=
  Anchor f p.k ∧ inBlock j a p.k ∧ p.x = (G.lay p.k).col j ∧ Band r s p.k p.z

theorem vertical_path {x : Int} (h : Anchor f k) (m : inBlock j a k)
    (b : x = (G.lay k).col j) (lo : Band r s k z) (hi : Band r s k w) :
    Walk Facet (Column G j a r s) ⟨k,x,z⟩ ⟨k,x,w⟩ := by
  apply Walk.chain (fun u => Site.mk k x u) (l:=min z w) (u:=max z w) (a:=z) (b:=w)
    (by omega) (by omega) (by omega) (by omega)
  · intro u ul uh
    exact ⟨h,m,b,by change Band r s k u; unfold Band at *; omega⟩
  intro u _ _
  exact ⟨by simp only [Touch,Next]; omega,.inl ⟨rfl,rfl⟩⟩

theorem column_path (upper : j ≤ f.n) (thick : r+8 ≤ s)
    (left : Column G j a r s p) (right : Column G j a r s q) :
    Walk Facet (Column G j a r s) p q := by
  let U := Column G j a r s
  let x := (G.lay p.k).col j
  let atK := fun k => Site.mk k x (r+2-phase k)
  have useK (k) (kl : min p.k q.k ≤ k) (ku : k ≤ max p.k q.k) :
      Anchor f k ∧ inBlock j a k ∧ x = (G.lay k).col j := by
    have all : Anchor f k ∧ inBlock j a k := by
      by_cases h : p.k ≤ q.k
      · exact ⟨anchor_between left.1 right.1 (by omega) (by omega),
          block_between left.2.1 right.2.1 (by omega) (by omega)⟩
      exact ⟨anchor_between right.1 left.1 (by omega) (by omega),
        block_between right.2.1 left.2.1 (by omega) (by omega)⟩
    exact ⟨all.1,all.2,G.fixed upper left.1 all.1 ((idx_unique left.2.1).trans
      (idx_unique all.2).symm)⟩
  have pass : Walk Facet U (atK p.k) (atK q.k) := by
    apply intChain (R:=Walk Facet U) (fun h => h.rev) (fun h k => h.join k)
      atK (l:=min p.k q.k) (u:=max p.k q.k) (by omega) (by omega) (by omega) (by omega)
    · intro k l u
      obtain ⟨a1,a2,a3⟩ := useK k l u
      exact .point ⟨a1,a2,a3,(band_bridge k k (by unfold Next; omega) thick).1⟩
    intro k l u
    obtain ⟨a1,a2,a3⟩ := useK k l (by omega)
    obtain ⟨b1,b2,b3⟩ := useK (k+1) (by omega) (by omega)
    obtain ⟨z0,z1⟩ := band_bridge k (k+1) (by unfold Next; omega) thick
    have next := (band_bridge (k+1) (k+1) (by unfold Next; omega) thick).1
    have e : Facet (atK k) ⟨k+1,x,r+2-phase k⟩ :=
      ⟨by simp only [atK,Touch,Next]; omega,.inr (.inr ⟨rfl,rfl⟩)⟩
    exact (Walk.step (S:=U) ⟨a1,a2,a3,z0⟩ ⟨b1,b2,b3,z1⟩ e).join (vertical_path b1 b2 b3 z1 next)
  have base {v : Site} (h : U v) (xv : x = (G.lay v.k).col j) : Walk Facet U v (atK v.k) := by
    have e : v = Site.mk v.k x v.z := by
      have := h.2.2.1.trans xv.symm
      rw [← this]
    exact (show Walk Facet U (Site.mk v.k x v.z) (atK v.k) from
      vertical_path h.1 h.2.1 xv h.2.2.2 (band_bridge v.k v.k (by unfold Next; omega) thick).1)
      |> fun w => by simpa only [← e] using w
  exact ((base left rfl).join pass).join (base right (useK q.k (by omega) (by omega)).2.2).rev

theorem Station.column (h : Station G j v p) :
    Column G j (idx j p.k) (Port.lo f j v) (Port.hi f j v) p :=
  ⟨h.1,h.2.2.1,h.2.2.2⟩

theorem column_station (valid : ValidPost f (.station j v))
    (h : Column G j a (Port.lo f j v) (Port.hi f j v) p) : Station G j v p :=
  ⟨h.1,valid,block_supported h.2.1,h.2.2⟩

theorem station_path (u : Station G j v p) (w : Station G j v q)
    (same : idx j p.k = idx j q.k) : Walk Facet (Occupied G) p q := by
  have m := w.column
  rw [← same] at m
  exact (column_path u.2.1.1 (station_size u.2.1).2.1 u.column m).include
    (fun _ h => (column_station u.2.1 h).inSet)

end Wiring
