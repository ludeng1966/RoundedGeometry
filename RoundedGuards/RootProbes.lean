import FalseCut

namespace Wiring
open Pillar
variable {f : Formula} {j i : Nat} {a b k l z w r s : Int}
variable {G : Geometry f} {p q : Site} {u v : Port} {E : Site → Site → Prop}

def probeK (f : Formula) := scale f.n/2+2
def probe (G : Geometry f) (r : Int) := site (probeK f) ((G.lay (probeK f)).col f.n) r
def entry (G : Geometry f) := probe G 3
def exit (G : Geometry f) := probe G (H f-3)

theorem first_anchor (f : Formula) :
    Live (probeK f) ∧ Anchor f (probeK f) ∧ inBlock f.n 1 (probeK f) := by
  rw [root_block]
  have := scale_mod f.n
  unfold Live Anchor probeK
  omega

theorem entry_ok (G : Geometry f) : Station G f.n .low (entry G) := by
  obtain ⟨l,a,h⟩ := first_anchor f
  refine ⟨a,by simp [ValidPost],block_supported h,rfl,?_⟩
  change Band _ _ (probeK f) (3-phase (probeK f))
  rw [live_band l]
  simp only [Port.lo,Port.hi,t]; omega

theorem exit_ok (G : Geometry f) : Station G f.n .high (exit G) := by
  obtain ⟨l,a,h⟩ := first_anchor f
  refine ⟨a,by simp [ValidPost],block_supported h,rfl,?_⟩
  change Band _ _ (probeK f) (H f-3-phase (probeK f))
  rw [live_band l]
  simp only [Port.lo,Port.hi,t]; omega

/-- Separation is global: inactive blocks and intact fragments are inside
the quantified path space on the left, not thrown away before induction. -/
theorem Decoder.root_iff (d : Decoder G) (track : Track E) :
    Walk E (Occupied G) (entry G) (exit G) ↔ Truth f := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have eq : false = true := (d.legal no).invariant track h
      (.inl ⟨_,_,entry_ok G,by
        simp only [cutInk,stationInk,root_index (entry_ok G).1,stateAt,Nat.sub_self,
          descend,ite_true,rootState]⟩)
      (.inl ⟨_,_,exit_ok G,by
        simp only [cutInk,stationInk,root_index (exit_ok G).1,stateAt,Nat.sub_self,
          descend,ite_true,rootState]⟩)
    contradiction
  intro truth
  obtain ⟨lk,ak,m⟩ := first_anchor f
  have t := d.true_walk (root_active f) truth lk m
  have lo := port_station G ak lk (v:=.low) (j:=f.n) (by simp [ValidPost])
  have hi := port_station G ak lk (v:=.high) (j:=f.n) (by simp [ValidPost])
  apply (on_either_track track).mpr
  exact ((station_path (entry_ok G) lo rfl).join t).join (station_path hi (exit_ok G) rfl)

/-- The full-height added band. It is absent at the missing left midpoint. -/
def Fill (G : Geometry f) := Column G f.n 1 0 (H f)
def Filled (G : Geometry f) := Unite (Occupied G) (Fill G)

theorem panel (G : Geometry f) : Fill G (entry G) ∧ Fill G (exit G) := by
  obtain ⟨l,a,h⟩ := first_anchor f
  constructor
  · refine ⟨a,h,rfl,?_⟩
    change Band _ _ (probeK f) (3-phase (probeK f))
    rw [live_band l]; unfold H; omega
  refine ⟨a,h,rfl,?_⟩
  change Band _ _ (probeK f) (H f-3-phase (probeK f))
  rw [live_band l]; unfold H; omega

theorem fill_path (x : Fill G p) (y : Fill G q) : Walk Facet (Fill G) p q :=
  column_path (by omega) (by unfold H; omega) x y

def RootTouch (G : Geometry f) (p : Site) :=
  Walk Facet (Occupied G) p (entry G) ∨ Walk Facet (Occupied G) p (exit G)

theorem at_root (u : Station G f.n v p) : RootTouch G p := by
  cases v with
  | low => exact .inl (station_path u (entry_ok G)
      ((root_index u.1).trans (root_index (entry_ok G).1).symm))
  | high => exact .inr (station_path u (exit_ok G)
      ((root_index u.1).trans (root_index (exit_ok G).1).symm))
  | mid =>
    have eq := (u.2.1.2 rfl).2
    rw [f.outer] at eq; contradiction

theorem RootTouch.before (p0 : Walk Facet (Occupied G) p q) (h : RootTouch G q) :
    RootTouch G p := h.imp p0.join p0.join

theorem station_fill (u : Station G j v p) (b : Fill G q) (h : Touch p q) : RootTouch G p := by
  by_cases eq : j = f.n
  · subst j; exact at_root u
  have vj := u.2.1.1
  have := G.apart (i:=j) (j:=f.n) (by omega) (by omega) u.1 b.1
  have ne := h.2.1
  rw [u.2.2.2.1,b.2.2.1] at ne
  unfold Next at ne; omega

end Wiring
