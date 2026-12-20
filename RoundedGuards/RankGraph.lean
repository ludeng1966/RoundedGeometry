import BlockIndex
import RootCount
namespace Wiring
open Pillar
variable {f : Formula} {j i : Nat} {a b k l z w r s : Int}

/-- The three coordinates are *input* ranks. The vertical coordinate is
the unshifted z rank, not the output row number. -/
structure Site where
  k : Int
  x : Int
  z : Int
  deriving DecidableEq, Repr

def Touch (p q : Site) := Next p.k q.k ∧ Next p.x q.x ∧ Next p.z q.z
def Facet (p q : Site) := Touch p q ∧
  ((p.k = q.k ∧ p.x = q.x) ∨ (p.k = q.k ∧ p.z = q.z) ∨ (p.x = q.x ∧ p.z = q.z))

theorem Touch.self (p : Site) : Touch p p := by unfold Touch Next; omega
theorem Touch.flip {p q : Site} (h : Touch p q) : Touch q p := ⟨h.1.flip,h.2.1.flip,h.2.2.flip⟩
theorem Facet.flip {p q : Site} (h : Facet p q) : Facet q p := ⟨h.1.flip,by grind [Facet]⟩

/-- Every contact rule between face adjacency and unrestricted diagonal
contacts is covered, so no decision depends on corner tie flags. -/
structure Track (E : Site → Site → Prop) : Prop where
  lower : ∀ p q, Facet p q → E p q
  upper : ∀ p q, E p q → Touch p q

theorem facetTrack : Track Facet := ⟨fun _ _ h => h,fun _ _ h => h.1⟩
theorem touchTrack : Track Touch := ⟨fun _ _ h => h.1,fun _ _ h => h⟩

/-- Numeric data for the input-rank layout. The filter, logical tests and
quantifier wiring have not been imposed yet. -/
structure Geometry (f : Formula) where
  lay : Int → Layout f
  holes : Int → Stops
  fixed : ∀ {j k l}, j ≤ f.n → Anchor f k → Anchor f l → idx j k = idx j l →
    (lay k).col j = (lay l).col j
  apart : ∀ {i j k l}, i < j → j ≤ f.n → Anchor f k → Anchor f l →
    (lay l).col j + 2 ≤ (lay k).col i

variable {G : Geometry f} {p q : Site} {u v : Port} {E : Site → Site → Prop}

def Station (G : Geometry f) (j : Nat) (v : Port) (p : Site) :=
  Anchor f p.k ∧ ValidPost f (.station j v) ∧ Supported j p.k ∧
  p.x = (G.lay p.k).col j ∧ Band (Port.lo f j v) (Port.hi f j v) p.k p.z

def Floor (G : Geometry f) (p : Site) :=
  Anchor f p.k ∧ Live p.k ∧ Slice (G.lay p.k) (G.holes p.k) p.x (p.z+phase p.k)

def Occupied (G : Geometry f) (p : Site) := (∃ j v, Station G j v p) ∨ Floor G p

theorem Station.inSet (a : Station G j v p) : Occupied G p := .inl ⟨j,v,a⟩
theorem Floor.inSet (a : Floor G p) : Occupied G p := .inr a
theorem Occupied.anchor (a : Occupied G p) : Anchor f p.k := by
  rcases a with ⟨_,_,w⟩|w <;> exact w.1

theorem Station.inPost (a : Station G j v p) (l : Live p.k) :
    InPost (G.lay p.k) (.station j v) p.x (p.z+phase p.k) :=
  ⟨a.2.1,by rw [a.2.2.2.1]; exact Int.le_refl _,by rw [a.2.2.2.1]; exact Int.le_refl _,
    (live_band l).mp a.2.2.2.2⟩

theorem Occupied.floor (a : Occupied G p) (l : Live p.k) : Floor G p := by
  rcases a with ⟨j,v,h⟩|h
  · exact ⟨h.1,l,.inl ⟨_,h.inPost l⟩⟩
  exact h

theorem live_station (a : Anchor f p.k) (l : Live p.k)
    (h : InPost (G.lay p.k) (.station j v) p.x (p.z+phase p.k)) :
    Station G j v p :=
  ⟨a,h.1,l.support j,Int.le_antisymm h.2.2.1 h.2.1,(live_band l).mpr h.2.2.2⟩

theorem Station.lift (a : Station G j v p) (h : Next k p.k)
    (ak : Anchor f k) (live : Live k) :
    Station G j v ⟨k,p.x,p.z⟩ ∧ idx j p.k = idx j k := by
  have same := in_next_blocks a.2.2.1 (live.support j) h.flip
  exact ⟨⟨ak,a.2.1,live.support j,a.2.2.2.1.trans (G.fixed a.2.1.1 a.1 ak same),
    lift_band h live a.2.2.2.2⟩,same⟩

theorem station_contact (a : Station G i u p) (b : Station G j v q) (h : Touch p q) :
    i = j ∧ u = v ∧ idx i p.k = idx j q.k := by
  have ne := h.2.1
  rw [a.2.2.2.1,b.2.2.2.1] at ne
  unfold Next at ne
  have eq : i = j := by
    rcases (show i < j ∨ i = j ∨ j < i by omega) with m|m|m
    · have := G.apart m b.2.1.1 a.1 b.1; omega
    · exact m
    have := G.apart m a.2.1.1 b.1 a.1; omega
  subst j
  have same := in_next_blocks a.2.2.1 b.2.2.1 h.1
  have z := band_meeting a.2.2.2.2 b.2.2.2.2 h.1 h.2.2
  have ends : u = v := by
    have va := a.2.1
    have vb := b.2.1
    cases u <;> cases v <;> simp [ValidPost,Port.lo,Port.hi,t,H] at va vb z ⊢ <;> omega
  exact ⟨rfl,ends,same⟩

def intList (a b : Int) := (List.range (b-a+1).toNat).map fun j : Nat => a+(j:Int)
theorem int_mem {a b x : Int} : x ∈ intList a b ↔ a ≤ x ∧ x ≤ b := by
  simp only [intList,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,l,e⟩; omega
  intro h
  exact ⟨(x-a).toNat,by omega,by omega⟩

theorem Occupied.bounds (h : Occupied G p) :
    (G.lay p.k).farL ≤ p.x ∧ p.x ≤ (G.lay p.k).retR ∧
    4*bottom f-1 < 4*p.z+p.k-2 ∧ 4*p.z+p.k-2 < 4*H f+1 := by
  rcases h with ⟨j,v,a⟩|⟨_,l,m⟩
  · have x := a.2.1.width (G.lay p.k)
    have y := a.2.1.bounds
    have z := a.2.2.2.2
    simp only [left,right,low,high,Band] at x y z
    rw [a.2.2.2.1]; omega
  have := m.bounds
  have := l.form
  omega

theorem finite_occupied (G : Geometry f) : FiniteOn (Occupied G) := by
  let A := intList (scale f.n/2) (3*scale f.n/2-1)
  let X := fun k => intList (G.lay k).farL (G.lay k).retR
  let Z := fun k => intList (bottom f-k-1) (H f+1)
  refine ⟨A.flatMap (fun k => (X k).flatMap fun x => (Z k).map fun z => Site.mk k x z),?_⟩
  intro p hp
  have a := hp.anchor
  have b := hp.bounds
  have := scale_mod f.n
  unfold Anchor at a
  exact List.mem_flatMap.mpr ⟨p.k,int_mem.mpr (by omega),
    List.mem_flatMap.mpr ⟨p.x,int_mem.mpr ⟨b.1,b.2.1⟩,
      List.mem_map.mpr ⟨p.z,int_mem.mpr (by omega),rfl⟩⟩⟩

end Wiring
