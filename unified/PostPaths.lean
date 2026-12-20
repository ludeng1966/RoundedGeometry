import NoShortcuts

namespace Wiring
open Pillar
variable {f : Formula} {j i : Nat} {a b k l z w r s : Int}
variable {G : Geometry f} {p q : Site} {u v : Port} {E : Site → Site → Prop}
variable {x y : Int}

def postPoint (G : Geometry f) (k : Int) (p : Post) :=
  site k (left (G.lay k) p) (low f p)

def AtPost (G : Geometry f) (k : Int) (p q : Post) :=
  Walk Facet (Occupied G) (postPoint G k p) (postPoint G k q)

theorem row_path (ak : Anchor f k) (lk : Live k) (xy : x ≤ y)
    (all : ∀ i, x ≤ i → i ≤ y → Slice (G.lay k) (G.holes k) i r) :
    Walk Facet (Occupied G) (site k x r) (site k y r) := by
  apply Walk.chain (fun i => site k i r) (l:=x) (u:=y) (by omega) xy xy (by omega)
  · exact fun i a b => slice_occ ak lk (all i a b)
  intro i _ _
  exact ⟨by simp only [site,Touch,Next]; omega,.inr (.inl ⟨rfl,rfl⟩)⟩

theorem post_path (ak : Anchor f k) (lk : Live k) {p : Post} (a : InPost (G.lay k) p x r) :
    Walk Facet (Occupied G) (postPoint G k p) (site k x r) := by
  obtain ⟨v,l,w,lo,hi⟩ := a
  have h := row_path (G:=G) (r:=low f p) ak lk l (by
    intro i left right
    exact .inl ⟨p,v,left,by omega,by omega,by omega⟩)
  apply h.join
  apply Walk.chain (fun i => site k x i) (l:=low f p) (u:=r) (by omega) lo lo (by omega)
  · exact fun i a b => slice_occ ak lk (.inl ⟨p,v,l,w,a,by omega⟩)
  intro i _ _
  exact ⟨by simp only [site,Touch,Next]; omega,.inl ⟨rfl,rfl⟩⟩

theorem link_path (ak : Anchor f k) (lk : Live k) (b : Bridge) (v : ValidBridge f b)
    (pass : Through (G.lay k) (G.holes k) b) :
    AtPost G k (bridgeLeft f b) (bridgeRight b) := by
  obtain ⟨a,c⟩ := v.ends (G.lay k)
  have lt := v.span (G.lay k)
  apply (post_path ak lk a).join
  apply Walk.join _ (post_path ak lk c).rev
  apply row_path ak lk (by omega)
  intro x l u
  by_cases p : x = west (G.lay k) b
  · subst x; exact .inl ⟨_,a⟩
  by_cases q : x = east (G.lay k) b
  · subst x; exact .inl ⟨_,c⟩
  exact .inr ⟨b,⟨v,by omega,by omega,rfl⟩,pass x (by omega) (by omega)⟩

theorem join_path (G : Geometry f) (ak : Anchor f k) (lk : Live k)
    (p q : Post) (u : ValidPost f p) (v : ValidPost f q) (m : Joins f p q) :
    AtPost G k p q := by
  let L := G.lay k
  rcases m with ⟨rfl,rfl⟩|⟨c,b,rfl,rfl,link⟩
  · have x := (post_path (G:=G) ak lk (p:=.clause 0 false) (x:=L.col 0) (r:=0) (by
      have := L.near
      simp only [InPost,left,right,low,high,row,L]
      unfold L at this
      grind [ValidPost]))
    exact x.rev
  have lr := u.width L
  have lr' := v.width L
  have h1 := u.bounds
  have h2 := v.bounds
  have eq : left L (.clause c b) = left L (.clause (c+1) b) := by cases b <;> rfl
  have level : low f (.clause c b) = high f (.clause (c+1) b)+1 := by
    simp [low,high,row,link]; omega
  have a : InPost (G.lay k) (.clause c b) (left L (.clause c b)) (low f (.clause c b)) :=
    ⟨u,by exact Int.le_refl _,lr.2.1,by omega,h1.2.1⟩
  have d : InPost (G.lay k) (.clause (c+1) b) (left L (.clause c b)) (high f (.clause (c+1) b)) :=
    ⟨v,by rw [eq]; exact Int.le_refl _,by rw [eq]; exact lr'.2.1,h2.2.1,by omega⟩
  exact (live_step (G:=G) ak lk (.inl ⟨_,a⟩) (.inl ⟨_,d⟩)
    ⟨by unfold Planar Next; omega,.inl rfl⟩).join (post_path ak lk d).rev

theorem posts_in_slice (G : Geometry f) (ak : Anchor f k) (lk : Live k) :
    PostPaths (G.lay k) (G.holes k) (AtPost G k) :=
  ⟨fun h => Walk.rev h,fun h k => Walk.join h k,join_path G ak lk,
    fun b v pass => link_path ak lk b v pass⟩

def portPoint (G : Geometry f) (k : Int) (j : Nat) (v : Port) := postPoint G k (.station j v)

theorem port_station (G : Geometry f) (ak : Anchor f k) (lk : Live k)
    (h : ValidPost f (.station j v)) : Station G j v (portPoint G k j v) := by
  have := station_size h
  refine ⟨ak,h,lk.support j,rfl,?_⟩
  change Band _ _ k (Port.lo f j v - phase k)
  rw [live_band lk]; omega

theorem change_slice (G : Geometry f) (ak : Anchor f k) (lk : Live k)
    (al : Anchor f l) (ll : Live l) (h : ValidPost f (.station j v)) (same : idx j k = idx j l) :
    Walk Facet (Occupied G) (portPoint G k j v) (portPoint G l j v) :=
  station_path (port_station G ak lk h) (port_station G al ll h) same

end Wiring
