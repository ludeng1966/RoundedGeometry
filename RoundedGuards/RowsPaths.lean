import RowsSegments
namespace Wiring.Rows
open Pillar
variable {f : Spec} {i j e : Nat} {a b k x y z m n : Int}
variable {c v w l : Nat} {s t : Bool} {r : Int} {p q : Site}

abbrev Path (f : Spec) := Walk Facet (On f)
def dot (f : Spec) (j v : Nat) : Site :=
  ⟨liveK j,core f (side v),startRow f v-j⟩
def probe (f : Spec) (t : Bool) : Site := ⟨liveK 0,core f (endSide f t),pin f t⟩

theorem across (p q : Site) (hk : p.k=q.k) (hz : p.z=q.z)
    (oc : ∀ x, min p.x q.x ≤ x → x ≤ max p.x q.x → On f ⟨p.k,x,p.z⟩) :
    Path f p q := by
  have w := Walk.chain (S:=On f) (E:=Facet) (fun x => Site.mk p.k x p.z)
    (l:=min p.x q.x) (u:=max p.x q.x) (a:=p.x) (b:=q.x)
    (by omega) (by omega) (by omega) (by omega) oc
    (by intro x _ _; simp [Facet,Touch,Next]; omega)
  rw [show Site.mk p.k q.x p.z = q by rw [hk,hz]] at w; exact w

theorem segment_path (u : Line f j c i p) (v : Line f j c i q)
    (e : before (holes f j c i) p.x = before (holes f j c i) q.x) : Path f p q := by
  obtain ⟨a,b,d,k,z,⟨l,h⟩,g⟩ := u
  obtain ⟨_,_,_,k',z',⟨l',h'⟩,g'⟩ := v
  apply across p q (by omega) (by omega)
  intro x y w
  refine .inl ⟨j,c,i,a,b,d,k,z,⟨by simp; omega,by simp; omega⟩,?_⟩
  change x ∉ holes f j c i
  intro r
  have m : x ≠ p.x := by rintro rfl; contradiction
  have n : x ≠ q.x := by rintro rfl; contradiction
  by_cases t : p.x ≤ q.x
  · have := (before_mono (holes f j c i) t).2 e x r (by omega); omega
  have := (before_mono (holes f j c i) (show q.x ≤ p.x by omega)).2 e.symm x r (by omega)
  omega

theorem cap_path (a : Anch f k) (h : Cap f k s x)
    (g : ∀ u, Cap f k s u → On f ⟨k,u,z⟩) :
    Path f ⟨k,x,z⟩ ⟨k,core f s,z⟩ := by
  have w := core_cap a s
  refine across _ _ rfl rfl ?_
  intro u l r
  change min x (core f s) ≤ u at l
  change u ≤ max x (core f s) at r
  apply g
  obtain ⟨⟨lo,hi⟩,t⟩ := h
  obtain ⟨⟨ll,hh⟩,m⟩ := w
  refine ⟨⟨by omega,by omega⟩,?_⟩
  split at t <;> rename_i e <;> simp only [e,↓reduceIte] at m l r ⊢
  · by_cases h : x ≤ u
    · exact lower_mono t h
    exact lower_mono m (by omega)
  by_cases h : u ≤ x
  · exact upper_mono t h
  exact upper_mono m (by omega)

theorem rail_path (h : Rail f j v p) (g : Rail f j v q) : Path f p q := by
  obtain ⟨a,k,⟨b,l,r⟩,t⟩ := h
  obtain ⟨_,k',⟨_,l',r'⟩,t'⟩ := g
  have ak := anch a
  rw [k] at t; rw [k'] at t'
  have m (z : Int) (lo : startRow f v ≤ z+j) (hi : z+j ≤ stopRow f v)
      (x : Int) (cap : Cap f (liveK j) (side v) x) : On f ⟨liveK j,x,z⟩ :=
    .inr (.inl ⟨_,_,a,rfl,⟨b,lo,hi⟩,cap⟩)
  have mid := Walk.chain (S:=On f) (E:=Facet)
    (fun z => Site.mk (liveK j) (core f (side v)) z)
    (l:=startRow f v-j) (u:=stopRow f v-j) (a:=p.z) (b:=q.z)
    (by omega) (by omega) (by omega) (by omega)
    (fun z l h => m z (by omega) (by omega) _ (core_cap ak _))
    (by intro z _ _; simp [Facet,Touch,Next]; omega)
  have w := ((cap_path ak t (m _ l r)).join mid).join (cap_path ak t' (m _ l' r')).rev
  rwa [show Site.mk (liveK j) p.x p.z = p by rw [← k],
    show Site.mk (liveK j) q.x q.z = q by rw [← k']] at w

theorem rod_nonempty (f : Spec) (b : v ≤ f.m) : startRow f v ≤ stopRow f v := by
  have := top_size f; have := stride_pos f
  have lo := base_mono f (Nat.zero_le v); rw [base_zero] at lo
  have hi := base_mono f b; rw [base_last] at hi
  unfold startRow stopRow; omega

theorem dot_rail (a : j < N f) (b : v ≤ f.m) : Rail f j v (dot f j v) := by
  refine ⟨a,rfl,?_,core_cap (anch a) _⟩
  simp only [dot,Int.sub_add_cancel,Rod]; exact ⟨b,Int.le_refl _,rod_nonempty f b⟩

theorem tower_core (e : enabled f t) (a : Anch f k) :
    Tower f t ⟨k,core f (endSide f t),pin f t⟩ := by
  have := pin_good a t
  exact ⟨e,a,core_cap a _,⟨Int.le_of_lt this.1,Int.le_of_lt this.2.1⟩,this.2.2⟩

theorem probe_on (e : enabled f t) : Tower f t (probe f t) :=
  tower_core e (anch (N_pos f))

theorem tower_path (h : Tower f t p) : Path f p (probe f t) := by
  obtain ⟨e,a,cap,⟨l,u⟩,d⟩ := h
  have w : Path f p ⟨p.k,core f (endSide f t),p.z⟩ :=
    cap_path a cap (fun _ hx => .inr (.inr ⟨_,e,a,hx,⟨l,u⟩,d⟩))
  apply w.join
  have r := pin_good a t
  apply Walk.join (y:=⟨p.k,core f (endSide f t),pin f t⟩)
  · refine Walk.chain (fun z => Site.mk p.k (core f (endSide f t)) z)
      (l:=min p.z (pin f t)) (u:=max p.z (pin f t)) (a:=p.z) (b:=pin f t)
      (by omega) (by omega) (by omega) (by omega) ?_ ?_
    · intro z lo hi
      refine .inr (.inr ⟨t,e,a,core_cap a _,⟨by simp; omega,by simp; omega⟩,?_⟩)
      change foot f t p.k z
      cases t <;> simp only [foot,↓reduceIte,Bool.false_eq_true] at d r ⊢ <;> omega
    intro z _ _; simp [Facet,Touch,Next]; omega
  have o := anch (N_pos f)
  unfold Anch at a o
  exact Walk.chain (fun k => Site.mk k (core f (endSide f t)) (pin f t))
    (l:=0) (u:=4*(N f:Int)-1) (a:=p.k) (b:=liveK 0)
    (by omega) (by omega) (by omega) (by omega)
    (fun _ l h => .inr (.inr ⟨_,tower_core e ⟨l,by omega⟩⟩))
    (by intro k _ _; simp [Facet,Touch,Next]; omega)

theorem end_path (a : j < N f) (e : enabled f t) :
    Path f (dot f j (endV f t)) (probe f t) := by
  let p := Site.mk (liveK j) (core f (endSide f t)) (endR f t-j)
  have r := rod_end f t
  have w : Rail f j (endV f t) p := by
    refine ⟨a,rfl,?_,core_cap (anch a) _⟩
    simp only [p,Int.sub_add_cancel,r]
  have b := rod_iff.mp r
  have g : Tower f t p := by
    refine ⟨e,anch a,core_cap (anch a) _,z_safe a b.2.1 b.2.2.1,?_⟩
    cases t <;> simp [p,foot,endR,liveK] <;> omega
  exact (rail_path (dot_rail a b.1) w).join (tower_path g)

def joint (f : Spec) (j c i v : Nat) : Site :=
  ⟨liveK j,core f (side v),lane f c i-j⟩

theorem joint_ok (a : j < N f) (b : c < f.m) (d : i < f.d) (h : v=c ∨ v=c+1) :
    Line f j c i (joint f j c i v) ∧ Rail f j v (joint f j c i v) := by
  have g := core_cap (anch a) (side v)
  exact ⟨⟨a,b,d,rfl,by simp [joint],g.1,cap_clear a b d (anch a) g⟩,
    ⟨a,rfl,by simp only [joint,Int.sub_add_cancel,lane_rod b d h],g⟩⟩

theorem bridge (a : j < N f) (b : c < f.m) (e : broken f j c = false) :
    Path f (dot f j c) (dot f j (c+1)) := by
  obtain ⟨i,d,g⟩ := no_break.mp e
  have u := joint_ok a b d (v:=c) (.inl rfl)
  have v := joint_ok a b d (v:=c+1) (.inr rfl)
  exact ((rail_path (dot_rail a (by omega)) u.2).join
    (segment_path u.1 v.1 (by simp [g,before]))).join (rail_path v.2 (dot_rail a b))

theorem transports (a : j < N f) (b : v ≤ f.m) (d : w ≤ f.m)
    (e : loss f j v = loss f j w) : Path f (dot f j v) (dot f j w) := by
  have up (v w : Nat) (l : v ≤ w) (h : w ≤ f.m) (r : loss f j v = loss f j w) :
      Path f (dot f j v) (dot f j w) := by
    induction w with
    | zero =>
      rw [show v=0 by omega]
      exact .point (.inr (.inl ⟨_,_,dot_rail a h⟩))
    | succ w ih =>
      by_cases z : v=w+1
      · rw [z]; exact .point (.inr (.inl ⟨_,_,dot_rail a h⟩))
      have y := loss_mono f j (show v ≤ w by omega)
      rw [loss] at r
      have t : broken f j w = false := by cases k : broken f j w <;> simp [k] at * <;> omega
      exact (ih (by omega) (by omega) (by omega)).join (bridge a h t)
  by_cases l : v ≤ w
  · exact up _ _ l d e
  exact (up _ _ (by omega) b e.symm).rev

end Wiring.Rows
