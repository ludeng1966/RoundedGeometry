import SpanLeaf
open Lean.Grind Std RN Margin
namespace Wiring.Rows.Template
open Pillar
open Frame (triple each Rounds)
variable {f : Spec} {i j : Nat} {M : Int → Prop} {p q : Site}
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : K}

/-- Horizontal ranks use the signed shift of the reader. Positive
vertical ranks are stored directly. -/
def guards (f : Spec) : List Word :=
  (List.range f.r).flatMap fun i => (pairX f i).map fun I =>
    ⟨I,⟨Z f (10*i+2),Z f (10*i+6)⟩⟩
theorem guards_count (f : Spec) : (guards f).length = 2*f.r := by
  rw [guards,List.length_flatMap,Nat.mul_comm,← total_const]
  apply total_ext
  intro i a; rw [List.length_map,pairs_size f a]
theorem guards_mem {w : Word} :
    w ∈ guards f ↔ ∃ i, i < f.r ∧ w.horiz ∈ pairX f i ∧
      w.vert = ⟨Z f (10*i+2),Z f (10*i+6)⟩ := by
  cases w
  simp [guards]; grind

theorem good_x {I : Interval} (a : I ∈ pairX f i) : I.Good f := by
  apply split_good _ a
  have := tick_size f; have := peak_ok f
  have := block_mono f (i:=2) (j:=peak f) (by omega)
  have far := rank_bounds f (e:=peak f) (m:=2*ticks f) (by omega) (by omega) (by omega)
  have right := rank_bounds f (e:=2) (m:=ticks f) (by omega) (by omega) (by omega)
  unfold rank at far right
  simp only [wide,Interval.Good,rank,farL,xmax]; omega

theorem good_z (a : i < f.r) :
    0 < Z f (10*i+2) ∧ Z f (10*i+2) < Z f (10*i+6) ∧
    Z f (10*i+6) < (Rank.K (format f):Int) := by
  have l := z_codes (f:=f) (n:=10*i+2) (by omega) (by unfold top; omega)
  have r := z_codes (f:=f) (n:=10*i+6) (by omega) (by unfold top; omega)
  have t : 0 < V f := Int.mul_pos (ticks_pos f) (unit_pos f)
  have lt := Int.mul_lt_mul_of_pos_right (show ((10*i+2:Nat):Int) < ((10*i+6:Nat):Int) by omega) t
  by_cases k : Z f (10*i+6) < Z f (10*i+2)
  · have := up f k; omega
  by_cases g : Z f (10*i+2) = Z f (10*i+6)
  · rw [g] at l; omega
  omega

def idx (f : Spec) (p : Site) : VecD Int 3 := triple (anchorRank f p.k) (rank f p.x) p.z
def low (f : Spec) := idx f ⟨0,farL f,0⟩
def high (f : Spec) := idx f ⟨8*(N f:Int)-1,xHi f,Z f (top f)⟩
def bounded (f : Spec) (p : Site) := ∀ i, low f i ≤ idx f p i ∧ idx f p i ≤ high f i
theorem model_size (f : Spec) :
    high f 0 - low f 0 + 1 = 8*(2:Int)^f.r ∧
    valZ f (high f 0) = (ticks f + (8*(N f:Int)-1))*unit f := by
  have a := tick_size f; have n := N_pos f
  constructor
  · simp [high,low,idx,triple,anchorRank,N_eq,Frame.pow2]; omega
  change Rank.val _ (anchorRank f (8*(N f:Int)-1)) = _
  rw [anchorRank,Int.add_assoc,raw_bin f _ (by omega) (by omega)]
  rfl

theorem range (a : Anch f p.k) :
    bounded f p ↔ Full f p.x ∧ 0 ≤ p.z ∧ p.z ≤ Z f (top f) := by
  constructor
  · intro u
    have := u 1; have := u 2
    simp [low,high,idx,triple,rank,Full] at *; omega
  intro h
  unfold Full at h; unfold Anch at a
  apply each <;> simp [low,high,idx,triple,rank,anchorRank] <;> omega

theorem nontrivial (f : Spec) : ∀ i, low f i < high f i := by
  have := N_pos f; have := core_bounds f
  have := z_codes (f:=f) (n:=top f) (by unfold top; omega) (by omega)
  apply each <;> simp [low,high,idx,triple,anchorRank,rank] <;> omega

theorem finite (f : Spec) (M : Int → Prop) (a : ∀ k, M k → Anch f k) :
    FiniteOn (accepted f M) := by
  refine ⟨(intList 0 (4*(N f:Int)-1)).flatMap fun k =>
    (intList (farL f) (xHi f)).flatMap fun x =>
    (intList 0 (Z f (top f))).map fun z => Site.mk k x z,?_⟩
  rintro p ⟨b,c,i,_,g,_⟩
  have := a _ b
  unfold Anch at this
  exact List.mem_flatMap.mpr ⟨p.k,int_mem.mpr (by omega),List.mem_flatMap.mpr ⟨p.x,int_mem.mpr c,
    List.mem_map.mpr ⟨p.z,int_mem.mpr ⟨g.1,g.2.1⟩,rfl⟩⟩⟩

def tiles (f : Spec) (d : K) : Products Site K 3 where
  lo p i := RealAxis.lower d (format f) (low f i) (idx f p i)
  hi p i := RealAxis.upper d (format f) (high f i) (idx f p i)
  slot p i := RealAxis.Slot d (format f) (low f i) (high f i) (idx f p i)

def testWord (f : Spec) (d : K) (v : VecD Int 3) (w : Word) :=
  let c := RealAxis.centre d (format f)
  BetweenOutputs f d w.horiz (c (v 0) + c (v 1)) ∧
  ∃ j, Rounds d (format f) (c (v 0) + c (v 2)) j ∧ w.vert.lo ≤ j ∧ j ≤ w.vert.hi

/-- The physical union is restricted to the leaf's anchor ranks before
taking the interior. The domain uses all 8·2^r anchor cells. -/
def clipped (f : Spec) (d : K) (M : Int → Prop) (x : VecD K 3) :=
  (∀ i, RealAxis.InClip d (format f) (low f i) (high f i) (x i)) ∧
  ∃ v : VecD Int 3, (∀ i, Rounds d (format f) (x i) (v i)) ∧
    M (v 0 - anchorRank f 0) ∧ ∃ w ∈ guards f, testWord f d v w

theorem test_iff (hd : 0 < d) (a : i < f.r) {I : Interval} (u : I ∈ pairX f i) (p : Site) :
    testWord f d (idx f p) ⟨I,⟨Z f (10*i+2),Z f (10*i+6)⟩⟩ ↔
    Interval.Uses f p.k p.x I ∧
      Rank.span (format f) 1 (Z f (10*i+2)) (Z f (10*i+6)) (2*height f p.k p.z) := by
  have z := good_z a
  refine and_congr (exact_output hd (good_x u) p.k p.x) ?_
  rw [← Rank.union (format f) (d:=1) (by decide) _ _ _ (Int.le_of_lt z.2.1)]
  change (∃ j, Rounds d _ (RealAxis.centre d (format f) (anchorRank f p.k) +
    RealAxis.centre d (format f) p.z) j ∧ Z f (10*i+2) ≤ j ∧ j ≤ Z f (10*i+6)) ↔ _
  simp only [Rounds,RealAxis.real_sum hd,height,valZ,
    Int.add_comm (Rank.val (format f) p.z)]
  constructor
  · rintro ⟨j,⟨_,g⟩,l,h⟩; exact ⟨j,l,h,g⟩
  rintro ⟨j,l,h,g⟩
  exact ⟨j,⟨⟨by omega,by omega⟩,g⟩,l,h⟩

theorem in_box (a : ∀ k, M k → Anch f k) (u : accepted f M p) : bounded f p := by
  obtain ⟨b,c,i,_,g,_⟩ := u
  exact (range (a _ b)).mpr ⟨c,g.1,g.2.1⟩

theorem tile_union (hd : 0 < d) (a : ∀ k, M k → Anch f k) :
    clipped f d M = (tiles f d).Region (accepted f M) := by
  funext x
  apply propext
  constructor
  · rintro ⟨c,v,b,m,⟨I,J⟩,g,u⟩
    let p := Site.mk (v 0-anchorRank f 0) (v 1+block f f.prec) (v 2)
    have e : idx f p = v := by
      funext i; refine each (P:=fun j => idx f p j = v j) ?_ ?_ ?_ i <;>
        simp [p,idx,triple,anchorRank,rank] <;> omega
    have mem : (tiles f d).Member p x := by
      intro i; simp only [tiles,e]; exact ⟨c i,(b i).2⟩
    have box := (range (p:=p) (a _ m)).mp (fun i => RealAxis.slot_idx hd (mem i))
    obtain ⟨i,h,r,s⟩ := guards_mem.mp g
    change J = _ at s
    subst J
    rw [← e,test_iff hd h r] at u
    exact ⟨p,⟨m,box.1,i,h,⟨box.2.1,box.2.2,u.2⟩,I,r,u.1⟩,mem⟩
  rintro ⟨p,⟨b,c,i,h,g,I,r,u⟩,m⟩
  have j := a _ b
  have t := tick_size f
  have w := input_ranks (f:=f) (p:=⟨p.k,p.x,0⟩) ⟨j,c.1,c.2,by simp only [Vertical]; omega⟩
  simp only at w
  have z := z_codes (f:=f) (n:=top f) (by unfold top; omega) (by omega)
  have good : ∀ i, Frame.FiniteRank (format f) (idx f p i) := by
    have := g.1; have := g.2.1
    apply each <;> simp [Frame.FiniteRank,idx,triple] <;> omega
  refine ⟨fun i => (m i).1,idx f p,fun i => ⟨good i,(m i).2⟩,?_,_,
    guards_mem.mpr ⟨i,h,r,rfl⟩,(test_iff hd h r _).mpr ⟨u,g.2.2⟩⟩
  rwa [show idx f p 0-anchorRank f 0 = p.k by simp [idx,triple,anchorRank]; omega]

theorem regular (hd : 0 < d) (a : ∀ k, M k → Anch f k) :
    (tiles f d).Regular (accepted f M) := by
  refine ⟨fun _ _ _ h => RealAxis.slot_hull h,?_,?_⟩
  · intro p t i x l u
    have v := in_box a t i
    exact RealAxis.slot_inside hd v.1 v.2 l u
  intro p q _ _ i x xp xq y h
  have eq : idx f p i = idx f q i := RealAxis.unique hd xp.2 xq.2
  simp only [tiles,eq] at h ⊢; exact h

theorem thick (hd : 0 < d) (f : Spec) (M : Int → Prop) :
    (tiles f d).Thick (accepted f M) 0 := by
  intro p _ i
  have v := RealAxis.clipped_width hd (format f) (nontrivial f i) (idx f p i)
  simp only [tiles]; grind

theorem chains (hd : 0 < d) (a : ∀ k, M k → Anch f k) :
    (tiles f d).Chains (accepted f M) Touch := by
  apply Products.chains_of_contacts (regular hd a) (finite f M a)
  intro p q u v x s t
  have meet (i : Fin 3) : Next (idx f p i) (idx f q i) :=
    RealAxis.meeting hd (in_box a u i).1 (in_box a u i).2
      (in_box a v i).1 (in_box a v i).2 (s i) (t i)
  apply Walk.step u v
  have := meet 0; have := meet 1; have := meet 2
  simp [Touch,Next,idx,triple,anchorRank,rank] at *; omega

theorem facets (hd : 0 < d) (a : ∀ k, M k → Anch f k) :
    (tiles f d).Facets (accepted f M) Facet := by
  have eq (p : Site) (i : Fin 3) : idx f p i =
      coords f p i - (if i=2 then rank f (zInput f 0) else 0) := by
    refine each (P:=fun j => idx f p j =
      coords f p j - (if j=2 then rank f (zInput f 0) else 0)) ?_ ?_ ?_ i <;>
      simp [idx,coords,triple,zInput,rank] <;> omega
  have step {p q : Site} (u : accepted f M p) (v : accepted f M q)
      (s : AxisStep f p q) : (tiles f d).Glue p q := by
    obtain ⟨i,h,k⟩ := s
    have next : idx f q i = idx f p i + 1 := by rw [eq,eq,h]; omega
    have t := RealAxis.neighbor hd (format f) (in_box a u i).1 (in_box a v i).2 next
    refine ⟨i,t.1,t.2,?_⟩
    intro j b
    simp only [tiles,eq,k j b,and_self]
  intro p q u v s
  exact (oriented f s).imp_right (Or.imp (step u v) (step v u))

theorem port_live (a : j < N f) (b : i < f.r) (m : M (liveK j)) (s : Bool) :
    accepted f M (port f j i s) := by
  have c := core_bounds f
  have x : Full f (core f s) := by unfold Full; cases s <;> omega
  have ax := anch a
  refine ⟨m,x,i,b,core_band ax b,(pair_iff ax x).mpr ?_⟩
  rw [read_cell a _ b]; have := inside ax (t:=⟨i,false⟩) b
  cases s <;> simp <;> omega

def reads (K : Type) [LE K] [LT K] [Field K] (f : Spec) (M : Int → Prop) (σ : Bool) (j i : Nat) :=
  let d := δ K f
  ArcD (Erode (clipped f d M) σ 0)
    ((tiles f d).Mid (port f j i false)) ((tiles f d).Mid (port f j i true))

theorem physical_signature (complete : CompleteD K) (a : j < N f) (b : i < f.r)
    (m : M (liveK j)) (near : ∀ k, M k → Next (liveK j) k) (σ : Bool) :
    reads K f M σ j i ↔ gray j i = false := by
  have ax (k) (l : M k) : Anch f k := by
    have := near k l
    unfold Anch; unfold Next liveK at this; omega
  have hd := positive (K:=K) f
  have g := regular hd ax
  have h := thick hd f M
  have u := port_live a b m false
  have v := port_live a b m true
  have hu := (h.room u).member g u (by grind)
  have hv := (h.room v).member g v (by grind)
  unfold reads; dsimp only
  rw [tile_union hd ax]
  constructor
  · intro arc
    apply (signature a b m near touchTrack).mp
    exact chains hd ax _ _ u v _ _ hu hv ((arc.same complete).widen (fun _ t => t.inSet (by grind)))
  intro e
  exact (Products.mid_walk g (facets hd ax) (by grind) h σ
    ((signature a b m near facetTrack).mpr e)).arc

def onFace (f : Spec) (k : Int) (i : Nat) (s : Bool) : Site :=
  ⟨k,core f s,Z f (10*i+3)⟩

/-- This observation needs no index j and does not distinguish the
first boundary of a leaf from its last boundary. -/
def exposed (K : Type) [LE K] [LT K] [Field K] (f : Spec) (M : Int → Prop) (σ : Bool) (i : Nat) :=
  let d := δ K f
  ∃ k, accepted f M (onFace f k i false) ∧ accepted f M (onFace f k i true) ∧
    ArcD (Erode (clipped f d M) σ 0)
      ((tiles f d).Mid (onFace f k i false)) ((tiles f d).Mid (onFace f k i true))

theorem exposed_iff (complete : CompleteD K) (a : j < N f) (b : i < f.r)
    (m : M (liveK j)) (near : ∀ k, M k → Next (liveK j) k) (σ : Bool) :
    exposed K f M σ i ↔ gray j i = false := by
  constructor
  · rintro ⟨k,u,v,arc⟩
    have ax (l) (h : M l) : Anch f l := by
      have := near l h
      unfold Anch; unfold Next liveK at this; omega
    have hd := positive (K:=K) f
    have g := regular hd ax
    have h := thick hd f M
    have hu := (h.room u).member g u (by grind)
    have hv := (h.room v).member g v (by grind)
    rw [tile_union hd ax] at arc
    have w := chains hd ax _ _ u v _ _ hu hv ((arc.same complete).widen (fun _ t => t.inSet (by grind)))
    have step (s) : Touch (port f j i s) (onFace f k i s) :=
      ⟨near k u.1,by simp [Next,onFace,port]; omega,by simp [Next,onFace,port]; omega⟩
    apply (signature a b m near touchTrack).mp
    exact .join (.step (port_live a b m false) u (step false))
      (.join w (.rev (.step (port_live a b m true) v (step true))))
  intro e
  exact ⟨liveK j,port_live a b m false,port_live a b m true,
    (physical_signature complete a b m near σ).mpr e⟩

/-- Leaf ids may be used on either side of a seam. A fixed local readout
of the port-pair connectivity suffices for the lower bound, without
assuming any equivalence between a physical arc and a graph walk. -/
theorem physical_lower (complete : CompleteD K) (σ : Bool) {C : Type} (f : Spec)
    (mask : Nat → Int → Prop) (has : ∀ j, j < N f → mask j (liveK j))
    (short : ∀ j, j < N f → ∀ k, mask j k → Next (liveK j) k)
    (library : List C) (useLeaf : Nat → C) (read : C → Nat → Prop)
    (use : ∀ j, j < N f → useLeaf j ∈ library)
    (view : ∀ j, j < N f → ∀ i, i < f.r →
      (read (useLeaf j) i ↔ exposed K f (mask j) σ i)) :
    2^f.r ≤ library.length := by
  apply leaf_lower f facetTrack mask has short library useLeaf read use
  intro j a i b
  rw [view _ a _ b,exposed_iff complete a b (has j a) (short j a),
    signature a b (has j a) (short j a) facetTrack]

end Wiring.Rows.Template
