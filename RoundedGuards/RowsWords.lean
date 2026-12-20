import RowsLayout
namespace Wiring.Rows
open Pillar
variable {f : Spec} {i j e : Nat} {a b k x y z m n : Int}
variable {c v w l : Nat} {s t : Bool} {r : Int} {p q : Site}

def wide (f : Spec) : Interval := ⟨farL f,xmax f⟩
def capX (f : Spec) (s : Bool) : Interval :=
  if s then ⟨east f,xmax f⟩ else ⟨farL f,west f⟩
def oneZ (f : Spec) (r : Int) : Interval := ⟨zOut f r,zOut f r⟩
def emitLane (f : Spec) (c i : Nat) : List Word :=
  (splitAtMarks (wide f) ((f.cuts c i).map (mark f))).map
    fun I => ⟨I, oneZ f (lane f c i)⟩
def pads (f : Spec) (v : Nat) : List Int :=
  (intList (startRow f v) (stopRow f v)).filter (fun r => r%2 == 1)
def rods (f : Spec) (v : Nat) : List Word :=
  (pads f v).map fun r => ⟨capX f (side v),oneZ f r⟩
def pillars (f : Spec) : List Word :=
  ([false,true].filter fun t => decide ((if t then 2 else 1) ≤ f.b)).map
    fun t => ⟨capX f (endSide f t),zBand f t⟩
def words (f : Spec) : List Word :=
  ((List.range f.m).flatMap fun c => (List.range f.d).flatMap (emitLane f c)) ++
  ((List.range (f.m+1)).flatMap (rods f)) ++ pillars f

def holes (f : Spec) (j c i : Nat) :=
  ((f.cuts c i).filter (active (gray j))).map (loc f (liveK j))
def Line (f : Spec) (j c i : Nat) (p : Site) :=
  j < N f ∧ c < f.m ∧ i < f.d ∧ p.k = liveK j ∧ p.z + j = lane f c i ∧
    Full f p.x ∧ p.x ∉ holes f j c i
def Rail (f : Spec) (j v : Nat) (p : Site) :=
  j < N f ∧ p.k = liveK j ∧ Rod f v (p.z+j) ∧ Cap f p.k (side v) p.x
def Tower (f : Spec) (t : Bool) (p : Site) :=
  enabled f t ∧ Anch f p.k ∧ Cap f p.k (endSide f t) p.x ∧ Vertical f p.z ∧ foot f t p.k p.z
def On (f : Spec) (p : Site) :=
  (∃ j c i, Line f j c i p) ∨ (∃ j v, Rail f j v p) ∨ (∃ t, Tower f t p)

theorem hole_mem :
    x ∈ holes f j c i ↔ ∃ u ∈ f.cuts c i, active (gray j) u = true ∧ loc f (liveK j) u = x := by
  simp only [holes,List.mem_map,List.mem_filter,and_assoc]

theorem hole_bound (a : j < N f) (b : c < f.m) (d : i < f.d)
    (h : x ∈ holes f j c i) : leftGap f < x ∧ x < rightGap f := by
  obtain ⟨u,t,_,rfl⟩ := hole_mem.mp h
  exact inside (anch a) (f.scope _ b _ d _ t)

theorem cap_clear (a : j < N f) (b : c < f.m) (d : i < f.d) (u : Anch f k)
    (h : Cap f k s x) : x ∉ holes f j c i := by
  intro bad
  have := hole_bound a b d bad
  have v := cap_bound u h; split at v <;> omega

theorem cap_iff (a : Anch f k) (hx : Full f x) (s : Bool) :
    Interval.Uses f k x (capX f s) ↔ Cap f k s x := by
  obtain ⟨l,u⟩ := tests.mp (full_span a hx)
  cases s <;> simp only [capX,Interval.Uses,tests,Cap,Bool.false_eq_true,↓reduceIte,
    hx,l,u,true_and,and_true]

theorem in_words {w : Word} : w ∈ words f ↔
    (∃ c i I, c < f.m ∧ i < f.d ∧ I ∈ splitAtMarks (wide f) ((f.cuts c i).map (mark f)) ∧
      w = ⟨I,oneZ f (lane f c i)⟩) ∨
    (∃ v r, Rod f v r ∧ r%2 = 1 ∧ w = ⟨capX f (side v),oneZ f r⟩) ∨
    (∃ t, enabled f t ∧ w = ⟨capX f (endSide f t),zBand f t⟩) := by
  simp only [words,emitLane,rods,pillars,pads,List.mem_append,List.mem_flatMap,
    List.mem_range,List.mem_map,List.mem_filter,int_mem,beq_iff_eq,decide_eq_true_eq,
    List.mem_cons,List.not_mem_nil,or_false,Rod,enabled,Nat.lt_succ_iff]
  constructor
  · rintro ((⟨c,l,i,u,I,h,rfl⟩|⟨v,b,r,⟨d,t⟩,rfl⟩)|⟨t,⟨_,e⟩,rfl⟩)
    · exact .inl ⟨_,_,_,l,u,h,rfl⟩
    · exact .inr (.inl ⟨_,_,⟨b,d⟩,t,rfl⟩)
    exact .inr (.inr ⟨_,e,rfl⟩)
  rintro (⟨c,i,I,l,u,h,rfl⟩|⟨v,r,⟨b,d⟩,t,rfl⟩|⟨t,e,rfl⟩)
  · exact .inl (.inl ⟨_,l,_,u,_,h,rfl⟩)
  · exact .inl (.inr ⟨_,b,_,⟨d,t⟩,rfl⟩)
  exact .inr ⟨t,⟨by cases t <;> simp,e⟩,rfl⟩

theorem lane_test (a : j < N f) (b : c < f.m) (d : i < f.d) (hx : Full f x) :
    (∃ I ∈ splitAtMarks (wide f) ((f.cuts c i).map (mark f)),
      Interval.Uses f (liveK j) x I) ↔ x ∉ holes f j c i := by
  rw [split_accepts,and_iff_right (show Interval.Uses f (liveK j) x (wide f) from
    full_span (anch a) hx),hole_mem]
  apply not_congr
  constructor
  · rintro ⟨y,h,u⟩
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp h
    have := (read_cell a t (f.scope _ b _ d _ m) x).mp u
    exact ⟨t,m,this.1,this.2.symm⟩
  rintro ⟨t,m,h,e⟩
  exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,(read_cell a t (f.scope _ b _ d _ m) x).mpr ⟨h,e.symm⟩⟩

theorem line_on (h : Line f j c i p) : Allowed f (words f) p := by
  obtain ⟨a,b,d,k,z,x,t⟩ := h
  obtain ⟨I,mem,v⟩ := (lane_test a b d x).mpr t
  have ak : Anch f p.k := k.symm ▸ anch a
  have l := lane_bounds b d
  have vz : Vertical f p.z := by
    rw [show p.z = lane f c i-j by omega]; exact z_safe a l.1 l.2.1
  exact ⟨⟨ak,x.1,x.2,vz⟩,_,in_words.mpr (.inl ⟨_,_,_,b,d,mem,rfl⟩),
    by rw [k]; exact v,(vertical_row ak vz l.1 l.2.1).mpr ⟨_,a,k,z⟩⟩

theorem words_exact (f : Spec) : Allowed f (words f) = On f := by
  funext p; apply propext
  constructor
  · rintro ⟨⟨a,l,u,z⟩,w,h,t⟩
    have x : Full f p.x := ⟨l,u⟩
    rcases in_words.mp h with ⟨c,i,I,b,d,g,rfl⟩|⟨v,r,q,_,rfl⟩|⟨s,b,rfl⟩
    · have e := lane_bounds b d
      obtain ⟨j,hj,k,r⟩ := (vertical_row a z e.1 e.2.1).mp t.2
      refine .inl ⟨_,_,_,hj,b,d,k,r,x,(lane_test hj b d x).mp ⟨_,g,?_⟩⟩
      rw [← k]; exact t.1
    · have e := rod_iff.mp q
      obtain ⟨j,hj,k,rfl⟩ := (vertical_row a z e.2.1 e.2.2.1).mp t.2
      exact .inr (.inl ⟨_,_,hj,k,q,(cap_iff a x _).mp t.1⟩)
    exact .inr (.inr ⟨_,b,a,(cap_iff a x _).mp t.1,z,(vertical_pillar a z _).mp t.2⟩)
  rintro (⟨j,c,i,h⟩|⟨j,v,h,k,r,x⟩|⟨t,e,a,x,z,g⟩)
  · exact line_on h
  · have a : Anch f p.k := k.symm ▸ anch h
    by_cases odd : (p.z+j)%2 = 1
    · have e := rod_iff.mp r
      have z : Vertical f p.z := by
        simpa using z_safe h e.2.1 e.2.2.1
      exact ⟨⟨a,x.1.1,x.1.2,z⟩,_,in_words.mpr (.inr (.inl ⟨_,_,r,odd,rfl⟩)),
        (cap_iff a x.1 _).mpr x,(vertical_row a z e.2.1 e.2.2.1).mpr ⟨_,h,k,rfl⟩⟩
    obtain ⟨c,i,b,d,w,_⟩ := rod_even r (by omega)
    exact line_on ⟨h,b,d,k,w,x.1,cap_clear h b d a x⟩
  exact ⟨⟨a,x.1.1,x.1.2,z⟩,_,in_words.mpr (.inr (.inr ⟨_,e,rfl⟩)),
    (cap_iff a x.1 _).mpr x,(vertical_pillar a z _).mpr g⟩

theorem words_good (f : Spec) : ∀ w ∈ words f, Word.Good f w := by
  have h := tick_size f; have := peak_m f; have := peak_ok f
  have := block_mono f (i:=2) (j:=peak f) (by omega)
  have : block f 2 = block f 1 + ticks f := block_add f 1
  have far := rank_bounds f (e:=peak f) (m:=2*ticks f) (by omega) (by omega) (by omega)
  have right := rank_bounds f (e:=2) (m:=ticks f) (by omega) (by omega) (by omega)
  have low := rank_bounds f (e:=2) (m:=5*ticks f/4) (by omega) (by omega) (by omega)
  have high := rank_bounds f (e:=1) (m:=3*ticks f/2) (by omega) (by omega) (by omega)
  have xg : (wide f).Good f ∧ ∀ s, (capX f s).Good f := by
    unfold rank at far right
    constructor
    · simp only [wide,Interval.Good,rank,farL,xmax]; omega
    intro s; cases s <;> simp only [Interval.Good,rank,capX,Bool.false_eq_true,↓reduceIte,
      farL,xmax,east,west] <;> omega
  have zg {r : Int} (l : 0 ≤ r) (u : r ≤ J f) : (oneZ f r).Good f := by
    have := z_limits l u
    have := rank_bounds f (e:=1) (m:=zM f r) (by omega) (by omega) (by omega)
    exact ⟨this.1,Int.le_refl _,this.2⟩
  intro w hw
  rcases in_words.mp hw with ⟨c,i,I,b,d,g,rfl⟩|⟨v,r,q,_,rfl⟩|⟨s,b,rfl⟩
  · have e := lane_bounds b d
    exact ⟨split_good xg.1 g,zg e.1 e.2.1⟩
  · have e := rod_iff.mp q
    exact ⟨xg.2 _,zg e.2.1 e.2.2.1⟩
  refine ⟨xg.2 _,?_⟩
  have := top_size f
  have := zg (r:=0) (by omega) (by omega)
  have := zg (r:=J f) (by omega) (by omega)
  simp only [oneZ,Interval.Good,rank,zOut,zM] at *
  cases s <;> simp only [zBand,Bool.false_eq_true,↓reduceIte,
    lowZ,highZ,zOut,zM] <;> omega

end Wiring.Rows
