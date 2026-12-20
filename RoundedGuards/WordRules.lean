import RankWords
namespace Wiring.Frame
open Pillar
variable {f : Formula} {i j e : Nat} {a b k x y z m n : Int}
variable {r s d : Int} {p : Site} {b' : Bridge} {q : Post} {v : Port}

/-- Only these auxiliary rows are emitted. Clause sides on literal rows
are consequences of the lane spans, not extra guard words. -/
def Pad (f : Formula) : Post → Int → Prop
  | .station _ _, _ => False
  | .clause c b, r => c < f.m ∧
      (r = row c - 1 ∨ r = row c - 3 ∨ r = row c - 5 ∨
       (r = row c - 7 ∧ seam f c b = true) ∨
       (c = 0 ∧ b = false ∧ -7 ≤ r ∧ r ≤ 0))
  | .back, r => bottom f < r ∧ r < H f

def postX (f : Formula) : Post → Interval
  | .station j _ => ⟨stationOut f j,stationOut f j⟩
  | .clause _ true => ⟨farL f,farEnd f⟩
  | .clause _ false => ⟨stationOut f 0,nearEnd f⟩
  | .back => ⟨retBegin f,retEnd f⟩

def edgeX (f : Formula) : Bridge → Interval
  | .wire j _ => ⟨stationOut f (j+1),stationOut f j⟩
  | .lane _ _ => ⟨farL f,nearEnd f⟩
  | .bottom | .top => ⟨stationOut f 0,retEnd f⟩

def bandZ (f : Formula) (d r s : Int) : Interval := ⟨zOut f (r+d),zOut f (s+d)⟩

inductive Rule where
  | tower (j : Nat) (v : Port)
  | edge (b : Bridge)
  | pad (q : Post) (r : Int)
  | fill
  deriving DecidableEq

def Issued (f : Formula) (plus : Bool) : Rule → Prop
  | .tower j v => ValidPost f (.station j v)
  | .edge b => ValidBridge f b
  | .pad q r => Pad f q r
  | .fill => plus = true

def emit (f : Formula) (d : Int) : Rule → List Word
  | .tower j v => [⟨postX f (.station j v),bandZ f d (Port.lo f j v) (Port.hi f j v)⟩]
  | .edge b => (splitAtMarks (edgeX f b) ((rowTests f b).map (mark f))).map
      fun I => ⟨I,bandZ f d (height f b) (height f b)⟩
  | .pad q r => [⟨postX f q,bandZ f d r r⟩]
  | .fill => [⟨postX f (.station f.n .low),bandZ f d 0 (H f)⟩]

theorem pad_span (u : Pad f q r) : ValidPost f q ∧ low f q ≤ r ∧ r ≤ high f q := by
  cases q with
  | station => contradiction
  | back => simp [Pad,ValidPost,low,high] at *; omega
  | clause c b =>
    simp only [Pad,ValidPost,low,high,row] at *
    split <;> split <;> grind

theorem edge_span (u : ValidBridge f b') : bottom f ≤ height f b' ∧ height f b' ≤ H f := by
  have := f.pairs
  cases b' with
  | wire j g => cases g <;> simp [ValidBridge,bottom,height,Gate.height,t,H] at * <;> omega
  | lane | bottom | top => simp only [ValidBridge,bottom,height,row,H] at * <;> omega

theorem tower_good (f : Formula) (u : j ≤ f.n) :
    -(Rank.K (format f):Int) < rank f (stationOut f j) ∧ rank f (stationOut f j) < 0 := by
  have := station_bounds f
  exact rank_bounds f (e:=exponent j) (m:=stationM f)
    (by unfold exponent; omega) (by omega) (by omega)

theorem band_good (g : Shift f d) (l : bottom f ≤ r) (e : r ≤ s) (h : s ≤ H f) :
    (bandZ f d r s).Good f := by
  have m := z_limits (row_bounds g l (by omega))
  have n := z_limits (row_bounds g (by omega) h)
  have p := rank_bounds f (e:=1) (m:=zM f (r+d)) (by omega) (by omega) (by omega)
  have t := rank_bounds f (e:=1) (m:=zM f (s+d)) (by omega) (by omega) (by omega)
  exact ⟨p.1,by simp only [bandZ,zOut,zM]; omega,t.2⟩

theorem end_good (f : Formula) :
    (Interval.mk (farL f) (farEnd f)).Good f ∧
    (Interval.mk (stationOut f 0) (nearEnd f)).Good f ∧
    (Interval.mk (retBegin f) (retEnd f)).Good f ∧
    (Interval.mk (farL f) (nearEnd f)).Good f ∧
    (Interval.mk (stationOut f 0) (retEnd f)).Good f := by
  have := tick_size f; have := tick_mod f
  have := station_bounds f
  have tp := tower_good f (j:=0) (by omega)
  have lo := rank_bounds f (e:=exponent f.n) (m:=2*ticks f) (by omega) (by omega) (by omega)
  have fr := rank_bounds f (e:=exponent f.n) (m:=7*ticks f/4) (by omega) (by omega) (by omega)
  have nr := rank_bounds f (e:=4) (m:=5*ticks f/4) (by unfold exponent; omega) (by omega) (by omega)
  have rl := rank_bounds f (e:=3) (m:=ticks f) (by unfold exponent; omega) (by omega) (by omega)
  have rr := rank_bounds f (e:=2) (m:=7*ticks f/4) (by unfold exponent; omega) (by omega) (by omega)
  have ba : block f 4 = block f 3 + ticks f := block_add f 3
  have bb : block f 3 = block f 2 + ticks f := block_add f 2
  have := f.depth
  have bc := block_mono f (i:=4) (j:=exponent f.n) (by unfold exponent; omega)
  refine ⟨⟨lo.1,?_,fr.2⟩,⟨tp.1,?_,nr.2⟩,⟨rl.1,?_,rr.2⟩,⟨lo.1,?_,nr.2⟩,⟨tp.1,?_,rr.2⟩⟩
  all_goals simp only [farL,farEnd,stationOut,stationM,nearEnd,retBegin,retEnd,show exponent 0 = 4 by rfl]
  all_goals omega

theorem post_good (v : ValidPost f q) : (postX f q).Good f := by
  obtain ⟨a,b,c,_⟩ := end_good f
  cases q with
  | station j w => exact ⟨(tower_good f v.1).1,Int.le_refl _,(tower_good f v.1).2⟩
  | clause i t => cases t; exact b; exact a
  | back => exact c

theorem edge_good (v : ValidBridge f b') : (edgeX f b').Good f := by
  obtain ⟨_,_,_,s,t⟩ := end_good f
  cases b' with
  | lane => exact s
  | bottom | top => exact t
  | wire j g =>
    have := block_mono f (i:=exponent j) (j:=exponent (j+1)) (by unfold exponent; omega)
    have := ticks_pos f
    exact ⟨(tower_good f (j:=j+1) v.1).1,by simp only [edgeX,stationOut]; omega,
      (tower_good f (j:=j) (Nat.le_of_lt v.1)).2⟩

theorem emit_good {t : Rule} {w : Word} {plus : Bool}
    (g : Shift f d) (u : Issued f plus t) (a : w ∈ emit f d t) : w.Good f := by
  cases t with
  | tower j b =>
    simp only [emit,List.mem_singleton] at a; subst w
    change ValidPost f (.station j b) at u
    have h := station_size u
    exact ⟨post_good (q:=.station j b) u,band_good (r:=Port.lo f j b) (s:=Port.hi f j b) g (by unfold bottom; omega) (by omega) (by omega)⟩
  | pad q r =>
    simp only [emit,List.mem_singleton] at a; subst w
    change Pad f q r at u
    have h := pad_span u; have := h.1.bounds
    exact ⟨post_good h.1,band_good (r:=r) (s:=r) g (by omega) (by omega) (by omega)⟩
  | edge b =>
    simp only [emit,List.mem_map] at a
    obtain ⟨I,j,rfl⟩ := a
    change ValidBridge f b at u
    exact ⟨split_good (edge_good u) j,band_good g (edge_span u).1 (Int.le_refl _) (edge_span u).2⟩
  | fill =>
    simp only [emit,List.mem_singleton] at a; subst w
    exact ⟨post_good (f:=f) (q:=.station f.n .low) (by simp [ValidPost]),
      band_good (r:=0) (s:=H f) g (by unfold bottom; omega) (by unfold H; omega) (by omega)⟩

end Wiring.Frame
