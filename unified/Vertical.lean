import FullDecoder
namespace Wiring.Frame
open Pillar
variable {f : Formula} {i j e : Nat} {a b k x y z m n : Int}
variable {r s d : Int}

def zInput (f : Formula) (z : Int) := -block f 2-(9*ticks f/8-z)
def zM (f : Formula) (r : Int) := 7*ticks f/4-2*r-1
def zOut (f : Formula) (r : Int) := -block f 1-zM f r
def Within (f : Formula) (r : Int) := -U f ≤ r ∧ r ≤ U f
def Shift (f : Formula) (d : Int) := d = 0 ∨ d = shift f
def Vertical (f : Formula) (z : Int) := -ticks f/16 ≤ z ∧ z ≤ ticks f/16
def Box (f : Formula) (p : Site) :=
  Anchor f p.k ∧ farL f ≤ p.x ∧ p.x ≤ xHi f ∧ Vertical f p.z

theorem z_limits (a : Within f r) :
    ticks f < zM f r ∧ zM f r < 2*ticks f ∧ (-block f 1-zM f r)%2 = 1 := by
  have := tick_size f
  have := tick_mod f
  have := block_even f 1
  unfold Within at a
  unfold zM; omega

theorem row_bounds (g : Shift f d) (l : bottom f ≤ r) (h : r ≤ H f) : Within f (r+d) := by
  unfold Within U shift bottom H Shift at *
  unfold shift H at g
  omega

theorem safe_z (a : Anchor f k) (u : Within f r) (v : Within f s) (b : Band r s k z) :
    Vertical f z := by
  have := tick_size f; have := drift a
  unfold Within at u v
  unfold Band at b
  unfold Vertical; omega

theorem vertical_span (a : Anchor f k) (w : Vertical f z) (u : Within f r) (v : Within f s) :
    Span f k (zInput f z) (zOut f r) (zOut f s) ↔ Band r s k z := by
  have := z_limits u; have := z_limits v
  have := tick_size f; have := tick_mod f
  unfold Vertical at w
  rw [zInput,zOut,zOut,tests,sum_bin a _ (by omega) (by omega),
    lower_bin f 1 (by omega) (by omega),upper_bin f 1 (by omega) (by omega),
    show pow2 1=2 by rfl,show pow2 2=4 by rfl]
  unfold Band zM at *
  omega

theorem move_vertical (a : Anchor f k) (w : Vertical f z) (g : Shift f d)
    (l : bottom f ≤ r) (e : r ≤ s) (h : s ≤ H f) :
    Span f k (zInput f z) (zOut f (r+d)) (zOut f (s+d)) ↔ Band r s k (z-d) := by
  rw [vertical_span a w (row_bounds g l (by omega)) (row_bounds g (by omega) h)]
  unfold Band; omega

theorem row_hit (a : Anchor f k) (w : Vertical f z) (g : Shift f d)
    (l : bottom f ≤ r) (h : r ≤ H f) :
    Hit f k (zInput f z) (zOut f (r+d)) ↔ Live k ∧ z-d+phase k = r := by
  rw [Hit,move_vertical a w g l (by omega) h]
  unfold Band Live phase; omega

theorem anchor_rank_step (f : Formula) (k : Int) : anchorRank f (k+1) = anchorRank f k+1 := by
  unfold anchorRank; omega

theorem z_step (f : Formula) (z : Int) :
    rank f (zInput f (z+1)) = rank f (zInput f z)+1 := by unfold zInput rank; omega

theorem input_ranks {p : Site} (h : Box f p) :
    (0 < anchorRank f p.k ∧ anchorRank f p.k < (Rank.K (format f):Int)) ∧
    (-(Rank.K (format f):Int) < rank f p.x ∧ rank f p.x < 0) ∧
    (-(Rank.K (format f):Int) < rank f (zInput f p.z) ∧ rank f (zInput f p.z) < 0) := by
  have := tick_size f
  have v := h.2.2.2
  unfold Vertical at v
  have lo := h.2.1; have hi := h.2.2.1
  unfold farL at lo; unfold xHi at hi
  have := rank_bounds f (e:=exponent f.n) (m:=2*ticks f) (by omega) (by omega) (by omega)
  have := rank_bounds f (e:=2) (m:=3*ticks f/2) (by unfold exponent; omega) (by omega) (by omega)
  refine ⟨anchor_bounds h.1,by unfold rank at *; omega,?_⟩
  exact rank_bounds f (m:=9*ticks f/8-p.z) (e:=2) (by unfold exponent; omega) (by omega) (by omega)

end Wiring.Frame
