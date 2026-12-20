import Unified.PromiseGraph

/-! The three extra words, with exact wall arithmetic on the two added
anchor ranks as well as on the entire original range. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}

open Pillar
namespace Endpoint
attribute [local instance] Semiring.natCast Ring.intCast
variable {p q : Site} {k l x z : Int} {j : Nat} {v : Port} {b c : Bool}


def Halo (f : Formula) (k : Int) := edgeK f - 2 ≤ k ∧ k ≤ 3*scale f.n/2-1

theorem halo (a : Anchor f k) : Halo f k := by unfold Halo edgeK Anchor at *; omega

theorem Halo.bounds (a : Halo f k) : 0 ≤ k ∧ k < ticks f ∧ 2*k < 3*scale f.n := by
  have := scale_mod f.n
  have := tick_size f
  unfold Halo edgeK at a; omega

theorem halo_val (a : Halo f k) :
    Rank.val (format f) (anchorRank f k) = (ticks f + k)*unit f := by
  have := a.bounds
  rw [anchorRank,Int.add_assoc,raw_bin f _ (by omega) (by omega)]; rfl

theorem halo_sum (a : Halo f k) (j : Nat) {m : Int} (l : ticks f ≤ m) (h : m ≤ 2*ticks f) :
    sum f k (-block f j-m) = (ticks f+k-m*pow2 j)*unit f := by
  rw [sum,val_bin f j l h,halo_val a]; grind

def gateM (f : Formula) := 2*ticks f - 1 - mult f (exponent f.n)
def gateX (f : Formula) := -block f (exponent f.n) - gateM f
def lead (f : Formula) (b : Bool) : Word :=
  ⟨⟨gateX f,stationOut f f.n⟩,bandZ f 0 (bandLo f b) (bandHi f b)⟩
def shaft (f : Formula) : Word := ⟨⟨gateX f,gateX f⟩,bandZ f 0 0 (H f)⟩
def table (f : Formula) :=
  lead f false :: lead f true :: shaft f :: words f false 0

theorem gate_limits (f : Formula) :
    ticks f < gateM f ∧ gateM f < 2*ticks f ∧ gateX f%2=1 ∧ gateX f ≤ stationOut f f.n := by
  have := tick_size f
  have := tick_mod f
  have := block_even f (exponent f.n)
  have := mult_bounds f (e:=exponent f.n) (by unfold exponent; omega) (by omega)
  unfold gateX gateM stationOut stationM; omega

theorem gate_good (f : Formula) :
    -(Rank.K (format f):Int) < rank f (gateX f) ∧ rank f (gateX f) < 0 := by
  have := gate_limits f
  exact rank_bounds f (e:=exponent f.n) (m:=gateM f) (by omega) (by omega) (by omega)

theorem lead_good (f : Formula) (b : Bool) : Word.Good f (lead f b) := by
  have := band_limits f b
  exact ⟨⟨(gate_good f).1,(gate_limits f).2.2.2,(tower_good f (j:=f.n) (by omega)).2⟩,
    band_good (.inl rfl) (by unfold bottom; omega) (by omega) this.2.2⟩

theorem shaft_good (f : Formula) : Word.Good f (shaft f) :=
  ⟨⟨(gate_good f).1,Int.le_refl _,(gate_good f).2⟩,
    band_good (.inl rfl) (by unfold bottom; omega) (by unfold H; omega) (Int.le_refl _)⟩

theorem table_good (f : Formula) : ∀ w ∈ table f, Word.Good f w := by
  intro w h
  simp only [table,List.mem_cons] at h
  rcases h with rfl|rfl|rfl|old
  · exact lead_good _ _
  · exact lead_good _ _
  · exact shaft_good _
  exact old_good f _ old

theorem extra_words (f : Formula) : (table f).length = (words f false 0).length + 3 := rfl

theorem gate_sum (a : Halo f k) :
    sum f k (farL f+1) = (k-gateM f*pow2 (exponent f.n))*unit f := by
  have := tick_size f
  have m := mult_eq f (e:=exponent f.n) (by have := prec_hi f; omega)
  rw [farL,show -block f (exponent f.n)-2*ticks f+1 =
    -block f (exponent f.n)-(2*ticks f-1) by omega,
    halo_sum a _ (by omega) (by omega)]
  unfold gateM; grind

theorem gate_pass (a : Halo f k) :
    Frame.lower f (gateX f) (sum f k (farL f+1)) ∧
    (upper f (gateX f) (sum f k (farL f+1)) ↔ k < edgeK f) := by
  have := a.bounds
  have := scale_mod f.n
  have m := gate_limits f
  have p : (-block f (exponent f.n)-gateM f)%2=1 := m.2.2.1
  rw [gate_sum a,gateX,lower_bin f _ (by omega) (by omega),upper_bin f _ (by omega) (by omega),
    scale_exp,edgeK]; omega

theorem gate_cut (a : Anchor f k) (h : farL f+1 ≤ x) :
    ¬ Hit f k x (gateX f) := by
  intro u
  have := (gate_pass (halo a)).2.mp (upper_mono (Frame.tests.mp u).2 h)
  unfold edgeK Anchor at *; omega


theorem root_space (f : Formula) :
    farL f+3 ≤ rootX f ∧ rootX f+1 ≤ xHi f := by
  have a := (first_anchor f).2.1
  have u := (((geom f).lay (probeK f)).bounds (j:=f.n) (by omega))
  have := ((geom f).lay (probeK f)).ret
  have := x_bounds a
  have := far_second a
  rw [root_column a] at u
  omega

theorem root_sum (a : Halo f k) (i : Int) (h : 0 ≤ i) (u : i ≤ 1) :
    sum f k (rootX f+i) =
      (k - (1-i)*pow2 (exponent f.n) - stationM f*pow2 (exponent f.n))*unit f := by
  have := tick_size f
  have := mult_bounds f (e:=exponent f.n) (by unfold exponent; omega) (by omega)
  have m := mult_eq f (e:=exponent f.n) (by have := prec_hi f; omega)
  rw [rootX,show -block f (exponent f.n)-(stationM f+mult f (exponent f.n)+1)+i =
    -block f (exponent f.n)-(stationM f+mult f (exponent f.n)+1-i) by omega,
    halo_sum a _ (by unfold stationM; omega) (by unfold stationM; omega)]
  grind

theorem lead_upper (a : Halo f k) :
    upper f (stationOut f f.n) (sum f k (rootX f)) ∧
    (upper f (stationOut f f.n) (sum f k (rootX f+1)) ↔ k < edgeK f) := by
  have := a.bounds
  have := scale_mod f.n
  have := station_bounds f
  have := block_even f (exponent f.n)
  have s := root_sum a 0 (by omega) (by omega)
  simp only [Int.add_zero,Int.sub_zero,Int.one_mul] at s
  rw [s,root_sum a 1 (by omega) (by omega),stationOut,
    upper_bin f _ (by omega) (by omega),upper_bin f _ (by omega) (by omega),
    scale_exp,edgeK]
  simp only [Int.sub_self,Int.zero_mul]; omega

theorem lead_range (a : Halo f k) (h : farL f+1 ≤ x) (u : x ≤ rootX f) :
    Span f k x (gateX f) (stationOut f f.n) :=
  Frame.tests.mpr ⟨lower_mono (gate_pass a).1 h,upper_mono (lead_upper a).1 u⟩

theorem lead_cut (a : Anchor f k) (h : Span f k x (gateX f) (stationOut f f.n)) :
    x ≤ rootX f := by
  by_cases e : rootX f+1 ≤ x
  · have := (lead_upper (halo a)).2.mp (upper_mono (Frame.tests.mp h).2 e)
    unfold edgeK Anchor at *; omega
  omega

theorem halo_band {r s : Int} (a : Halo f k) (w : Vertical f z)
    (l : bottom f ≤ r) (e : r ≤ s) (h : s ≤ H f) :
    (bandZ f 0 r s).Uses f k (zInput f z) ↔ Band r s k z := by
  have u := z_limits (row_bounds (f:=f) (d:=0) (.inl rfl) l (by omega))
  have v := z_limits (row_bounds (f:=f) (d:=0) (.inl rfl) (by omega) h)
  have := tick_size f; have := tick_mod f
  unfold Vertical at w
  simp only [Interval.Uses,bandZ]
  rw [zInput,zOut,zOut,Frame.tests,halo_sum a _ (by omega) (by omega),
    lower_bin f 1 (by omega) (by omega),upper_bin f 1 (by omega) (by omega),
    show pow2 1=2 by rfl,show pow2 2=4 by rfl]
  unfold Band zM at *
  omega

theorem lead_band (a : Halo f k) (w : Vertical f z) (b : Bool) :
    (lead f b).vert.Uses f k (zInput f z) ↔ Band (bandLo f b) (bandHi f b) k z := by
  have := band_limits f b
  exact halo_band a w (by unfold bottom; omega) (by omega) this.2.2

theorem only_deck (a : Allowed f (table f) p) (h : farL f+1 ≤ p.x) : Deck f p := by
  obtain ⟨g,w,l,u⟩ := a
  have cap (b : Bool) (v : Word.Accepts f p (lead f b)) : Deck f p :=
    .inr ⟨b,g,lead_cut g.1 v.1,(lead_band (halo g.1) g.2.2.2 b).mp v.2⟩
  simp only [table,List.mem_cons] at l
  rcases l with rfl|rfl|rfl|m
  · exact cap false u
  · exact cap true u
  · exact False.elim (gate_cut g.1 h u.1)
  left
  rw [← old_exact]
  exact ⟨g,w,m,u⟩

end Endpoint
end Rails
end Unified
