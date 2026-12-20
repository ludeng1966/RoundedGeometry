import Unified.ExactRails

/-!
Two extra horizontal bands may be enlarged all the way to the left face
of the box. Even in the graph allowing every diagonal contact they cannot
change the original root decision. The exceptional vertical word will be
eliminated by a metric argument before this graph lemma is invoked.
-/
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


def edgeK (f : Formula) := scale f.n/2
def rootX (f : Formula) := -block f (exponent f.n)-(stationM f+mult f (exponent f.n)+1)
def port (b : Bool) : Port := if b then .high else .low
def tip (f : Formula) (b : Bool) : Site := if b then stop f else start f
def bandLo (f : Formula) (b : Bool) := Port.lo f f.n (port b)
def bandHi (f : Formula) (b : Bool) := Port.hi f f.n (port b)

theorem root_column (a : Anchor f k) : ((geom f).lay k).col f.n = rootX f := by
  rw [geom_col a,column,colM,root_index a]
  rfl

theorem tip_station (f : Formula) (b : Bool) :
    Station (geom f) f.n (port b) (tip f b) := by
  cases b
  · rw [show tip f false=start f by rfl,starting]; exact entry_ok _
  rw [show tip f true=stop f by rfl,stopping]; exact exit_ok _

theorem tip_valid (f : Formula) (b : Bool) : ValidPost f (.station f.n (port b)) :=
  (tip_station f b).2.1

theorem band_limits (f : Formula) (b : Bool) :
    0 ≤ bandLo f b ∧ bandLo f b + 8 ≤ bandHi f b ∧ bandHi f b ≤ H f :=
  station_size (tip_valid f b)

/-- All three ranks are bounded here, including the unused part of
the enlarged strip. No assumption of actual word acceptance is made. -/
def Cap (f : Formula) (b : Bool) (p : Site) :=
  Box f p ∧ p.x ≤ rootX f ∧ Band (bandLo f b) (bandHi f b) p.k p.z

def Deck (f : Formula) (p : Site) := Occupied (geom f) p ∨ ∃ b, Cap f b p

theorem Deck.box (a : Deck f p) : Box f p := by
  rcases a with h|⟨_,h⟩
  · exact occupied_box h
  exact h.1

theorem cap_contact (a : Cap f b p) (d : Cap f c q) (t : Touch p q) : b = c := by
  have h := band_meeting a.2.2 d.2.2 t.1 t.2.2
  cases b <;> cases c <;> simp [bandLo,bandHi,port,Port.lo,Port.hi,Wiring.t,H] at h ⊢ <;> omega

theorem nonnegative_slice {L : Layout f} {D : Stops} {r : Int}
    (a : Slice L D x r) (h : -1 ≤ r) : L.col f.n ≤ x := by
  have m := L.mono (j:=0) (k:=f.n) (by omega) (by omega)
  have z := L.bounds (j:=f.n) (by omega)
  rcases a with ⟨p,u⟩ | ⟨g,v,_⟩
  · cases p with
    | station i _ => exact Int.le_trans (L.mono u.1.1 (by omega)) u.2.1
    | back => have e : L.retL ≤ x := u.2.1; omega
    | clause c b =>
      cases b
      · exact Int.le_trans m u.2.1
      have e := u.2.2.2.2
      simp [high,row] at e; omega
  cases g with
  | wire j g =>
    have d := L.mono (j:=j+1) (k:=f.n) v.1.1 (by omega)
    have e : L.col (j+1)<x := v.2.1
    omega
  | lane c i =>
    have e := v.2.2.2
    simp [height,row] at e; omega
  | bottom => have e : L.nearR < x := v.2.1; have := L.near; omega
  | top => have e : L.col 0 < x := v.2.1; omega

theorem cap_station (a : Cap f b p) (s : Station (geom f) j v q)
    (t : Touch p q) : j = f.n ∧ v = port b := by
  have m := s.2.1.1
  have i : j = f.n := by
    by_cases n : j=f.n
    · exact n
    have g := (geom f).apart (j:=f.n) (i:=j) (by omega) (by omega) s.1 a.1.1
    rw [root_column a.1.1,← s.2.2.2.1] at g
    have u := a.2.1
    have w := t.2.1
    unfold Next at w; omega
  subst j
  refine ⟨rfl,?_⟩
  have h := band_meeting a.2.2 s.2.2.2.2 t.1 t.2.2
  have m := s.2.1
  cases b <;> cases v <;>
    simp [bandLo,bandHi,port,Port.lo,Port.hi,Wiring.t,H,ValidPost,f.outer] at h m ⊢ <;> omega


theorem post_tip (s : Station (geom f) f.n (port b) q) :
    Walk Touch (Occupied (geom f)) q (tip f b) :=
  (station_path s (tip_station f b)
    ((root_index s.1).trans (root_index (tip_station f b).1).symm)).mono
      (fun _ v => v) fun _ _ h => h.1

theorem cap_old (a : Cap f b p) (o : Occupied (geom f) q) (t : Touch p q) :
    Walk Touch (Occupied (geom f)) q (tip f b) := by
  rcases o with ⟨j,v,u⟩|u
  · obtain ⟨rfl,rfl⟩ := cap_station a u t
    exact post_tip u
  have band := lift_band t.1.flip u.2.1 a.2.2
  have lo := ((live_band u.2.1).mp band).1
  have base := (band_limits f b).1
  have adj := t.2.2
  unfold Next at adj
  have left := nonnegative_slice u.2.2 (by omega)
  rw [root_column u.1] at left
  have g : Station (geom f) f.n (port b) ⟨q.k,rootX f,p.z⟩ :=
    ⟨u.1,tip_valid _ _,u.2.1.support _,(root_column u.1).symm,band⟩
  refine (Walk.step u.inSet g.inSet ?_).join (post_tip g)
  have r := t.2.1
  have l := a.2.1
  simp only [Touch,Next] at r ⊢; omega

def Represents (f : Formula) (p v : Site) :=
  (Occupied (geom f) p ∧ v=p) ∨ ∃ b, Cap f b p ∧ v=tip f b

theorem representative (a : Deck f p) : ∃ v, Represents f p v := by
  rcases a with u|⟨b,u⟩
  · exact ⟨_,.inl ⟨u,rfl⟩⟩
  exact ⟨_,.inr ⟨b,u,rfl⟩⟩

theorem represents_touch {w r : Site} (a : Represents f p w) (d : Represents f q r)
    (t : Touch p q) : Walk Touch (Occupied (geom f)) w r := by
  rcases a with ⟨a,rfl⟩ | ⟨b,a,rfl⟩ <;> rcases d with ⟨d,rfl⟩ | ⟨c,d,rfl⟩
  · exact .step a d t
  · exact cap_old d a t.flip
  · exact (cap_old a d t).rev
  obtain rfl := cap_contact a d t
  exact .point (tip_station _ _).inSet

theorem retract_walk (w : Walk Touch (Deck f) p q) :
    ∀ {r s}, Represents f p r → Represents f q s → Walk Touch (Occupied (geom f)) r s := by
  induction w with
  | point => exact fun a b => represents_touch a b (Touch.self _)
  | step _ _ t => exact fun a b => represents_touch a b t
  | rev _ ih => exact fun a b => (ih b a).rev
  | join w _ ih jh =>
    obtain ⟨_,m⟩ := representative w.ends.2
    exact fun a b => (ih a m).join (jh m b)

theorem deck_truth (w : Walk Touch (Deck f) p q) (a : Cap f false p) (d : Cap f true q) :
    Truth f := by
  apply (rank_truth f touchTrack).mp
  rw [old_exact]
  exact retract_walk w (.inr ⟨false,a,rfl⟩) (.inr ⟨true,d,rfl⟩)


/-- The second rank from the left remains in the far spacer, with room
to spare. Only the old range of anchors enters this argument. -/
theorem far_second (a : Anchor f k) : farL f+1 ≤ ((geom f).lay k).farR := by
  change farL f+1 ≤ (layout f k).farR
  rw [layout_eq a,← (ends a).farTest]
  have := tick_size f; have := tick_mod f
  have := drift a
  have := scale_mod f.n
  rw [farRight,farL,farEnd,
    show -block f (exponent f.n)-2*ticks f+1 =
      -block f (exponent f.n)-(2*ticks f-1) by omega,
    sum_bin a _ (by omega) (by omega),upper_bin f _ (by omega) (by omega),scale_exp]
  have step := Int.mul_le_mul_of_nonneg_left
    (show (16:Int) ≤ scale f.n by omega) (show 0 ≤ (2*ticks f-1)-7*ticks f/4 by omega)
  simp only [Int.sub_mul] at step ⊢
  omega

theorem far_slice {L : Layout f} {D : Stops} {r : Int}
    (a : Slice L D L.farL r) (b : L.farL+1 ≤ L.farR) : Slice L D (L.farL+1) r := by
  have m := L.bounds (j:=0) (by omega)
  rcases a with ⟨p,u⟩|⟨g,v,_⟩
  · have lo := u.2.1
    cases p with
    | station i _ =>
      have w := L.bounds u.1.1
      change L.col i ≤ L.farL at lo
      omega
    | back =>
      change L.retL ≤ L.farL at lo
      omega
    | clause c a =>
      cases a
      · change L.col 0 ≤ L.farL at lo
        omega
      exact .inl ⟨.clause c true,u.1,show L.farL ≤ L.farL+1 by omega,b,u.2.2.2⟩
  have e := (v.1.ends L).1.1.width L
  have t : right L (bridgeLeft f g) < L.farL := v.2.1
  omega

theorem far_push (a : Occupied (geom f) p) (h : p.x ≤ farL f+1) :
    Occupied (geom f) ⟨p.k,farL f+1,p.z⟩ := by
  have lo := (occupied_box a).2.1
  have fa := (x_bounds a.anchor).1
  have fb := far_second a.anchor
  by_cases e : p.x=farL f+1
  · rwa [← e]
  have eq : p.x = ((geom f).lay p.k).farL := by omega
  rcases a with ⟨i,w,u⟩|s
  · have m := ((geom f).lay p.k).bounds u.2.1.1
    have x := u.2.2.2.1
    omega
  have sl := s.2.2
  rw [eq] at sl
  have nxt := far_slice sl (by omega)
  rw [fa] at nxt
  exact .inr ⟨s.1,s.2.1,nxt⟩

end Endpoint
end Rails
end Unified
