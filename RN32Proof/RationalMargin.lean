import RN32Proof.MarginSoundness
import RN32Proof.Segment

open Lean.Grind Std
namespace RN
set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
attribute [local instance] Semiring.natCast Ring.intCast

abbrev DenQ := {qDen : Nat // 0 < qDen}
def multQ (D : DenQ) : Int := D.val
def wallQ (D : DenQ) (k : Int) := multQ D * wall k
variable (D : DenQ)
variable {s : Stmt}
structure Scene (s : Stmt) where
  p : TickVector s
  b : TickVector s
  l : TickVector s
  h : TickVector s

def GoodBand (g : Seg) (l h : Int) :=
  -top ≤ g.a ∧ g.a ≤ g.b ∧ g.b ≤ top ∧ wall2 (g.a-1) < 2*l ∧ 2*h < wall2 g.b
instance decBandQ (g : Seg) (l h : Int) : Decidable (GoodBand g l h) := by
  unfold GoodBand; infer_instance

theorem band_ok {g : Seg} {l h : Int} (ok : GoodBand g l h) :
    g.a ≤ plus l ∧ plus h ≤ g.b := by
  obtain ⟨a,b,c,d,e⟩ := ok
  have x := (plus_spec l).2.2 (g.a-1) (by omega) (by omega)
  have y := (plus_spec h).2.2 g.b (by omega) (by omega)
  omega

def Tube (c : Scene s) (n : Int) (x y : TickVector s) (seg : Nat → Seg) :=
  ∀ i : Fin (Dim s),
    c.l i ≤ min (x i) (y i)-n ∧ max (x i) (y i)+n ≤ c.h i ∧
    wallQ D ((seg i.val).a-1) ≤ min (x i) (y i)-n ∧ max (x i) (y i)+n ≤ wallQ D (seg i.val).b
instance decTubeQ (c : Scene s) (n : Int) (x y : TickVector s) (seg : Nat → Seg) :
    Decidable (Tube D c n x y seg) := by unfold Tube; infer_instance

variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
def valQ (D : DenQ) (a : Int) : K := dyadicD a / ((multQ D : Int) : K)
def lift (v : TickVector s) : VecD K (Dim s) := fun i => valQ D (v i)
def RegionQ (c : Scene s) (y : VecD K (Dim s)) :=
  (∀ i, valQ D (c.l i) ≤ y i ∧ y i ≤ valQ D (c.h i)) ∧
    ∃ hd : 0 < Dim s, ∃ u, RankedD dyadicD y u ∧ GuardD s hd u
theorem val_order : EmbedD (valQ (K:=K) D) := by
  intro a b lt
  have := dyadic_orderD (K:=K) a b lt
  have nz := OrderedRing.pos_intCast_of_pos (R:=K) (multQ D) (by unfold multQ;have := D.property;omega)
  unfold valQ;rw [Field.div_eq_mul_inv,Field.div_eq_mul_inv]
  exact (Field.IsOrdered.mul_lt_mul_iff_of_pos_right (Field.IsOrdered.inv_pos_iff.mpr nz)).mpr this

section
omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
theorem vadd (a b : Int) : valQ (K:=K) D (a+b) = valQ D a + valQ D b := by
  unfold valQ;rw [addMargin];grind
theorem vsub (a b : Int) : valQ (K:=K) D (a-b) = valQ D a - valQ D b := by
  unfold valQ;rw [subMargin];grind
theorem vzero : valQ (K:=K) D 0 = 0 := by
  rw [valQ,zeroMargin];grind
end


theorem vscale (a : Int) : valQ (K:=K) D (multQ D*a) = dyadicD a := by
  have nz := OrderedRing.pos_intCast_of_pos (R:=K) (multQ D) (by unfold multQ;have := D.property;omega)
  unfold valQ dyadicD;rw [Ring.intCast_mul];grind
theorem vw (i : Int) : valQ (K:=K) D (wallQ D i) = dyadicD (wall i) := vscale D _

theorem centre (i : Int) : AtRankD (wallAxisD (dyadicD (K:=K))) i (wallAxisD dyadicD (2*i)) := by
  have a := axis_orderD (dyadic_orderD (K:=K)) (2*i-1) (2*i) (by omega)
  have b := axis_orderD (dyadic_orderD (K:=K)) (2*i) (2*i+1) (by omega)
  unfold AtRankD InAxis; dsimp only;grind

theorem interior_rank {l h : Int} {x : K}
    (lo : dyadicD (wall (l-1)) < x) (hi : x < dyadicD (wall h)) :
    ∃ i, AtRankD (wallAxisD dyadicD) i x ∧ l ≤ i ∧ i ≤ h := by
  have a := axis_orderD (dyadic_orderD (K:=K)) (2*(l-1)) (2*(l-1)+1) (by omega)
  have b := axis_orderD (dyadic_orderD (K:=K)) (2*h+1) (2*(h+1)) (by omega)
  unfold wallAxisD at a b
  rw [mesh_wallD] at a b
  obtain ⟨j,r⟩ := rank_existsD (axis_orderD dyadic_orderD) (centre (l-1)) (centre (h+1))
    (z:=x) (by unfold wallAxisD;grind) (by unfold wallAxisD;grind)
  exact ⟨j,r,aboveMargin r lo,belowMargin r (by grind) (by grind)⟩

theorem tube_ok {c : Scene s} {n : Int} {x y : TickVector s} {seg : Nat → Seg}
    (ok : Tube D c n x y seg) {e t : K} (le : e < valQ D n) (a : 0 ≤ t) (b : t ≤ 1)
    {v : VecD K (Dim s)} (ball : ClosedBallD (affineD (lift D x) (lift D y) t) e v) :
    (∀ i, valQ D (c.l i) ≤ v i ∧ v i ≤ valQ D (c.h i)) ∧
    ∃ u, RankedD dyadicD v u ∧ ∀ i, (seg i.val).a ≤ u i ∧ u i ≤ (seg i.val).b := by
  have on (i : Fin (Dim s)) : (valQ D (c.l i) ≤ v i ∧ v i ≤ valQ D (c.h i)) ∧
      ∃ r, AtRankD (wallAxisD dyadicD) r (v i) ∧ (seg i.val).a ≤ r ∧ r ≤ (seg i.val).b := by
    obtain ⟨l,h,p,q⟩ := ok i
    have step (j k : Int) (jl : j ≤ min (x i) (y i)-n) (hk : max (x i) (y i)+n ≤ k) :
        valQ D j < v i ∧ v i < valQ D k := by
      have r := (emb_leD (val_order (K:=K) D) _ _).mpr (show j ≤ x i-n by omega)
      have u := (emb_leD (val_order (K:=K) D) _ _).mpr (show j ≤ y i-n by omega)
      have f := (emb_leD (val_order (K:=K) D) _ _).mpr (show x i+n ≤ k by omega)
      have g := (emb_leD (val_order (K:=K) D) _ _).mpr (show y i+n ≤ k by omega)
      rw [vsub] at r u
      rw [vadd] at f g
      have z := between_lineD (valQ D (x i)) (valQ D (y i)) t a b
      have w := ball i
      unfold BetweenD at z
      simp only [affineD,lift] at w;grind
    have inside := step _ _ l h
    have edges := step _ _ p q
    rw [vw,vw] at edges
    exact ⟨by grind,interior_rank edges.1 edges.2⟩
  exact ⟨fun i => (on i).1,fun i => Classical.choose (on i).2,
    fun i => (Classical.choose_spec (on i).2).1,fun i => (Classical.choose_spec (on i).2).2⟩


theorem strip {pitch : Int} {g : Seg} {d : Int} (ok : GoodBand g (pitch*d) (pitch*(d+1)))
    (le : pitch*d*scale ≤ pitch*(d+1)*scale) :
    stripMargin true g pitch d (d+1) 0 (pitch*d*scale) (pitch*(d+1)*scale) := by
  have a := band_ok ok
  exact ⟨a.1,a.2,.inr ⟨rfl,by omega⟩,.inr ⟨rfl,by omega⟩⟩

theorem relative {e t : K} {n l h : Int} {x y : TickVector s} {i z : Fin (Dim s)}
    {v : VecD K (Dim s)} (ball : ClosedBallD (affineD (lift D x) (lift D y) t) e v)
    (le : e < valQ D n) (a : 0 ≤ t) (b : t ≤ 1)
    (start : multQ D *l ≤ x i + x z-n-n ∧ x i + x z+n+n ≤ multQ D *h)
    (finish : multQ D *l ≤ y i + y z-n-n ∧ y i + y z+n+n ≤ multQ D *h) :
    dyadicD l < v i + v z ∧ v i + v z < dyadicD h := by
  have bounds (p : TickVector s) (hp : multQ D *l ≤ p i+p z-n-n ∧ p i+p z+n+n ≤ multQ D *h) :
      dyadicD l ≤ valQ (K:=K) D (p i)+valQ D (p z)-valQ D n-valQ D n ∧
      valQ (K:=K) D (p i)+valQ D (p z)+valQ D n+valQ D n ≤ dyadicD h := by
    have u := (emb_leD (val_order (K:=K) D) _ _).mpr hp.1
    have w := (emb_leD (val_order (K:=K) D) _ _).mpr hp.2
    rw [vscale,vsub,vsub,vadd] at u
    rw [vscale,vadd,vadd,vadd] at w
    exact ⟨u,w⟩
  have m := bounds x start
  have r := bounds y finish
  have v1 := ball i; have v2 := ball z
  simp only [affineD,lift] at v1 v2
  have f := between_lineD (valQ D (x i)+valQ D (x z)) (valQ D (y i)+valQ D (y z)) t a b
  unfold BetweenD at f
  rw [show valQ (K:=K) D (y i)+valQ D (y z)-(valQ D (x i)+valQ D (x z)) =
    (valQ D (y i)-valQ D (x i))+(valQ D (y z)-valQ D (x z)) by grind,Semiring.left_distrib] at f
  grind


variable {d : Nat}
def linearSumD (c : Fin d → Int) (x : VecD K d) : List (Fin d) → K
  | [] => 0
  | i::is => (c i : K)*x i + linearSumD c x is
def linearD (c : Fin d → Int) (x : VecD K d) := linearSumD c x (List.finRange d)
omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem affine_linearD (c : Fin d → Int) (x y : VecD K d) (t : K) :
    linearD c (affineD x y t) = linearD c x + t*(linearD c y-linearD c x) := by
  unfold linearD
  induction List.finRange d with
  | nil => simp only [linearSumD];grind
  | cons i is ih => simp only [linearSumD,ih,affineD];grind
theorem linear_crossingD (complete : CompleteD K) {S : VecD K d → Prop} {p v}
    (h : PolyD S p v) (c : Fin d → Int) (β : K)
    (sep : (linearD c p < β ∧ β < linearD c v) ∨ (linearD c v < β ∧ β < linearD c p)) :
    ∃ z, S z ∧ linearD c z = β := by
  let f := fun x : VecD K d => fun i : Fin 2 => if i.val = 0 then linearD c x else (0 : K)
  have mapPath {x y} (path : PolyD S x y) :
      PolyD (fun w => ∃ z, S z ∧ f z = w) (f x) (f y) := by
    induction path with
    | rev _ ih => exact ih.rev
    | join _ _ a b => exact a.join b
    | @leg a b g =>
      apply PolyD.leg
      intro t l u
      refine ⟨_,g t l u,?_⟩
      funext i
      simp only [f,affine_linearD,affineD]
      split <;> grind
  obtain ⟨_,⟨z,hz,rfl⟩,eq⟩ := crossingMargin complete (mapPath h) 0 1 β 0 (by
    change (linearD c p - 0 < β-0 ∧ β-0 < linearD c v - 0) ∨
      (linearD c v - 0 < β-0 ∧ β-0 < linearD c p - 0)
    grind)
  change linearD c z - 0 = β-0 at eq
  exact ⟨z,hz,by grind⟩

structure QLeg (s : Stmt) where
  y : TickVector s
  span : Nat → Seg
  word : Nat
  pitch : Int
  offset : TickVector s
  mode : String

def legQ (c : Scene s) (n : Int) (x : TickVector s) (a : QLeg s) :=
  if hd : 0 < Dim s then
    let z : Fin (Dim s) := ⟨0,hd⟩
    decide (Tube D c n x a.y a.span) &&
    (if a.mode == "qwalk" then coverMargin s (fun i => (a.span i.val).a) (fun i => (a.span i.val).b)
    else decide (a.word < s.words.size ∧ ∀ i : Fin (Dim s), i.val ≠ 0 →
      let g := s.words[a.word]![i.val-1]!
      if a.mode == "qband" then
        GoodBand g (q (a.span i.val).a + q (a.span 0).a) (q (a.span i.val).b + q (a.span 0).b)
      else
        let l := a.pitch*a.offset i
        let h := a.pitch*(a.offset i+1)
        let ok := fun p : TickVector s => multQ D*(l*scale) ≤ p i+p z-n-n ∧ p i+p z+n+n ≤ multQ D*(h*scale)
        0 < a.pitch ∧ pitchMargin (a.span i.val) a.pitch ∧ pitchMargin (a.span 0) a.pitch ∧
        GoodBand g l h ∧ l*scale ≤ h*scale ∧ ok x ∧ ok a.y))
  else false

theorem legQ_sound {c : Scene s} {n : Int} {x : TickVector s} {a : QLeg s}
    (ok : legQ D c n x a) {e : K} (le : e < valQ D n) :
    ErodedPathD (RegionQ D c) (lift D x) (lift D a.y) e := by
  unfold legQ at ok
  split at ok
  · rename_i hd
    dsimp only at ok
    obtain ⟨tube,rest⟩ := Bool.and_eq_true_iff.mp ok
    apply PolyD.leg
    intro t l r v ball
    obtain ⟨clip,u,ru,b⟩ := tube_ok D (of_decide_eq_true tube) le l r ball
    refine ⟨clip,hd,u,ru,?_⟩
    split at rest
    · rw [cover_eq_enum] at rest
      unfold enumCoverMargin at rest
      rw [dite_eq_left hd] at rest
      obtain ⟨w,m,g⟩ := List.any_eq_true.mp (enumOKMargin rest b (by simp))
      exact ⟨w,List.mem_range.mp m,of_decide_eq_true g⟩
    · obtain ⟨hw,g⟩ := _root_.of_decide_eq_true rest
      refine ⟨a.word,hw,?_⟩
      intro i hi
      let z : Fin (Dim s) := ⟨0,hd⟩
      have h := g i hi
      split at h
      · have m := band_ok h
        simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨Int.le_trans m.1 (monoMargin (b i).1 (b z).1),Int.le_trans (monoMargin (b i).2 (b z).2) m.2⟩
      · obtain ⟨pos,pi,pz,edge,bound,start,stop⟩ := h
        have mem (j : Fin (Dim s)) : (a.span j.val).has (u j) := by
          simpa only [Seg.has,Bool.and_eq_true,decide_eq_true_eq] using b j
        have rel := relative D (i:=i) (z:=z) ball le l r start stop
        apply stripOKMargin (strip edge bound) pos pi pz (mem i) (mem z) (ru i) (ru z)
        · rw [Int.min_eq_left bound,Int.sub_zero,Int.sub_zero]
          exact ⟨by have := rel.1;grind,fun _ => rel.1⟩
        · rw [Int.max_eq_right bound,Int.add_zero,Int.add_zero]
          exact ⟨by have := rel.2;grind,fun _ => rel.2⟩
  · contradiction

def chainQ (c : Scene s) (n : Int) (x : TickVector s) : List (QLeg s) → Bool
  | [] => false
  | a::as => legQ D c n x a && (if as.isEmpty then decide (∀ i, a.y i = c.b i) else chainQ c n a.y as)
theorem chainQ_sound {c : Scene s} {n : Int} {x : TickVector s} {as : List (QLeg s)}
    (ok : chainQ D c n x as) {e : K} (le : e < valQ D n) :
    ErodedPathD (RegionQ D c) (lift D x) (lift D c.b) e := by
  induction as generalizing x with
  | nil => simp [chainQ] at ok
  | cons a as ih =>
    rw [chainQ,Bool.and_eq_true] at ok
    have h := legQ_sound D ok.1 le
    have t := ok.2
    split at t
    · rw [funext (of_decide_eq_true t)] at h;exact h
    · exact h.join (ih t)

def hitsQ (l u n k : Int) (o : Bool) :=
  decide (wallQ D (k-1) < wallQ D k ∧
    (wallQ D (k-1) < l+n ∨ (wallQ D (k-1) = l+n ∧ (o = true ∨ k%2 = 0))) ∧
    (u-n < wallQ D k ∨ (u-n = wallQ D k ∧ (o = true ∨ k%2 = 0))))
theorem hitsQ_sound {l u n k : Int} {o : Bool} {x r : K} (h : hitsQ D l u n k o)
    (th : thresholdMargin o (valQ D n) r) (pos : 0 ≤ r) (lo : valQ D l ≤ x) (hi : x ≤ valQ D u) :
    ∃ y, (x-r ≤ y ∧ y ≤ x+r) ∧ AtRankD (wallAxisD dyadicD) k y := by
  obtain ⟨a,b,c⟩ := _root_.of_decide_eq_true h
  have A := (emb_ltD (val_order (K:=K) D) _ _).mpr a
  rw [vw,vw] at A
  have B : dyadicD (wall (k-1)) < x+r ∨ (dyadicD (wall (k-1)) = x+r ∧ k%2 = 0) := by
    have := (emb_leD (val_order (K:=K) D) (wallQ D (k-1)) (l+n)).mpr (by omega)
    have t : valQ (K:=K) D (wallQ D (k-1)) = valQ D (l+n) → o = true ∨ k%2 = 0 :=
      fun e => by have := (emb_eqD (val_order D) _ _).mp e; grind
    rw [vw,vadd] at this t
    unfold thresholdMargin at th;grind
  have C : x-r < dyadicD (wall k) ∨ (x-r = dyadicD (wall k) ∧ k%2 = 0) := by
    have := (emb_leD (val_order (K:=K) D) (u-n) (wallQ D k)).mpr (by omega)
    have t : valQ (K:=K) D (u-n) = valQ D (wallQ D k) → o = true ∨ k%2 = 0 :=
      fun e => by have := (emb_eqD (val_order D) _ _).mp e; grind
    rw [vw,vsub] at this t
    unfold thresholdMargin at th;grind
  simp only [AtRankD,InAxis,wallAxisD,mesh_predD,mesh_wallD]
  let mid : K := (dyadicD (wall (k-1))+dyadicD (wall k))/2
  by_cases l : mid < x-r
  · exact ⟨x-r,by unfold mid at l; grind⟩
  by_cases u : x+r < mid
  · exact ⟨x+r,by unfold mid at u; grind⟩
  exact ⟨mid,by unfold mid at *; grind⟩

def badBoxQ (s : Stmt) (n : Int) (o : Bool) (l u k : TickVector s) :=
  if hd : 0 < Dim s then
    decide (∀ i, hitsQ D (l i) (u i) n (k i) o = true) && !guardMargin s ⟨0,hd⟩ k
  else false
def insideQ (l u : TickVector s) (x : VecD K (Dim s)) :=
  ∀ i, valQ D (l i) ≤ x i ∧ x i ≤ valQ D (u i)
theorem badBoxQ_sound {c : Scene s} {l u k : TickVector s} {n : Int} {o : Bool} {r : K} {x}
    (ok : badBoxQ D s n o l u k) (th : thresholdMargin o (valQ D n) r) (pos : 0 ≤ r)
    (box : insideQ D l u x) : ¬ SafeMargin (RegionQ D c) r x := by
  intro safe
  unfold badBoxQ at ok
  split at ok
  · rename_i hd
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    have t (i) := hitsQ_sound D (of_decide_eq_true a i) th pos (box i).1 (box i).2
    let y := fun i => Classical.choose (t i)
    have h (i) := Classical.choose_spec (t i)
    obtain ⟨_,_,v,rv,g⟩ := safe y (fun i => (h i).1)
    have eq : v = k := by
      funext i
      exact Int.le_antisymm (rank_orderD (axis_orderD dyadic_orderD) (rv i) (h i).2 (by grind))
        (rank_orderD (axis_orderD dyadic_orderD) (h i).2 (rv i) (by grind))
    subst v
    obtain ⟨w,hw,m⟩ := g
    have yes : guardMargin s ⟨0,hd⟩ k := List.any_eq_true.mpr
      ⟨w,List.mem_range.mpr hw,decide_eq_true m⟩
    simp [yes] at b
  · contradiction

def boundQ (c l u : Fin d → Int) : List (Fin d) → Int
  | [] => 0
  | i::is => (if 0 ≤ c i then c i * u i else c i * l i) + boundQ c l u is
def dotQ (c x : Fin d → Int) := boundQ c x x (List.finRange d)
theorem vmulQ (a b : Int) : valQ (K:=K) D (a*b) = (a : K)*valQ D b := by
  unfold valQ dyadicD;rw [Ring.intCast_mul];grind
theorem boundsQ {l u : TickVector s} {x : VecD K (Dim s)} (box : insideQ D l u x)
    (c : TickVector s) (is : List (Fin (Dim s))) :
    valQ D (boundQ c u l is) ≤ linearSumD c x is ∧ linearSumD c x is ≤ valQ D (boundQ c l u is) := by
  induction is with
  | nil => simp only [boundQ,linearSumD,vzero];grind
  | cons i is ih =>
    simp only [boundQ,linearSumD,vadd]
    obtain ⟨a,b⟩ := box i
    split
    · rename_i h
      have p : 0 ≤ (c i : K) := by
        by_cases e : c i = 0
        · rw [e];grind
        have := OrderedRing.pos_intCast_of_pos (R:=K) (c i) (by omega);grind
      have := OrderedRing.mul_nonneg p (show 0 ≤ x i-valQ D (l i) by grind)
      have := OrderedRing.mul_nonneg p (show 0 ≤ valQ D (u i)-x i by grind)
      rw [vmulQ,vmulQ];grind
    · have p := OrderedRing.pos_intCast_of_pos (R:=K) (-(c i)) (by omega)
      rw [Ring.intCast_neg] at p
      have := OrderedRing.mul_nonneg (show 0 ≤ -(c i : K) by grind) (show 0 ≤ x i-valQ D (l i) by grind)
      have := OrderedRing.mul_nonneg (show 0 ≤ -(c i : K) by grind) (show 0 ≤ valQ D (u i)-x i by grind)
      rw [vmulQ,vmulQ];grind

inductive BarrierTree (s : Stmt) where
  | lowLeaf
  | above
  | bad (k : TickVector s)
  | split (axis : Fin (Dim s)) (mid : Int) (left right : BarrierTree s)
def updateQ (x : TickVector s) (i : Fin (Dim s)) (m : Int) : TickVector s := fun j => if j = i then m else x j
-- Both children include the split plane. A bad leaf uses the same rank
-- tuple throughout its box, with a possibly different hit point per centre.
def checkBarrierTree (n : Int) (o : Bool) (c : TickVector s) (β : Int) (l u : TickVector s) : BarrierTree s → Bool
  | .lowLeaf => decide (boundQ c l u (List.finRange _) < β)
  | .above => decide (β < boundQ c u l (List.finRange _))
  | .bad k => badBoxQ D s n o l u k
  | .split i m a b => decide (l i ≤ m ∧ m ≤ u i) &&
      checkBarrierTree n o c β l (updateQ u i m) a && checkBarrierTree n o c β (updateQ l i m) u b
theorem treeQ_sound {n β : Int} {o : Bool} {c l u : TickVector s} {t : BarrierTree s}
    {r : K} {x} {g : Scene s} (ok : checkBarrierTree D n o c β l u t)
    (th : thresholdMargin o (valQ D n) r) (pos : 0 ≤ r) (box : insideQ D l u x)
    (eq : linearD c x = valQ D β) : ¬ SafeMargin (RegionQ D g) r x := by
  unfold linearD at eq
  induction t generalizing l u with
  | lowLeaf =>
    rw [checkBarrierTree] at ok
    have h := val_order (K:=K) D _ _ (of_decide_eq_true ok)
    have := (boundsQ D box c (List.finRange _)).2;grind
  | above =>
    rw [checkBarrierTree] at ok
    have h := val_order (K:=K) D _ _ (of_decide_eq_true ok)
    have := (boundsQ D box c (List.finRange _)).1;grind
  | bad k => exact badBoxQ_sound D ok th pos box
  | split i m a b ha hb =>
    rw [checkBarrierTree,Bool.and_eq_true,Bool.and_eq_true] at ok
    by_cases h : x i ≤ valQ D m
    · apply ha ok.1.2
      intro j;have := box j;unfold updateQ;split <;> grind
    · apply hb ok.2
      intro j;have := box j;unfold updateQ;split <;> grind

def separatesQ (g : Scene s) (c : TickVector s) (β : Int) :=
  decide ((dotQ c g.p < β ∧ β < dotQ c g.b) ∨ (dotQ c g.b < β ∧ β < dotQ c g.p))
def ReachQ (g : Scene s) (r : K) := ErodedPathD (RegionQ D g) (lift D g.p) (lift D g.b) r
theorem oblique_barrier_sound (complete : CompleteD K) {n β : Int} {o : Bool} {c : TickVector s}
    {t : BarrierTree s} {g : Scene s} {r : K} (sep : separatesQ g c β)
    (ok : checkBarrierTree D n o c β g.l g.h t) (th : thresholdMargin o (valQ D n) r) (pos : 0 ≤ r) :
    ¬ ReachQ D g r := by
  intro path
  have eval (x : TickVector s) : linearD c (lift (K:=K) D x) = valQ D (dotQ c x) := by
    have h := boundsQ D (l:=x) (u:=x) (x:=lift (K:=K) D x) (fun i => by unfold lift;grind) c (List.finRange _)
    unfold linearD dotQ;grind
  obtain ⟨z,safe,eq⟩ := linear_crossingD complete path c (valQ D β) (by
    rw [eval,eval]
    simp only [emb_ltD (val_order D)]
    exact of_decide_eq_true sep)
  exact treeQ_sound D ok th pos (safe z (fun i => by grind)).1 eq safe

def splitQ (t : String) := (t.splitToList Char.isWhitespace).filter (· != "")
def numbersQ (t : String) := (t.splitOn ",").mapM String.toInt?
def vectorQ (s : Stmt) (t : String) : Option (TickVector s) := do
  let v ← numbersQ t
  guard (v.length == Dim s)
  let a := v.toArray
  return fun i => a[i.val]!
def readLegQ (g : Scene s) (t : String) : Option (QLeg s) := do
  let [mode,w,p,y,l,u,a] := t.splitOn ":" | none
  guard (["qband","qtube","qwalk"].contains mode)
  let lo := (← numbersQ l).toArray
  let hi := (← numbersQ u).toArray
  guard (lo.size == Dim s && hi.size == Dim s)
  let b ← if y == "end" then some g.b else vectorQ s y
  return ⟨b,fun i => ⟨lo[i]!,hi[i]!⟩,← w.toNat?,← p.toInt?,← vectorQ s a,mode⟩
def positiveQ (g : Scene s) (n : Int) (t : String) :=
  match (t.splitOn "|").mapM (readLegQ g) with
  | some as => chainQ D g n g.p as
  | none => false
theorem positiveQ_sound {g : Scene s} {n : Int} {t : String} {r : K}
    (ok : positiveQ D g n t) (h : r < valQ D n) : ReachQ D g r := by
  unfold positiveQ at ok
  split at ok
  · exact chainQ_sound D ok h
  · contradiction

def treeStepQ (s : Stmt) (stack : List (BarrierTree s)) (t : String) : Option (List (BarrierTree s)) := do
  match t.splitOn ":" with
  | ["below"] => return .lowLeaf :: stack
  | ["above"] => return .above :: stack
  | ["bad",v] => return .bad (← vectorQ s v) :: stack
  | ["split",i,m] =>
    let b::a::rest := stack | none
    let j ← i.toNat?
    if h : j < Dim s then return .split ⟨j,h⟩ (← m.toInt?) a b :: rest
    else none
  | _ => none
def readTreeQ (s : Stmt) (t : String) : Option (BarrierTree s) := do
  let [a] ← (t.splitOn "|").foldlM (treeStepQ s) [] | none
  return a
def edgeQ (g : Scene s) (n : Int) (o : Bool) (i : Fin (Dim s)) :=
  decide (g.h i < g.p i+n ∨ (g.h i = g.p i+n ∧ o = true) ∨
          g.p i-n < g.l i ∨ (g.p i-n = g.l i ∧ o = true))
def cutQ (scene : Scene s) (n : Int) (strict : Bool) (i j : Fin (Dim s)) (a b l m u v : Int) :=
  let p := scene.p
  let t := scene.b
  decide (i.val = 0 ∧ j.val ≠ 0 ∧
    ((p i-p j < a-b ∧ a-b < t i-t j) ∨ (t i-t j < a-b ∧ a-b < p i-p j)) ∧
    a-n ≤ wallQ D l ∧ b-n ≤ wallQ D m ∧
    (strict = false → (a-n = wallQ D l → l%2 = 0) ∧ (b-n = wallQ D m → m%2 = 0)) ∧
    wallQ D (u-1) ≤ a+n ∧ wallQ D (v-1) ≤ b+n) &&
  (List.range s.words.size).all fun w =>
    let g := s.words[w]![j.val-1]!
    decide (sumMargin m l < g.a ∧ g.b < sumMargin v u)
theorem cutQ_sound {scene : Scene s} {r : K} (complete : CompleteD K) {n a b l m u w : Int} {o : Bool} {i j : Fin (Dim s)}
    (ok : cutQ D scene n o i j a b l m u w) (th : thresholdMargin o (valQ D n) r) (pos : 0 ≤ r) :
    ¬ ReachQ D scene r := by
  obtain ⟨c,g⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hi,hj,sep,lo,lp,tie,up,uq⟩ := _root_.of_decide_eq_true c
  intro path
  obtain ⟨z,hz,eq⟩ := crossingMargin complete path i j (valQ D a) (valQ D b) (by
    simp only [lift,← vsub,emb_ltD (val_order D)]
    exact sep)
  have low := (emb_leD (val_order (K:=K) D) _ _).mpr lo
  have low' := (emb_leD (val_order (K:=K) D) _ _).mpr lp
  have high := (emb_leD (val_order (K:=K) D) _ _).mpr up
  have high' := (emb_leD (val_order (K:=K) D) _ _).mpr uq
  rw [vsub,vw] at low low'
  rw [vadd,vw] at high high'
  obtain ⟨le,lt⟩ := th
  have reject (y : VecD K (Dim s)) (hy : ClosedBallD z r y)
      (bad : ∀ x, RankedD dyadicD y x → (x i ≤ l ∧ x j ≤ m) ∨ (u ≤ x i ∧ w ≤ x j)) : False := by
    obtain ⟨_,hd,x,rx,k,hk,h⟩ := hz y hy
    have mem := h j hj
    rw [show (⟨0,hd⟩ : Fin (Dim s)) = i by exact Fin.ext hi.symm] at mem
    have out := _root_.of_decide_eq_true (List.all_eq_true.mp g k (List.mem_range.mpr hk))
    simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq] at mem
    change _ ≤ sumMargin (x j) (x i) ∧ sumMargin (x j) (x i) ≤ _ at mem
    rcases bad x rx with t|t
    · have := monoMargin t.2 t.1; omega
    · have := monoMargin t.2 t.1; omega
  by_cases side : z i ≤ valQ D a
  · apply reject (fun k => z k-r) (fun k => by dsimp;grind)
    intro x rx
    left
    constructor
    · apply belowMargin (rx i) (by dsimp;grind)
      intro e
      apply (tie (by dsimp at e;grind)).1
      apply (emb_eqD (val_order (K:=K) D) _ _).mp
      rw [vsub,vw];dsimp at e;grind
    · apply belowMargin (rx j) (by dsimp;grind)
      intro e
      apply (tie (by dsimp at e;grind)).2
      apply (emb_eqD (val_order (K:=K) D) _ _).mp
      rw [vsub,vw];dsimp at e;grind
  · apply reject (fun k => z k+r) (fun k => by dsimp;grind)
    intro x rx
    exact .inr ⟨aboveMargin (rx i) (by dsimp;grind),aboveMargin (rx j) (by dsimp;grind)⟩


def pointQ (g : Scene s) (n : Int) (y k : TickVector s) :=
  decide (∀ i, g.b i-n ≤ y i ∧ y i ≤ g.b i+n) && badBoxQ D s 0 false y y k
theorem pointQ_sound {g : Scene s} {n : Int} {y k : TickVector s} {r : K}
    (ok : pointQ D g n y k) (le : valQ D n ≤ r) : ¬ ReachQ D g r := by
  intro path
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  have h := _root_.of_decide_eq_true a
  apply badBoxQ_sound D (c:=g) (x:=lift D y) (r:=(0:K)) b ⟨by rw [vzero];grind,by simp⟩ (by grind)
    (fun i => by unfold lift;grind)
  intro z hz
  apply (endsMargin path).2
  intro i
  have l := (emb_leD (val_order (K:=K) D) _ _).mpr (h i).1
  have u := (emb_leD (val_order (K:=K) D) _ _).mpr (h i).2
  rw [vsub] at l;rw [vadd] at u
  have t := hz i;unfold lift at t ⊢;grind
def negativeQ (g : Scene s) (n : Int) (o : Bool) (t : String) :=
  match t.splitOn "@" with
  | ["miss",v] =>
    match vectorQ s v with
    | some k => badBoxQ D s n o g.p g.p k || badBoxQ D s n o g.b g.b k
    | _ => false
  | ["point",p,v] =>
    match vectorQ s p,vectorQ s v with
    | some y,some k => pointQ D g n y k
    | _,_ => false
  | ["cut",row] =>
    match numbersQ row with
    | some [j,a,b,l,m,u,w] =>
      if h : 0 < j.toNat ∧ j.toNat < Dim s then cutQ D g n o ⟨0,by omega⟩ ⟨j.toNat,h.2⟩ a b l m u w
      else false
    | _ => false
  | ["edge",a] =>
    match a.toNat? with
    | some i => if h : i < Dim s then edgeQ g n o ⟨i,h⟩ else false
    | _ => false
  | ["hcut",v,b,tree] =>
    match vectorQ s v,b.toInt?,readTreeQ s tree with
    | some c,some β,some a => separatesQ g c β && checkBarrierTree D n o c β g.l g.h a
    | _,_,_ => false
  | _ => false
theorem negativeQ_sound (complete : CompleteD K) {g : Scene s} {n : Int} {t : String} {o : Bool}
    {r : K} (ok : negativeQ D g n o t) (th : thresholdMargin o (valQ D n) r) (pos : 0 ≤ r) :
    ¬ ReachQ D g r := by
  intro path
  have ends := endsMargin path
  have miss (x k : TickVector s) (h : badBoxQ D s n o x x k) : ¬ SafeMargin (RegionQ D g) r (lift D x) :=
    badBoxQ_sound D h th pos (fun i => by unfold lift;grind)
  unfold negativeQ at ok
  split at ok
  · split at ok
    · rcases Bool.or_eq_true_iff.mp ok with a|a
      · exact miss _ _ a ends.1
      · exact miss _ _ a ends.2
    · contradiction
  · split at ok
    · exact pointQ_sound D ok th.1 path
    · contradiction
  · split at ok
    · split at ok
      · exact cutQ_sound D complete ok th pos path
      · contradiction
    · contradiction
  · split at ok
    · split at ok
      · rename_i i _ hi
        let j : Fin (Dim s) := ⟨i,hi⟩
        have up := (ends.1 (fun a => valQ D (g.p a)+r) (fun a => by unfold lift;grind)).1 j
        have lo := (ends.1 (fun a => valQ D (g.p a)-r) (fun a => by unfold lift;grind)).1 j
        have h : g.h j < g.p j+n ∨ (g.h j = g.p j+n ∧ o = true) ∨
          g.p j-n < g.l j ∨ (g.p j-n = g.l j ∧ o = true) := of_decide_eq_true ok
        have hu := (emb_leD (val_order (K:=K) D) (g.p j+n) (g.h j))
        have hl := (emb_leD (val_order (K:=K) D) (g.l j) (g.p j-n))
        rw [vadd] at hu
        rw [vsub] at hl
        unfold thresholdMargin at th
        rcases h with h|⟨h,e⟩|h|⟨h,e⟩
        · have := hu.mp (by grind);omega
        · have := congrArg (valQ (K:=K) D) h;rw [vadd] at this;grind
        · have := hl.mp (by grind);omega
        · have := congrArg (valQ (K:=K) D) h;rw [vsub] at this;grind
      · contradiction
    · contradiction
  · split at ok
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      exact oblique_barrier_sound D complete a b th pos path
    · contradiction
  · contradiction

def unitQ : Int := 2^1074
def fractionQ (t : String) : Option (Nat × Nat) := do
  match t.splitOn "/" with
  | [a] => return (← a.toNat?,1)
  | [a,b] => return (← a.toNat?,← b.toNat?)
  | _ => none
def readQ (t : String) : Option Int :=
  match fractionQ t with
  | some (num,den) =>
    let scaled := (num:Int) * multQ D * unitQ
    if 0 < den ∧ scaled % (den:Int) = 0 then some (scaled / (den:Int)) else none
  | none => none

theorem readQ_exact {t : String} {n : Int} (ok : readQ D t = some n) :
    ∃ a b, fractionQ t = some (a,b) ∧ 0 < b ∧
      valQ (K:=K) D n = ((a:Int) : K) / ((b:Int) : K) := by
  unfold readQ at ok
  split at ok
  · rename_i a b parsed
    dsimp only at ok
    split at ok
    · rename_i h
      injection ok with eq
      have div := Int.emod_add_mul_ediv ((a:Int)*multQ D*unitQ) (b:Int)
      rw [h.2,Int.zero_add,eq] at div
      have id : (b:Int)*n = multQ D*((a:Int)*unitQ) := by rw [div];grind
      have mapped := congrArg (valQ (K:=K) D) id
      rw [vmulQ,vscale,dyadicD,Ring.intCast_mul,unitQ,Ring.intCast_pow,Ring.intCast_ofNat] at mapped
      have pos := OrderedRing.pos_intCast_of_pos (R:=K) ((2:Int)^1074) (by decide)
      rw [Ring.intCast_pow,Ring.intCast_ofNat] at pos
      have nz := OrderedRing.pos_intCast_of_pos (R:=K) (b:Int) (by omega)
      exact ⟨a,b,parsed,h.1,by grind⟩
    · contradiction
  · contradiction

-- A closed cover can touch the clipping box or an owned wall exactly.
def closedLegQ (g : Scene s) (n : Int) (x : TickVector s) (a : QLeg s) :=
  decide (∀ i, let v := a.span i.val
               let l := min (x i) (a.y i)-n
               let h := max (x i) (a.y i)+n
               g.l i ≤ l ∧ h ≤ g.h i ∧ wallQ D (v.a-1) ≤ l ∧ h ≤ wallQ D v.b ∧
               (wallQ D (v.a-1) = l → v.a%2 = 0) ∧ (h = wallQ D v.b → v.b%2 = 0)) &&
  coverMargin s (fun i => (a.span i.val).a) (fun i => (a.span i.val).b)
theorem closedLeg_soundQ {g : Scene s} {n : Int} {x : TickVector s} {a : QLeg s}
    (ok : closedLegQ D g n x a) :
    ErodedPathD (RegionQ D g) (lift D x) (lift D a.y) (valQ (K:=K) D n) := by
  obtain ⟨valid,cover⟩ := Bool.and_eq_true_iff.mp ok
  apply PolyD.leg
  intro t ht hu y hy
  have axis (i : Fin (Dim s)) :
      (valQ D (g.l i) ≤ y i ∧ y i ≤ valQ D (g.h i)) ∧
      ∃ k, AtRankD (wallAxisD dyadicD) k (y i) ∧ (a.span i.val).a ≤ k ∧ k ≤ (a.span i.val).b := by
    let v := a.span i.val
    let l := min (x i) (a.y i)-n
    let h := max (x i) (a.y i)+n
    have bounds : valQ D l ≤ y i ∧ y i ≤ valQ D h := by
      have p := between_lineD (valQ (K:=K) D (x i)) (valQ D (a.y i)) t ht hu
      have m := hy i
      simp only [affineD,lift] at m
      unfold BetweenD at p
      unfold l h;rw [vsub,vadd]
      have := (emb_leD (val_order (K:=K) D) _ _).mpr (Int.min_le_left (x i) (a.y i))
      have := (emb_leD (val_order (K:=K) D) _ _).mpr (Int.min_le_right (x i) (a.y i))
      have := (emb_leD (val_order (K:=K) D) _ _).mpr (Int.le_max_left (x i) (a.y i))
      have := (emb_leD (val_order (K:=K) D) _ _).mpr (Int.le_max_right (x i) (a.y i))
      grind
    obtain ⟨l1,h1,l2,h2,e,f⟩ := _root_.of_decide_eq_true valid i
    have p := (emb_leD (val_order (K:=K) D) (g.l i) l).mpr l1
    have q := (emb_leD (val_order (K:=K) D) h (g.h i)).mpr h1
    refine ⟨by grind,?_⟩
    have r := (emb_leD (val_order (K:=K) D) (wallQ D (v.a-1)) l).mpr l2
    have u := (emb_leD (val_order (K:=K) D) h (wallQ D v.b)).mpr h2
    have tv : InAxis (wallAxisD dyadicD) v (y i) := by
      simp only [InAxis,wallAxisD,mesh_predD,mesh_wallD,← vw D]
      refine ⟨by grind,by grind,fun t => e ?_,fun t => f ?_⟩
      · exact (emb_eqD (val_order (K:=K) D) (wallQ D (v.a-1)) l).mp (by grind)
      · exact (emb_eqD (val_order (K:=K) D) h (wallQ D v.b)).mp (by grind)
    rw [vw] at r u
    have w := axis_orderD (dyadic_orderD (K:=K)) (2*(v.a-1)-1) (2*v.a-1) (by omega)
    have z := axis_orderD (dyadic_orderD (K:=K)) (2*v.b+1) (2*(v.b+1)+1) (by omega)
    simp only [wallAxisD,mesh_predD,mesh_wallD] at w z
    obtain ⟨k,rk,_⟩ := interior_rank (l:=v.a-1) (h:=v.b+1) (x:=y i) (by grind) (by grind)
    have := (rank_boxD (axis_orderD dyadic_orderD) rk _).mp tv
    exact ⟨k,rk,by simpa only [Seg.has,Bool.and_eq_true,decide_eq_true_eq] using this⟩
  rw [cover_eq_enum] at cover
  unfold enumCoverMargin at cover
  split at cover
  · rename_i hd
    let k := fun i => Classical.choose (axis i).2
    have spec (i) := Classical.choose_spec (axis i).2
    obtain ⟨j,p,v⟩ := List.any_eq_true.mp (enumOKMargin (u:=k) cover (fun i => (spec i).2) (by simp))
    exact ⟨fun i => (axis i).1,hd,k,fun i => (spec i).1,j,List.mem_range.mp p,of_decide_eq_true v⟩
  · contradiction

def exactLegQ (g : Scene s) (n : Int) (x : TickVector s) (a : QLeg s) :=
  if a.mode == "qwalk" then closedLegQ D g n x a else legQ D g (n+1) x a
theorem exactLeg_soundQ {g : Scene s} {n : Int} {x : TickVector s} {a : QLeg s}
    (ok : exactLegQ D g n x a) :
    ErodedPathD (RegionQ D g) (lift D x) (lift D a.y) (valQ (K:=K) D n) := by
  unfold exactLegQ at ok
  split at ok
  · exact closedLeg_soundQ D ok
  · exact legQ_sound D ok (val_order D _ _ (by omega))
def closedChainQ (c : Scene s) (n : Int) (x : TickVector s) : List (QLeg s) → Bool
  | [] => false
  | a::as => exactLegQ D c n x a && (if as.isEmpty then decide (∀ i, a.y i = c.b i) else closedChainQ c n a.y as)
theorem closedChainQ_sound {c : Scene s} {n : Int} {x : TickVector s} {as : List (QLeg s)}
    (ok : closedChainQ D c n x as) :
    ErodedPathD (RegionQ D c) (lift D x) (lift D c.b) (valQ (K:=K) D n) := by
  induction as generalizing x with
  | nil => simp [closedChainQ] at ok
  | cons a as ih =>
    rw [closedChainQ,Bool.and_eq_true] at ok
    have h := exactLeg_soundQ (K:=K) D ok.1
    have t := ok.2
    split at t
    · rw [funext (of_decide_eq_true t)] at h;exact h
    · exact h.join (ih t)


def exactPathQ (g : Scene s) (n : Int) (t : String) :=
  match (t.splitOn "|").mapM (readLegQ g) with
  | some as => closedChainQ D g n g.p as
  | none => false
theorem exactPath_soundQ {g : Scene s} {n : Int} {t : String} (ok : exactPathQ D g n t) :
    ReachQ D g (valQ (K:=K) D n) := by
  unfold exactPathQ at ok
  split at ok
  · exact closedChainQ_sound D ok
  · contradiction
def checkQ (g : Scene s) (n : Int) : List String → Bool
  | ["yes",p] => exactPathQ D g n p
  | ["wide",p] => positiveQ D g (n+1) p
  | ["no",b] => negativeQ D g n false b
  | ["upper",b] => negativeQ D g n true b
  | ["max",p,b] => exactPathQ D g n p && negativeQ D g n true b
  | ["open",p,b] => positiveQ D g n p && negativeQ D g n false b
  | ["bracket",t,p,b] => match readQ D t with
    | some m => decide (0 ≤ m ∧ m < n) && exactPathQ D g m p && negativeQ D g n false b
    | none => false
  | _ => false
def claimQ (g : Scene s) (e : K) : List String → Prop
  | ["yes",_] => ReachQ D g e
  | ["wide",_] => ∃ r, e < r ∧ ReachQ D g r
  | ["no",_] => ¬ ReachQ D g e
  | ["upper",_] => ∀ r, e < r → ¬ ReachQ D g r
  | ["max",_,_] => ReachQ D g e ∧ ∀ r, e < r → ¬ ReachQ D g r
  | ["open",_,_] => (¬ ReachQ D g e) ∧ ∀ r, r < e → ReachQ D g r
  | ["bracket",t,_,_] => ∃ m, readQ D t = some m ∧ valQ D m < e ∧ ReachQ D g (valQ (K:=K) D m) ∧ ¬ ReachQ D g e
  | _ => False
theorem checkQ_sound (complete : CompleteD K) {g : Scene s} {n : Int} {parts : List String}
    (hn : 0 ≤ n) (ok : checkQ D g n parts) : claimQ D g (valQ (K:=K) D n) parts := by
  have pos := (emb_leD (val_order (K:=K) D) _ _).mpr hn
  rw [vzero] at pos
  have succ (m : Int) := val_order (K:=K) D m (m+1) (by omega)
  have no (b) (h : negativeQ D g n false b) := negativeQ_sound D complete h
    (r:=valQ D n) ⟨by grind,by simp⟩ pos
  have cap (b) (h : negativeQ D g n true b) (r : K) (l : valQ D n < r) :=
    negativeQ_sound D complete h (r:=r) ⟨by grind,fun _ => l⟩ (by grind)
  unfold checkQ at ok
  split at ok
  · exact exactPath_soundQ D ok
  · have h := succ n
    exact ⟨(valQ D n+valQ D (n+1))/2,by grind,positiveQ_sound D ok (by grind)⟩
  · exact no _ ok
  · exact cap _ ok
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨exactPath_soundQ D a,cap _ b⟩
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨no _ b,fun _ h => positiveQ_sound D a h⟩
  · split at ok
    · rename_i m read
      rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨m,read,val_order D _ _ ok.1.1.2,exactPath_soundQ D ok.1.2,no _ ok.2⟩
    · contradiction
  · contradiction

structure InputQ where
  den : DenQ
  stmt : Stmt
  scene : Scene stmt

-- Enlarge the statement scale only by the missing denominator factor.
def scaleForQ (base : Nat) (eps : String) : Option DenQ := do
  let b ← match eps.splitOn "/" with
    | [_] => some 1
    | [_,v] => v.toNat?
    | _ => none
  let d := base * (b / Nat.gcd b (base * 2^1074))
  if h : 0 < d then return ⟨d,h⟩ else none

-- LAS100 translates each axis so its first pin is exactly the supplied
-- centimetre coordinate. The displacement and the box margins are preserved.
def binaryQ (file eps : String) (xs : Option (Array Int)) : Option InputQ := do
  let .ok s := parseAll statement file | none
  guard (s.pts.size == 2)
  let D ← scaleForQ (if xs.isSome then 100 else 1) eps
  let f := multQ D
  let shift ← match xs with
    | none => some (fun _ : Fin (Dim s) => (0:Int))
    | some a => do
      guard (a.size == Dim s)
      pure fun i => a[i.val]! * (f*unitQ/100) - f*pinMargin s 0 i
  return ⟨D,s,fun i => f*pinMargin s 0 i + shift i,fun i => f*pinMargin s 1 i + shift i,
    fun i => f*s.axes[i.val]!.lo + shift i,fun i => f*s.axes[i.val]!.hi + shift i⟩

def rationalQ (eps : String) (ts : List String) : Option InputQ := do
  let d::m::"2"::den::tail := ts | none
  let d ← d.toNat?
  let m ← m.toNat?
  let base ← den.toNat?
  guard (0 < base && 0 < d && 0 < m)
  let D ← scaleForQ base eps
  let a := (← tail.mapM String.toInt?).toArray
  let k := 2*d + 2*m*(d-1)
  guard (a.size == k+2*d)
  let f := multQ D * unitQ / (base:Int)
  let axes := Array.ofFn fun i : Fin d =>
    Axis.mk (f*a[2*i.val]!) (f*a[2*i.val+1]!) default default
  let words := Array.ofFn fun w : Fin m => Array.ofFn fun i : Fin (d-1) =>
    let j := 2*d+2*(w.val*(d-1)+i.val)
    Seg.mk a[j]! a[j+1]!
  let pts := Array.ofFn fun b : Fin 2 => Array.ofFn fun i : Fin d => f*a[k+b.val*d+i.val]!
  let s : Stmt := ⟨axes,words,pts,pts.map (·.map key)⟩
  guard (axes.all fun ax => ax.lo ≤ ax.hi)
  guard (pts.all fun point => (List.range d).all fun i =>
    axes[i]!.lo ≤ point[i]! && point[i]! ≤ axes[i]!.hi)
  guard (words.all fun row => row.all fun g => -top ≤ g.a && g.a ≤ g.b && g.b ≤ top)
  return ⟨D,s,pinMargin s 0,pinMargin s 1,fun i => axes[i.val]!.lo,fun i => axes[i.val]!.hi⟩
def parseQ (file eps : String) : Option InputQ := do
  match splitQ file with
  | "RSTMT"::ts => rationalQ eps ts
  | "LAS100"::_ =>
    let head::tail := file.splitOn "\n" | none
    let ns ← ((splitQ head).drop 1).mapM String.toInt?
    let body := String.intercalate "\n" tail
    let magic := "U" ++ "11E "
    binaryQ (if body.startsWith magic then body else magic ++ body) eps (some ns.toArray)
  | _ => binaryQ file eps none

def verifyMarginCLI (file eps cert : String) : Except String Unit :=
  match verifyMarginQuery file eps cert with
  | .ok () => .ok ()
  | .error _ => match parseQ file eps with
    | some a => match readQ a.den eps with
      | some n => if 0 ≤ n ∧ checkQ a.den a.scene n (cert.splitOn ";") = true then .ok ()
        else .error "certificate"
      | none => .error "radius"
    | none => .error "statement"

theorem verify_margin_query_sound (complete : CompleteD K) {file eps cert : String}
    (ok : verifyMarginCLI file eps cert = .ok ()) :
    (∃ s n, parseAll statement file = .ok s ∧ s.pts.size = 2 ∧ readMargin eps = some n ∧
      0 ≤ n ∧ claimMargin s (dyadicD (K:=K) n) (cert.splitOn ";")) ∨
    (∃ a n, parseQ file eps = some a ∧ readQ a.den eps = some n ∧ 0 ≤ n ∧
      claimQ a.den a.scene (valQ (K:=K) a.den n) (cert.splitOn ";")) := by
  unfold verifyMarginCLI at ok
  split at ok
  · exact .inl (prescribed_margin_soundness complete (by assumption))
  · split at ok
    · rename_i a parsed
      split at ok
      · rename_i n read
        split at ok
        · rename_i h
          exact .inr ⟨a,n,parsed,read,h.1,checkQ_sound a.den complete h.1 h.2⟩
        · contradiction
      · contradiction
    · contradiction
end RN
