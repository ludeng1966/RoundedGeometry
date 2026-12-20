import RN32Proof.IEEE
open Lean.Grind Std
namespace RN
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {s : Stmt} {f : Int → K} {d : Nat}

def CoreTileD (s : Stmt) (f : Int → K) (i : Nat) : TileD K (Dim s) :=
  let x := block s true i
  ⟨fun k => wallAxisD f (2*(x k).a-1),fun k => wallAxisD f (2*(x k).b+1)⟩
def BoundedD (s : Stmt) (f : Int → K) (T : TileD K (Dim s)) :=
  ∀ i : Fin (Dim s), f s.axes[i.val]!.lo ≤ T.lo i ∧ T.hi i ≤ f s.axes[i.val]!.hi
def SubAxisD (T B : TileD K d) (i : Fin d) := B.lo i ≤ T.lo i ∧ T.hi i ≤ B.hi i
def BlockOKD (s : Stmt) (f : Int → K) (T : TileD K (Dim s)) (i : Nat) :=
  ActiveD s true i ∧ ∀ k, SubAxisD T (CoreTileD s f i) k
def GateOKD (s : Stmt) (f : Int → K) (T : TileD K (Dim s)) (i j : Nat) (n : Fin (Dim s)) :=
  ActiveD s true i ∧ ActiveD s true j ∧
  (block s true i n).b+1 = (block s true j n).a ∧
  (CoreTileD s f i).lo n ≤ T.lo n ∧ T.hi n ≤ (CoreTileD s f j).hi n ∧
  ∀ k, k ≠ n → SubAxisD T (CoreTileD s f i) k ∧ SubAxisD T (CoreTileD s f j) k

theorem tile_clipD {T : TileD K (Dim s)} (h : BoundedD s f T) {z} (u : T.inside z) :
    ClipD s f true z := by
  intro k; have := h k; have := u k
  simp only [InClipD,ite_true];grind

theorem subaxis_insideD {T : TileD K (Dim s)} {i k} (h : SubAxisD T (CoreTileD s f i) k)
    {z} (u : T.inside z) : InAxis (wallAxisD f) (block s true i k) (z k) := by
  have v := u k
  simp only [SubAxisD,CoreTileD,InAxis] at h ⊢;grind

theorem gate_axisD {w : Int → K} (_hw : EmbedD w) {x y : Seg}
    (_hx : x.live) (_hy : y.live) (adj : x.b+1 = y.a)
    {z} (l : w (2*x.a-1) < z) (h : z < w (2*y.b+1)) :
    InAxis w x z ∨ InAxis w y z := by
  have eq : 2*y.a-1 = 2*x.b+1 := by omega
  by_cases a : z < w (2*x.b+1)
  · left; unfold InAxis; grind
  by_cases b : w (2*x.b+1) < z
  · right; unfold InAxis; rw [eq]; grind
  by_cases even : x.b%2 = 0
  · left; unfold InAxis; grind
  · right; unfold InAxis; rw [eq]; have : y.a%2 = 0 := by omega
    grind

theorem gate_safeD (hf : EmbedD f) (g : GoodD s) {T : TileD K (Dim s)}
    (bound : BoundedD s f T) {i j n} (gate : GateOKD s f T i j n) {z} (u : T.inside z) :
    PhysicalD s f z := by
  obtain ⟨a,b,e,l,h,t⟩ := gate
  apply (physical_unionD hf g (tile_clipD bound u)).mpr
  have v := u n
  simp only [CoreTileD] at l h
  rcases gate_axisD (axis_orderD hf) (a.2.2 n) (b.2.2 n) e (z:=z n) (by grind) (by grind) with x|y
  · refine ⟨i,a,?_⟩
    intro k; by_cases m : k = n
    · subst k;exact x
    exact subaxis_insideD (t k m).1 u
  · refine ⟨j,b,?_⟩
    intro k; by_cases m : k = n
    · subst k;exact y
    exact subaxis_insideD (t k m).2 u

def StarBandD (a : Axis) (p : Int) : Seg :=
  let k := key p
  ⟨if a.full.a < k && wall (k-1) == p then k-1 else k,
   if k < a.full.b && wall k == p then k+1 else k⟩
theorem star_bandD (a : Axis) (p i : Int) : (StarBandD a p).has i ↔ i ∈ a.star p := by
  rw [axis_star_memD]
  simp only [Seg.has,StarBandD,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]; grind

def StarOKD (s : Stmt) (f : Int → K) (T : TileD K (Dim s)) (k : Nat) :=
  k < 2 ∧ k < s.pts.size ∧ admissible s true s.pts[k]! ∧
  ∀ i : Fin (Dim s), let r := StarBandD s.axes[i.val]! s.pts[k]![i.val]!
    wallAxisD f (2*r.a-1) ≤ T.lo i ∧ T.hi i ≤ wallAxisD f (2*r.b+1)

theorem star_safeD (hf : EmbedD f) (g : GoodD s) {T : TileD K (Dim s)}
    (bound : BoundedD s f T) {k} (star : StarOKD s f T k) {z} (u : T.inside z) :
    PhysicalD s f z := by
  have c := tile_clipD bound u
  obtain ⟨r,b⟩ := clip_rankD hf g c
  apply (physical_rankD hf g c b).mpr
  apply (all_cuts_guardD g (rank_clip_inD hf g c b)).mp
  apply ((admissible_starD s g.dim _).mp star.2.2.1).2 r
  intro i
  rw [← star_bandD,← rank_boxD (axis_orderD hf) (b i)]
  have h := star.2.2.2 i
  have t := u i; unfold InAxis; grind

inductive SourceD (d : Nat) where
  | star (k : Nat)
  | room (i : Nat)
  | gate (i j : Nat) (n : Fin d)
  deriving DecidableEq

structure TransitD (K : Type) (d : Nat) where
  source : SourceD d
  tile : TileD K d
  dest : VecD K d

def EvidenceD (s : Stmt) (f : Int → K) (v : TransitD K (Dim s)) :=
  BoundedD s f v.tile ∧ match v.source with
  | .star k => StarOKD s f v.tile k
  | .room i => BlockOKD s f v.tile i
  | .gate i j n => GateOKD s f v.tile i j n

theorem evidence_safeD (hf : EmbedD f) (g : GoodD s) {v : TransitD K (Dim s)}
    (h : EvidenceD s f v) {z} (u : v.tile.inside z) : PhysicalD s f z := by
  obtain ⟨bound,t⟩ := h
  split at t
  · exact star_safeD hf g bound t u
  · exact (physical_unionD hf g (tile_clipD bound u)).mpr
      ⟨_,t.1,fun i => subaxis_insideD (t.2 i) u⟩
  · exact gate_safeD hf g bound t u

variable [DecidableLE K] [DecidableEq K] [DecidableLT K]
set_option synthInstance.maxSize 8192
instance evidenceDecD (s : Stmt) (f : Int → K) (v : TransitD K (Dim s)) :
    Decidable (EvidenceD s f v) := by
  unfold EvidenceD;split <;> simp only [BoundedD,StarOKD,BlockOKD,GateOKD,SubAxisD,ActiveD,Here,liveND,Seg.live] <;>
    infer_instance

def portalShapeD (v : TransitD K d) (x : VecD K d) : Bool :=
  match v.source with
  | .gate _ _ n => decide (∀ k, k ≠ n → x k = (v.tile.lo k+v.tile.hi k)/2 ∧ v.dest k = x k)
  | _ => decide (OrthoD x v.dest) (self:=by unfold OrthoD;infer_instance)

def crossesD (s : Stmt) (f : Int → K) (v : TransitD K (Dim s)) (x : VecD K (Dim s)) : Bool :=
  match v.source with
  | .gate i _ n =>
    let p := (CoreTileD s f i).hi n
    (x n < p && p < v.dest n) || (v.dest n < p && p < x n)
  | _ => true

def tangentsD (s : Stmt) (f : Int → K) (v : TransitD K (Dim s)) : Bool :=
  match v.source with
  | .gate i j n =>
    let a := CoreTileD s f i
    let b := CoreTileD s f j
    decide (∀ k : Fin (Dim s), k ≠ n →
      (v.tile.lo k = a.lo k ∨ v.tile.lo k = b.lo k ∨ v.tile.lo k = f s.axes[k.val]!.lo) ∧
      (v.tile.hi k = a.hi k ∨ v.tile.hi k = b.hi k ∨ v.tile.hi k = f s.axes[k.val]!.hi))
  | _ => true

def checkWithD (s : Stmt) (f : Int → K) (r : K) (x : VecD K (Dim s)) (v : TransitD K (Dim s))
    (evidence : Bool) :=
  evidence && portalShapeD v x && (crossesD s f v x && tangentsD s f v) &&
  decide (∀ i, v.tile.lo i+r ≤ x i ∧ x i+r ≤ v.tile.hi i ∧
    v.tile.lo i+r ≤ v.dest i ∧ v.dest i+r ≤ v.tile.hi i)

def checkLegD (s : Stmt) (f : Int → K) (r : K) (x : VecD K (Dim s)) (v : TransitD K (Dim s)) :=
  checkWithD s f r x v (decide (EvidenceD s f v))

def feedD (s : Stmt) (f : Int → K) (r : K) (x : VecD K (Dim s)) :
    List (TransitD K (Dim s)) → Bool
  | [] => decide (∀ i, x i = PinD s f 1 i)
  | v::vs => checkLegD s f r x v && feedD s f r v.dest vs

def starEndsD (xs : List (TransitD K d)) : Bool :=
  match xs.head?,xs.getLast? with
  | some ⟨.star 0,_,_⟩,some ⟨.star 1,_,_⟩ => true
  | _,_ => false

def verifyTubeD (s : Stmt) (f : Int → K) (r : K) (xs : List (TransitD K (Dim s))) : Option K :=
  if 0 < r && starEndsD xs && feedD s f r (PinD s f 0) xs then some r else none

def TraceD (x : VecD K d) : List (TransitD K d) → VecD K d → Prop
  | [],z => z = x
  | v::vs,z => SegmentD x v.dest z ∨ TraceD v.dest vs z

theorem feed_clearD (hf : EmbedD f) (g : GoodD s) {r : K} {x : VecD K (Dim s)}
    {xs : List (TransitD K (Dim s))} (ok : feedD s f r x xs) (ne : xs ≠ [])
    {z} (h : TraceD x xs z) : ∀ y, BallD z r y → PhysicalD s f y := by
  induction xs generalizing x with
  | nil => contradiction
  | cons v vs ih =>
    simp only [feedD,Bool.and_eq_true,checkLegD,checkWithD,decide_eq_true_eq] at ok
    have leg (a : SegmentD x v.dest z) : ∀ y, BallD z r y → PhysicalD s f y := by
      intro y hy
      apply evidence_safeD hf g ok.1.1.1.1
      intro i
      have := ok.1.2 i;have := a i;have := hy i;grind
    rcases h with a|a
    · exact leg a
    by_cases e : vs = []
    · subst vs;change z = v.dest at a;subst z
      exact leg (fun i => by grind)
    · exact ih ok.2 e a

theorem stream_clearanceD (hf : EmbedD f) (g : GoodD s) {r ρ : K}
    {xs : List (TransitD K (Dim s))} (ok : verifyTubeD s f r xs = some ρ) :
    0 < ρ ∧ ∀ z, TraceD (PinD s f 0) xs z → ∀ y, BallD z ρ y →
      PhysicalD s f y ∧ InteriorD (PhysicalD s f) y := by
  unfold verifyTubeD at ok
  split at ok
  · rename_i test
    cases ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    have ne : xs ≠ [] := by intro e; subst xs;have := test.1.2;contradiction
    refine ⟨test.1.1,?_⟩
    intro z h y b
    have a := feed_clearD hf g test.2 ne h
    exact ⟨a y b,ball_interiorD a y b⟩
  · contradiction
theorem stream_pathD (hf : EmbedD f) (g : GoodD s) {r ρ : K}
    {xs : List (TransitD K (Dim s))} (ok : verifyTubeD s f r xs = some ρ) :
    PolyD (InteriorD (PhysicalD s f)) (PinD s f 0) (PinD s f 1) := by
  have cl := stream_clearanceD hf g ok
  have cover (z) (t : TraceD (PinD s f 0) xs z) : InteriorD (PhysicalD s f) z :=
    ⟨ρ,cl.1,fun y h => (cl.2 z t y h).1⟩
  unfold verifyTubeD at ok
  split at ok
  · rename_i test
    simp only [Bool.and_eq_true] at test
    have path (p) (ys) (a : feedD s f r p ys) (h : ∀ z, TraceD p ys z → InteriorD (PhysicalD s f) z) :
        PolyD (InteriorD (PhysicalD s f)) p (PinD s f 1) := by
      induction ys generalizing p with
      | nil =>
        have e : p = PinD s f 1 := funext (of_decide_eq_true a)
        rw [← e]
        exact .leg (fun t _ _ => h _ (show affineD p p t = p by funext i; unfold affineD;grind))
      | cons v vs ih =>
        have tail := (Bool.and_eq_true_iff.mp a).2
        refine PolyD.join ?_ (ih v.dest tail (fun z u => h z (.inr u)))
        exact .leg (fun t l u => h _ (.inl (fun i => between_lineD (p i) (v.dest i) t l u)))
    exact path _ _ test.2 cover
  · contradiction
end RN
