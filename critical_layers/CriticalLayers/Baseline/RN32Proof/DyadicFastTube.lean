import RN32Proof.Itinerary
import RN32Proof.DyadicRank
namespace RN.Route.Fast
open Std
abbrev V (s : Stmt) := VecD Int (Dim s)
abbrev RankView (s : Stmt) := TileD Int (Dim s)
abbrev Src (s : Stmt) := SourceD (Dim s)
variable {s : Stmt}

def D (i : Int) : Rat := dyadicD i
def half (i : Int) : Rat := D i / 2
@[simp] theorem Dle (i j) : D i ≤ D j ↔ i ≤ j := emb_leD dyadic_orderD i j
@[simp] theorem Deq (i j) : D i = D j ↔ i = j := emb_eqD dyadic_orderD i j
@[simp] theorem halfAdd (i j : Int) : half (i+j) = half i + half j := by
  unfold half D dyadicD
  rw [Rat.intCast_add]
  grind
@[simp] theorem halfTwice (i : Int) : half (2*i) = D i := by
  rw [show 2*i = i+i by omega, halfAdd]
  unfold half; grind
@[simp] theorem halfLe (i j : Int) : half i ≤ half j ↔ i ≤ j := by
  rw [← Dle]
  unfold half; grind
@[simp] theorem halfLt (i j : Int) : half i < half j ↔ i < j := by
  have := halfLe j i; grind
@[simp] theorem midpoint (i j : Int) : half (i+j) = (D i+D j)/2 := by
  rw [halfAdd]; unfold half; grind

def liftV (x : V s) : VecD Rat (Dim s) := fun i => half (x i)
def liftT (t : RankView s) : TileD Rat (Dim s) := ⟨fun i => D (t.lo i),fun i => D (t.hi i)⟩
def pin (s : Stmt) (k : Nat) : V s := fun i => 2*s.pts[k]![i.val]!
@[simp] theorem liftPin (k) : liftV (pin s k) = PinD s dyadicD k := by
  funext i; exact halfTwice _

structure Lane (s : Stmt) where
  src : Src s
  t : RankView s
  ev : EvidenceD s id ⟨src,t,t.lo⟩
  tan : tangentsD s id ⟨src,t,t.lo⟩
  boundary : Int
  wallOK : ∀ i j n, src = .gate i j n → boundary = (CoreTileD s id i).hi n

def Lane.leg (a : Lane s) (y : V s) : RationalLegD s := ⟨a.src,liftT a.t,liftV y⟩

def Shape (a : Lane s) (x y : V s) : Prop :=
  match a.src with
  | .gate _ _ n =>
    (∀ k, k ≠ n → x k = a.t.lo k + a.t.hi k ∧ y k = x k) ∧
    ((x n < 2*a.boundary ∧ 2*a.boundary < y n) ∨ (y n < 2*a.boundary ∧ 2*a.boundary < x n))
  | _ => OrthoD x y
instance decShapeTube (a : Lane s) (x y : V s) : Decidable (Shape a x y) := by
  unfold Shape; split <;> try simp only [OrthoD]
  all_goals infer_instance

def Clear (a : Lane s) (x y : V s) (r : Int) :=
  ∀ i, 2*a.t.lo i+r ≤ x i ∧ x i+r ≤ 2*a.t.hi i ∧
       2*a.t.lo i+r ≤ y i ∧ y i+r ≤ 2*a.t.hi i
instance decClearTube (a : Lane s) (x y : V s) (r) : Decidable (Clear a x y r) := by
  unfold Clear; infer_instance

public theorem legSound (a : Lane s) (x y : V s) (r : Int)
    (sh : Shape a x y) (cl : Clear a x y r) :
    checkLegD s dyadicD (half r) (liftV x) (a.leg y) := by
  obtain ⟨src,t,ev,tan,b,w⟩ := a
  simp only [checkLegD,checkWithD,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
  · cases src <;> simp only [Lane.leg,EvidenceD,BoundedD,BlockOKD,StarOKD,GateOKD,
      SubAxisD,CoreTileD,wallAxisD,liftT,id_eq, D,emb_leD dyadic_orderD] at ev ⊢ <;> exact ev
  · cases src <;> simp only [Lane.leg,portalShapeD,Shape,OrthoD,liftV,liftT] at sh ⊢ <;> apply decide_eq_true
    · obtain ⟨i,h⟩ := sh; exact ⟨i,fun j u => congrArg half (h j u)⟩
    · obtain ⟨i,h⟩ := sh; exact ⟨i,fun j u => congrArg half (h j u)⟩
    · exact fun k h => ⟨by rw [(sh.1 k h).1,midpoint],congrArg half (sh.1 k h).2⟩
  · cases src with
    | gate i j n =>
      have eq : (CoreTileD s (dyadicD (K:=Rat)) i).hi n = half (2*b) := by
        rw [halfTwice,w i j n rfl]; rfl
      simp only [Lane.leg,crossesD,Shape,liftV,eq,Bool.or_eq_true,Bool.and_eq_true,
        decide_eq_true_eq,halfLt] at sh ⊢
      exact sh.2
    | _ => rfl
  · cases src <;> simp only [Lane.leg,tangentsD,CoreTileD,wallAxisD,liftT,id_eq,D,
      decide_eq_true_eq,emb_eqD dyadic_orderD] at tan ⊢ <;> first | exact tan | exact of_decide_eq_true tan
  · intro i
    obtain ⟨l,h,p,q⟩ := cl i
    exact ⟨by simpa only [Lane.leg,liftV,liftT,halfAdd,halfTwice] using (halfLe _ _).mpr l,
           by simpa only [Lane.leg,liftV,liftT,halfAdd,halfTwice] using (halfLe _ _).mpr h,
           by simpa only [Lane.leg,liftV,liftT,halfAdd,halfTwice] using (halfLe _ _).mpr p,
           by simpa only [Lane.leg,liftV,liftT,halfAdd,halfTwice] using (halfLe _ _).mpr q⟩

structure Cursor (s : Stmt) where
  x : V s
  cap : Int
  seen : Bool
  last : Bool
  ok : ∃ past, advanceD s dyadicD (half cap) (PinD s dyadicD 0) past = some (liftV x) ∧
    (if seen then firstStarD past = true else past = []) ∧ (last → finalStarD past)

def start (s : Stmt) : Cursor s :=
  ⟨pin s 0,2^1331,false,false,[],by rw [liftPin]; rfl,rfl,by simp⟩

def push (c : Cursor s) (a : Lane s) (y : V s) (limit : Int) : Except String (Cursor s) := do
  let r := min c.cap limit
  if h : (c.seen = true ∨ a.src = .star 0) ∧ Shape a c.x y ∧ Clear a c.x y r then
    return ⟨y,r,true,decide (a.src = .star 1),by
      obtain ⟨past,ok,f,_⟩ := c.ok
      have le := (halfLe r c.cap).mpr (by unfold r; omega)
      refine ⟨past ++ [a.leg y],?_,?_,?_⟩
      · rw [advance_appendD (advance_shrinkD le ok),advanceD,ite_eq_left (legSound _ _ _ _ h.2.1 h.2.2)]
        rfl
      · simp only [ite_true]
        split at f
        · exact first_appendD f _
        · rename_i no
          subst past
          simp [firstStarD,Lane.leg,h.1.resolve_left no]
      · intro e
        apply final_appendD
        simp [finalStarD,Lane.leg,of_decide_eq_true e]⟩
  else throw "leg"

public theorem accepted (c : Cursor s) (radius : Rat) (pos : 0 < radius)
    (le : radius ≤ half c.cap) (a : c.seen) (b : c.last) (endpt : ∀ i, c.x i = pin s 1 i) :
    AcceptedTubeD s radius := by
  obtain ⟨past,ok,f,g⟩ := c.ok
  have e := advance_shrinkD le ok
  rw [funext endpt,liftPin] at e
  refine ⟨past ++ [],(chunk_verify_iffD _ _ _ _ _).mpr ⟨pos,?_,_,e,?_⟩⟩
  · rw [List.append_nil,starEnds_iffD]
    exact ⟨by simpa only [a,ite_true] using f,g b⟩
  · rw [feedD]; simp

def memo {α : Type} (f : Fin (Dim s) → α) : {g : Fin (Dim s) → α // g = f} :=
  let xs := Array.ofFn f
  ⟨fun i => xs[i.val]'(by simp [xs]),by funext i; simp [xs]⟩

structure Frame (s : Stmt) where
  trail : Trail s true
  box : Box (Dim s)
  same : box = block s true trail.last
  core : RankView s
  correct : core = CoreTileD s id trail.last

/-- Store integer wall ranks in two arrays, without rational normalization.
    The view below is the extensional interface used by EvidenceD. -/
structure RankTile (s : Stmt) where
  loRank : Array Int
  hiRank : Array Int
  lowSize : loRank.size = Dim s
  highSize : hiRank.size = Dim s

def RankTile.view (t : RankTile s) : RankView s :=
  ⟨fun i => t.loRank[i.val]'(by rw [t.lowSize]; exact i.isLt),
   fun i => t.hiRank[i.val]'(by rw [t.highSize]; exact i.isLt)⟩

def cacheTile (t : RankView s) : {u : RankView s // u = t} :=
  let a : RankTile s := ⟨Array.ofFn t.lo,Array.ofFn t.hi,by simp,by simp⟩
  ⟨a.view,by simp [RankTile.view,a]⟩

local instance decLiveTube (a : Box (Dim s)) : Decidable (liveND a) := by unfold liveND Seg.live; infer_instance
local instance decHereTube (m : Nat) (l h : Int) (i : Nat) : Decidable (Here m l h i) := by unfold Here; infer_instance

def cachedCore (s : Stmt) (idx : Nat) (box : Box (Dim s)) (eq : box = block s true idx) :
    {t : RankView s // t = CoreTileD s id idx} :=
  let t := cacheTile (s:=s) ⟨fun k => wall ((box k).a-1),fun k => wall (box k).b⟩
  ⟨t.val,by rw [t.property]; simp only [eq,CoreTileD,wallAxisD,mesh_predD,mesh_wallD,id_eq]⟩

def frame (s : Stmt) (prev : Option (Frame s)) (idx : Nat) : Except String (Frame s) := do
  let b := memo (block s true idx)
  if act : emptyBox s true = false ∧ Here s.words.size (spanY s true).a (spanY s true).b idx ∧
      liveND b.val then
    have active : ActiveD s true idx := ⟨act.1,act.2.1,by rw [← b.property]; exact act.2.2⟩
    let core := cachedCore s idx b.val b.property
    match prev with
    | none =>
      if st : marked s true idx 0 then
        return ⟨⟨idx,active,idx,(active_markerD _ _ (by decide) _).mpr ⟨active,st⟩,.refl _⟩,
          b.val,b.property,core.val,core.property⟩
      else throw "start"
    | some p =>
      if edge : 0 < s.axes.size ∧ touch true p.box b.val then
        return ⟨⟨idx,active,by
          obtain ⟨first,mark,path⟩ := p.trail.valid
          refine ⟨first,mark,path.trans (.edge ?_)⟩
          rw [active_plainD _ _ edge.1]
          exact ⟨p.trail.active,active,by rw [← p.same,← b.property]; exact edge.2⟩⟩,
          b.val,b.property,core.val,core.property⟩
      else throw "contact"
  else throw "dead"

def clipped (s : Stmt) (t : RankView s) : RankView s :=
  ⟨fun i => max s.axes[i.val]!.lo (t.lo i),fun i => min s.axes[i.val]!.hi (t.hi i)⟩

def room (p : Frame s) : Lane s :=
  let t := cacheTile (clipped s p.core)
  ⟨.room p.trail.last,t.val,by
    rw [t.property,p.correct]
    exact ⟨fun i => ⟨Int.le_max_left ..,Int.min_le_left ..⟩,p.trail.active,
      fun i => ⟨Int.le_max_right ..,Int.min_le_right ..⟩⟩,rfl,0,by simp⟩

def gateTile (s : Stmt) (a b : RankView s) (n : Fin (Dim s)) : RankView s :=
  clipped s ⟨fun i => if i = n then a.lo i else max (a.lo i) (b.lo i),
    fun i => if i = n then b.hi i else min (a.hi i) (b.hi i)⟩

-- Shared by a concrete portal and the inductive run proof.
def certifiedGate {u v : Nat} (n : Fin (Dim s)) (t : RankView s) (boundary : Int)
    (left : ActiveD s true u) (right : ActiveD s true v)
    (adj : (block s true u n).b+1 = (block s true v n).a)
    (tile : t = gateTile s (CoreTileD s id u) (CoreTileD s id v) n)
    (wallEq : boundary = (CoreTileD s id u).hi n) : Lane s :=
  ⟨.gate u v n,t,by
    rw [tile]
    refine ⟨fun i => ⟨Int.le_max_left ..,Int.min_le_left ..⟩,left,right,adj,?_,?_,?_⟩
    · simp [gateTile,clipped]; omega
    · simp [gateTile,clipped]; omega
    · intro k h
      simp only [gateTile,clipped,SubAxisD,ite_eq_right h]; omega,by
    rw [tile]
    simp only [tangentsD]
    apply decide_eq_true
    intro k h
    simp only [gateTile,clipped,ite_eq_right h,id_eq]
    omega,boundary,by intro i j m e; cases e; exact wallEq⟩

def gate (p q : Frame s) (n : Fin (Dim s)) : Except String (Lane s) := do
  if adj : (p.box n).b+1 = (q.box n).a then
    let t := cacheTile (gateTile s p.core q.core n)
    return certifiedGate n t.val (p.core.hi n) p.trail.active q.trail.active
      (by rw [← p.same,← q.same]; exact adj) (by rw [t.property,p.correct,q.correct])
      (by rw [p.correct])
  else throw "gate"

def star (s : Stmt) (k : Nat) : Except String (Lane s) := do
  let t := clipped s ⟨fun i => wall ((StarBandD s.axes[i.val]! s.pts[k]![i.val]!).a-1),
    fun i => wall (StarBandD s.axes[i.val]! s.pts[k]![i.val]!).b⟩
  if h : EvidenceD s id ⟨.star k,t,t.lo⟩ then
    return ⟨.star k,t,h,rfl,0,by simp⟩
  else throw "star"

def center (t : RankView s) : V s := (memo fun i => t.lo i + t.hi i).val

def margin (t : RankView s) (x : V s) (r : Int) : Int := Id.run do
  let mut m := r
  for i in List.finRange (Dim s) do
    m := min m (min (x i - 2*t.lo i) (2*t.hi i - x i))
  return m

def anchor (s : Stmt) (k : Nat) : RankView s :=
  clipped s ⟨fun i => wall (s.pins[k]![i.val]!-1),fun i => wall s.pins[k]![i.val]!⟩

def extend (cur : Cursor s) (a : Lane s) (v : V s) (cap : Int) (force : Bool := false) :
    Except String (Cursor s) := do
  let mut c := cur
  let mut moved := false
  for i in List.finRange (Dim s) do
    if c.x i != v i then
      let y := (memo fun j => if i == j then v j else c.x j).val
      c ← push c a y cap
      moved := true
  if force && !moved then return ← push c a v cap
  return c

-- Test a conservative quarter-margin (rounded up in half units).
-- The final rounded eighth is compared against the proven cap, never assumed.
def limit (r : Int) := (r+3) >>> 2

-- A run in a single exponent bin has constant *unclipped* wall spacing.
-- The first and last clips therefore bound every intermediate width.
def atTile (s : Stmt) (w : Nat) (j : Int) : RankView s :=
  clipped s (CoreTileD s id (code s.words.size j w))

def atPoint (s : Stmt) (w : Nat) (j : Int) : V s :=
  fun i => (atTile s w j).lo i + (atTile s w j).hi i

def Wide (t : RankView s) (r : Int) := ∀ i, t.lo i + r ≤ t.hi i

structure Run (s : Stmt) (w : Nat) (l h r : Int) : Prop where
  dim : 0 < s.axes.size
  nonempty : emptyBox s true = false
  word : w < s.words.size
  low : (spanY s true).a ≤ l
  high : h ≤ (spanY s true).b
  rod : RodD s true l h w
  uniform : bin (l-1) = bin (h+1)
  left : Wide (atTile s w l) r
  right : Wide (atTile s w h) r
  pos : 0 < r

section
variable {w : Nat} {l h r j : Int}

public theorem spacing (u : bin (l-1) = bin (h+1)) (a : l ≤ j) (b : j ≤ h) :
    wall j - wall (j-1) = wall l - wall (l-1) := by
  unfold wall wall2
  rw [← Int.sub_mul,← Int.sub_mul]
  congr 1
  rw [show j-1+1 = j by omega,show l-1+1 = l by omega]
  have step (x : Int) (a : l-1 ≤ x) (b : x ≤ h+1) := affine u a b
  rw [step (j+1) (by omega) (by omega),step (j-1) (by omega) (by omega),
      step (l+1) (by omega) (by omega),step (l-1) (by omega) (by omega)]
  grind

public theorem wallsMono {i j : Int} (h : i ≤ j) : wall i ≤ wall j := by
  by_cases e : i = j
  · exact e ▸ Int.le_refl _
  have t := mesh_strictD (2*i+1) (2*j+1) (by omega)
  rw [mesh_wallD,mesh_wallD] at t
  omega

public theorem Run.box (g : Run s w l h r) (a : l ≤ j) (b : j ≤ h)
    (i : Fin (Dim s)) :
    block s true (code s.words.size j w) i =
      if i.val = 0 then ⟨j,j⟩ else cut s true i.val w l := by
  have dec := decode s.words.size j w (Nat.lt_succ_of_lt g.word)
  simp only [block,dec.1,dec.2,cell]
  split
  · rfl
  · rename_i nz
    have u := g.rod _ i.isLt nz
    exact stationary_rod _ _ _ _ u.1 u.2.2 _ a b

public theorem Run.active (g : Run s w l h r) (a : l ≤ j) (b : j ≤ h) :
    ActiveD s true (code s.words.size j w) := by
  refine ⟨g.nonempty,?_,?_⟩
  · have dec := decode s.words.size j w (Nat.lt_succ_of_lt g.word)
    rw [Here,dec.1,dec.2]
    exact ⟨by unfold code; omega,g.word,Int.le_trans g.low a,Int.le_trans b g.high⟩
  · intro i
    rw [g.box a b]
    split
    · exact Int.le_refl _
    · rename_i nz; exact (g.rod _ i.isLt nz).2.1

public theorem Run.wide (g : Run s w l h r) (a : l ≤ j) (b : j ≤ h) :
    Wide (atTile s w j) r := by
  intro i
  have x := g.left i
  have y := g.right i
  simp only [atTile,clipped,CoreTileD,wallAxisD,id_eq,mesh_predD,mesh_wallD,
    g.box a b,g.box (Int.le_refl l) (Int.le_trans a b),
    g.box (Int.le_trans a b) (Int.le_refl h)] at x y ⊢
  by_cases e : i.val = 0
  · simp only [ite_eq_left e] at x y ⊢
    have := spacing g.uniform a b
    have := wallsMono a
    have := wallsMono (show j-1 ≤ h-1 by omega)
    omega
  · simpa only [ite_eq_right e] using x

end

-- Links remember the graph edge and both directions of the rational gate.
-- All lists below live only in propositions.
def Goes (s : Stmt) (r : Int) (x y : V s) : Prop :=
  ∃ steps, advanceD s dyadicD (half r) (liftV x) steps = some (liftV y)

public theorem Goes.trans {r : Int} {x y z : V s}
    (a : Goes s r x y) (b : Goes s r y z) : Goes s r x z := by
  obtain ⟨p,u⟩ := a
  obtain ⟨q,v⟩ := b
  exact ⟨p ++ q,by rw [advance_appendD u]; exact v⟩

structure Link (s : Stmt) (w : Nat) (r i j : Int) : Prop where
  path : Walk (Plain (fullGraph s true)) (code s.words.size i w) (code s.words.size j w)
  forward : Goes s r (atPoint s w i) (atPoint s w j)
  backward : Goes s r (atPoint s w j) (atPoint s w i)

section
variable {w : Nat} {l h r j : Int}

public theorem Run.link (g : Run s w l h r) (a : l ≤ j) (b : j+1 ≤ h) :
    Link s w r j (j+1) := by
  let n : Fin (Dim s) := ⟨0,g.dim⟩
  let u := code s.words.size j w
  let v := code s.words.size (j+1) w
  have aj := g.active a (by omega)
  have bj := g.active (j:=j+1) (by omega) b
  have normal : (block s true u n).b+1 = (block s true v n).a := by
    simp only [u,v,g.box a (by omega),g.box (j:=j+1) (by omega) b,n,ite_true]
  let A := CoreTileD s id u
  let B := CoreTileD s id v
  let T := gateTile s A B n
  let lane := certifiedGate n T (A.hi n) aj bj normal rfl rfl
  let x := atPoint s w j
  let y := atPoint s w (j+1)
  have ext (i : Fin (Dim s)) (d : i ≠ n) : A.lo i = B.lo i ∧ A.hi i = B.hi i := by
    have nz : i.val ≠ 0 := fun e => d (Fin.ext e)
    simp only [A,B,u,v,CoreTileD,g.box a (by omega),g.box (j:=j+1) (by omega) b,
      ite_eq_right nz,and_self]
  have join : A.hi n = B.lo n := by
    simp only [A,B,CoreTileD,wallAxisD,id_eq,mesh_predD,mesh_wallD,← normal,Int.add_sub_cancel]
  have shape : (∀ i, i ≠ n → x i = T.lo i + T.hi i ∧ y i = x i) ∧
      (x n < 2*A.hi n ∧ 2*A.hi n < y n) := by
    constructor
    · intro i d
      change (clipped s A).lo i + (clipped s A).hi i = _ ∧
        (clipped s B).lo i + (clipped s B).hi i = (clipped s A).lo i + (clipped s A).hi i
      simp [T,gateTile,clipped,d,(ext i d).1,(ext i d).2]
    · have p : (clipped s A).lo n + r ≤ (clipped s A).hi n := g.wide a (by omega) n
      have q : (clipped s B).lo n + r ≤ (clipped s B).hi n := g.wide (j:=j+1) (by omega) b n
      change (clipped s A).lo n + (clipped s A).hi n < _ ∧
        _ < (clipped s B).lo n + (clipped s B).hi n
      have := g.pos; simp only [clipped] at p q ⊢; omega
  have clear : Clear lane x y r := by
    intro i
    have p : (clipped s A).lo i + r ≤ (clipped s A).hi i := g.wide a (by omega) i
    have q : (clipped s B).lo i + r ≤ (clipped s B).hi i := g.wide (j:=j+1) (by omega) b i
    let X := (clipped s A).lo i + (clipped s A).hi i
    let Y := (clipped s B).lo i + (clipped s B).hi i
    change 2*T.lo i+r ≤ X ∧ X+r ≤ 2*T.hi i ∧ 2*T.lo i+r ≤ Y ∧ Y+r ≤ 2*T.hi i
    have := g.pos
    simp only [T,gateTile,X,Y,clipped] at p q ⊢
    by_cases e : i = n
    · subst i; simp only [ite_true]; omega
    · have := ext i e; simp only [ite_eq_right e]; omega
  constructor
  · apply Walk.edge
    rw [active_plainD _ _ g.dim]
    refine ⟨aj,bj,?_⟩
    have m : Nat.testBit (2^w) w := by simp
    have edge := (rod_edge g.word m g.rod a b).1.2.2
    exact (edge.resolve_left (by intro z; have := z.1; unfold code at this; omega)).2.2.2.2
  · refine ⟨[lane.leg y],?_⟩
    have ok := legSound lane x y r ⟨shape.1,.inl shape.2⟩ clear
    rw [advanceD,ite_eq_left ok]; rfl
  · refine ⟨[lane.leg x],?_⟩
    have ok := legSound lane y x r ⟨fun i d => ⟨(shape.1 i d).2.trans (shape.1 i d).1,
      (shape.1 i d).2.symm⟩,.inr shape.2⟩ (fun i =>
        ⟨(clear i).2.2.1,(clear i).2.2.2,(clear i).1,(clear i).2.1⟩)
    rw [advanceD,ite_eq_left ok]; rfl

public theorem Run.chain (g : Run s w l h r) (a : l ≤ h) : Link s w r l h := by
  have walk (k : Nat) (hk : l+k ≤ h) : Link s w r l (l+k) := by
    induction k with
    | zero =>
      rw [Int.natCast_zero,Int.add_zero]; exact ⟨.refl _,⟨[],rfl⟩,⟨[],rfl⟩⟩
    | succ k ih =>
      rw [Int.natCast_succ,← Int.add_assoc]
      have p := ih (by omega)
      have q := g.link (j:=l+k) (by omega) (by omega)
      exact ⟨p.path.trans q.path,p.forward.trans q.forward,q.backward.trans p.backward⟩
  simpa only [show l+((h-l).toNat : Int) = h by omega] using walk (h-l).toNat (by omega)
end

public theorem Run.travel {w : Nat} {r i j : Int}
    (g : Run s w (min i j) (max i j) r) : Link s w r i j ∧ ActiveD s true (code s.words.size j w) := by
  refine ⟨?_,g.active (by omega) (by omega)⟩
  by_cases d : i ≤ j
  · rw [Int.min_eq_left d,Int.max_eq_right d] at g; exact g.chain d
  · have e : j ≤ i := by omega
    rw [Int.min_eq_right e,Int.max_eq_left e] at g
    have t := g.chain e
    exact ⟨t.path.symm,t.backward,t.forward⟩

-- Each endpoint box is materialized only once. The active start cell
-- supplies liveness; equality of the two outer sections gives RodD.
public theorem rodOfBoxes (p : Frame s) (w : Nat) (i j : Int)
    (startId : p.trail.last = code s.words.size i w) (hw : w < s.words.size)
    (same : ∀ d : Fin (Dim s), d.val ≠ 0 →
      p.box d = block s true (code s.words.size j w) d) :
    RodD s true (min i j) (max i j) w := by
  intro k hk nz
  let d : Fin (Dim s) := ⟨k,hk⟩
  have eq := same d nz
  have live := p.trail.active.2.2 d
  have a := decode s.words.size i w (by omega)
  have b := decode s.words.size j w (by omega)
  simp only [p.same,startId,block,a.1,a.2,b.1,b.2,cell,d,ite_eq_right nz] at eq live
  refine ⟨span_liveD p.trail.active.1 hk,?_⟩
  by_cases dir : i ≤ j
  · rw [Int.min_eq_left dir,Int.max_eq_right dir]; exact ⟨live,eq⟩
  · have f : j ≤ i := by omega
    rw [Int.min_eq_right f,Int.max_eq_left f,← eq]; exact ⟨live,rfl⟩

local instance decWideTube (t : RankView s) (r : Int) : Decidable (Wide t r) := by unfold Wide; infer_instance

def jump (c : Cursor s) (p : Frame s) (w : Nat) (i j rad : Int) :
    Option (Cursor s × Frame s × Int) := do
  let l := min i j
  let h := max i j
  let idx := code s.words.size j w
  if base : 0 < s.axes.size ∧ w < s.words.size ∧ (spanY s true).a ≤ l ∧ h ≤ (spanY s true).b ∧
      bin (l-1) = bin (h+1) ∧ p.trail.last = code s.words.size i w ∧ c.seen then
    have init := base.2.2.2.2.2.1
    let b := memo (block s true idx)
    if same : ∀ d : Fin (Dim s), d.val ≠ 0 → p.box d = b.val d then
      let core := cachedCore s idx b.val b.property
      let t := cacheTile (clipped s core.val)
      let a := clipped s p.core
      let dest := memo (fun k => t.val.lo k + t.val.hi k)
      let m := margin t.val dest.val rad
      let r := min c.cap (limit m)
      if ok : 0 < r ∧ Wide a r ∧ Wide t.val r ∧ ∀ k, c.x k = a.lo k + a.hi k then
        have ea : a = atTile s w i := by unfold a; rw [p.correct,init]; rfl
        have et : t.val = atTile s w j := by rw [t.property,core.property]; rfl
        have g : Run s w l h r := by
          obtain ⟨dim,hw,lo,hi,binEq,_,_⟩ := base
          have rod := rodOfBoxes p w i j init hw (by rw [b.property] at same; exact same)
          have wa := ok.2.1
          have wt := ok.2.2.1
          rw [ea] at wa
          rw [et] at wt
          refine ⟨dim,p.trail.active.1,hw,lo,hi,rod,binEq,?_,?_,ok.1⟩
          · rcases (show l = i ∨ l = j by unfold l; omega) with e|e
            · rw [e]; exact wa
            · rw [e]; exact wt
          · rcases (show h = i ∨ h = j by unfold h; omega) with e|e
            · rw [e]; exact wa
            · rw [e]; exact wt
        have trip := Run.travel (i:=i) (j:=j) g
        let trail : Trail s true := ⟨idx,trip.2,by
          obtain ⟨f,mark,path⟩ := p.trail.valid
          rw [init] at path
          exact ⟨f,mark,path.trans trip.1.path⟩⟩
        let q : Frame s := ⟨trail,b.val,b.property,core.val,core.property⟩
        let next : Cursor s := ⟨dest.val,r,true,false,by
          obtain ⟨past,checked,first,_⟩ := c.ok
          obtain ⟨more,v⟩ := trip.1.forward
          have ex : c.x = atPoint s w i := by rw [funext ok.2.2.2,ea]; rfl
          have le := (halfLe r c.cap).mpr (Int.min_le_left ..)
          rw [ex] at checked
          rw [dest.property,et]
          refine ⟨past ++ more,?_,first_appendD ?_ more,by simp⟩
          · rw [advance_appendD (advance_shrinkD le checked)]; exact v
          · simpa only [base.2.2.2.2.2.2,ite_true] using first⟩
        return (next,q,m)
  none

def verify (s : Stmt) (records : List Record) (wire : Rat → Rat) :
    Except String {r : Rat // Query (fullGraph s true) ∧ AcceptedTubeD s r} := do
  let y := s.axes[0]!
  let first ← star s 0
  let v := center (anchor s 0)
  let mut rad := margin (anchor s 0) v (margin first.t (pin s 0) (2^1331))
  let mut c ← extend (start s) first v (limit rad) true
  let mut prev : Option (Frame s × Lane s) := none
  for recd in records do
    unless recd.word < s.words.size && max recd.first recd.last ≤ (y.full.b-y.full.a).toNat do
      throw "range"
    for idx in [:recd.distance + 1] do
      let j := y.full.a + Int.ofNat (recd.offset idx)
      let q ← frame s (prev.map Prod.fst) (code s.words.size j recd.word)
      let a := room q
      let u := center a.t
      rad := margin a.t u rad
      if let some (p,old) := prev then
        let meet : RankView s := ⟨fun i => max (old.t.lo i) (a.t.lo i),
          fun i => min (old.t.hi i) (a.t.hi i)⟩
        let z := center meet
        let mut normal := none
        for i in List.finRange (Dim s) do
          if meet.lo i == meet.hi i then normal := some i
          else rad := min rad (z i - 2*meet.lo i)
        match normal with
        | none => c ← extend c old z (limit rad)
        | some n =>
          let l := fun i => if i == n then c.x i else z i
          let r := (memo fun i => if i == n then u i else z i).val
          let g ← if l n < r n then gate p q n else gate q p n
          c ← extend c old l (limit rad)
          c ← push c g r (limit rad)
      c ← extend c a u (limit rad)
      prev := some (q,a)
      if idx == 0 && recd.distance > 3 then
        if let some (next,last,m) := jump c q recd.word j (y.full.a + Int.ofNat recd.last) rad then
          c := next
          rad := m
          prev := some (last,room last)
          break
  let some (last,a) := prev | throw "empty"
  if stop : marked s true last.trail.last 1 then
    let final ← star s 1
    let dest := pin s 1
    let w := center (anchor s 1)
    rad := margin (anchor s 1) w (margin final.t dest rad)
    c ← extend c a w (limit rad)
    c ← extend c final dest (limit rad) true
    let r := wire (Dyadic.toRat ⟨rad,1078⟩)
    if ok : 0 < r ∧ r ≤ Dyadic.toRat ⟨c.cap,1075⟩ ∧ c.seen ∧ c.last ∧ ∀ i, c.x i = dest i then
      have bound : r ≤ half c.cap := by rw [Dyadic.halfValue] at ok; exact ok.2.1
      return ⟨r,trail_queryD last.trail stop,
        accepted c r ok.1 bound ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2⟩
    else throw "radius"
  else throw "end"

public theorem verify_refines {records : List Record} {wire : Rat → Rat} {radius : Rat}
    (h : (verify s records wire).map Subtype.val = .ok radius) :
    AcceptedTubeD s radius := by
  cases eq : verify s records wire with
  | error msg => rw [eq] at h; contradiction
  | ok val => rw [eq] at h; cases h; exact val.property.2
end RN.Route.Fast
