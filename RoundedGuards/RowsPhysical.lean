import RowsBox
open Lean.Grind Std RN Margin
namespace Wiring.Rows
open Pillar
variable {f : Spec} {i j e : Nat} {a b k x y z m n : Int}
open Frame (triple each Rounds center_le)
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {δ e : K} {p q : Site} {x y : VecD K 3}
variable {A : Site → Prop} {ws : List Word} {σ : Bool}

def Allowed (f : Spec) (ws : List Word) (p : Site) :=
  Box f p ∧ ∃ w ∈ ws, Word.Accepts f p w

def coords (f : Spec) (p : Site) : VecD Int 3 :=
  triple (anchorRank f p.k) (rank f p.x) (rank f (zInput f p.z))
def first (f : Spec) : VecD Int 3 :=
  coords f ⟨0, farL f,-ticks f/16⟩
def last (f : Spec) : VecD Int 3 :=
  coords f ⟨4*(N f:Int)-1, xHi f,ticks f/16⟩

def fromCoords (f : Spec) (v : VecD Int 3) : Site :=
  ⟨v 0 - anchorRank f 0, v 1 + block f (f.prec), v 2 - rank f (zInput f 0)⟩

theorem from_to (f : Spec) (p : Site) : fromCoords f (coords f p) = p := by
  cases p
  simp [fromCoords,coords,triple,rank,zInput,anchorRank]
  <;> omega

theorem to_from (f : Spec) (v : VecD Int 3) : coords f (fromCoords f v) = v := by
  funext i
  refine each (P:=fun j => coords f (fromCoords f v) j = v j) ?_ ?_ ?_ i <;>
    simp [fromCoords,coords,triple,rank,zInput,anchorRank] <;> omega

def InRanges (f : Spec) (v : VecD Int 3) :=
  ∀ i, first f i ≤ v i ∧ v i ≤ last f i

theorem range_iff : InRanges f (coords f p) ↔ Box f p := by
  have t := tick_mod f
  constructor
  · intro u
    have a := u 0; have b := u 1; have c := u 2
    simp only [first,last,coords,triple,show (1:Fin 3) ≠ 0 by decide,
      show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,↓reduceIte,rank,zInput,anchorRank] at a b c
    unfold Box Anch Vertical; omega
  intro h
  unfold Box Anch Vertical at h
  apply each <;> simp [first,last,coords,triple,rank,zInput,anchorRank] <;> omega

theorem strict_ranges (f : Spec) : ∀ i, first f i < last f i := by
  have m := tick_size f
  have := N_pos f
  have := block_mono f (i:=2) (j:=peak f) (by have := peak_ok f; omega)
  apply each <;> simp [first,last,coords,triple,anchorRank,rank,zInput,farL,xHi] <;> omega

theorem all_finite (b : Box f p) :
    ∀ i, -(Rank.K (format f):Int) < coords f p i ∧ coords f p i < (Rank.K (format f):Int) := by
  have h := input_ranks b
  apply each
  · change _ < anchorRank f p.k ∧ anchorRank f p.k < _; omega
  · change _ < rank f p.x ∧ rank f p.x < _; omega
  change _ < rank f (zInput f p.z) ∧ rank f (zInput f p.z) < _; omega

theorem contact_iff (f : Spec) (p q : Site) :
    (∀ i, Next (coords f p i) (coords f q i)) ↔ Touch p q := by
  constructor
  · intro h
    have := h 0; have := h 1; have := h 2
    simp [Touch,Next,coords,triple,anchorRank,rank,zInput] at *; omega
  intro h
  unfold Touch Next at h
  apply each <;> simp [Next,coords,triple,anchorRank,rank,zInput] <;> omega

def AxisStep (f : Spec) (p q : Site) :=
  ∃ i, coords f q i = coords f p i + 1 ∧ ∀ j, j ≠ i → coords f q j = coords f p j

theorem oriented (f : Spec) (h : Facet p q) : p = q ∨ AxisStep f p q ∨ AxisStep f q p := by
  have ax (i : Fin 3) (a : ∀ j, j ≠ i → coords f q j = coords f p j) :
      p=q ∨ AxisStep f p q ∨ AxisStep f q p := by
    have v := (contact_iff f p q).mpr h.1 i
    unfold Next at v
    rcases (show coords f p i < coords f q i ∨ coords f p i = coords f q i ∨
        coords f q i < coords f p i by omega) with d|d|d
    · exact .inr (.inl ⟨i,by omega,a⟩)
    · have eq : coords f p = coords f q := by
        funext j
        by_cases e : j=i
        · rwa [e]
        exact (a _ e).symm
      exact .inl (by simpa only [from_to] using congrArg (fromCoords f) eq)
    exact .inr (.inr ⟨i,by omega,fun j g => (a _ g).symm⟩)
  rcases h.2 with s|s|s
  · apply ax 2; apply each <;> simp [coords,triple,s.1,s.2]
  · apply ax 1; apply each <;> simp [coords,triple,s.1,s.2]
  apply ax 0; apply each <;> simp [coords,triple,s.1,s.2]

theorem finite_box (f : Spec) : FiniteOn (Box f) := by
  refine ⟨(intList (0) (4*(N f:Int)-1)).flatMap fun k =>
    (intList (farL f) (xHi f)).flatMap fun x =>
      (intList (-ticks f/16) (ticks f/16)).map fun z => Site.mk k x z,?_⟩
  intro p h
  unfold Box Anch Vertical at h
  exact List.mem_flatMap.mpr ⟨p.k,int_mem.mpr (by omega),
    List.mem_flatMap.mpr ⟨p.x,int_mem.mpr (by omega),List.mem_map.mpr ⟨p.z,int_mem.mpr (by omega),rfl⟩⟩⟩

def cells (f : Spec) (δ : K) : Products Site K 3 where
  lo p i := RealAxis.lower δ (format f) (first f i) (coords f p i)
  hi p i := RealAxis.upper δ (format f) (last f i) (coords f p i)
  slot p i := RealAxis.Slot δ (format f) (first f i) (last f i) (coords f p i)

def probePoint (f : Spec) (δ : K) (p : Site) : VecD K 3 :=
  fun i => RealAxis.centre δ (format f) (coords f p i)

theorem regular_grid (d : 0 < δ) (f : Spec) (ws : List Word) :
    (cells f δ).Regular (Allowed f ws) := by
  refine ⟨fun _ _ _ h => RealAxis.slot_hull h,?_,?_⟩
  · intro p a i x l u
    have v := range_iff.mpr a.1 i
    exact RealAxis.slot_inside d v.1 v.2 l u
  intro p q _ _ i x xp xq y h
  have eq : coords f p i = coords f q i := RealAxis.unique d xp.2 xq.2
  simp only [cells,eq] at h ⊢; exact h

theorem grid_thick (d : 0 < δ) (h : 2*e < δ) (f : Spec) (ws : List Word) :
    (cells f δ).Thick (Allowed f ws) e := by
  intro p _ i
  have v := RealAxis.clipped_width d (format f) (strict_ranges f i) (coords f p i)
  simp only [cells]; grind

theorem grid_step (d : 0 < δ) (a : Box f p) (b : Box f q) (u : AxisStep f p q) :
    (cells f δ).Glue p q := by
  obtain ⟨i,h,k⟩ := u
  have v := RealAxis.neighbor d (format f) (range_iff.mpr a i).1 (range_iff.mpr b i).2 h
  refine ⟨i,v.1,v.2,?_⟩
  intro j t
  simp only [cells,k j t,and_self]

theorem grid_facets (d : 0 < δ) (f : Spec) (ws : List Word) :
    (cells f δ).Facets (Allowed f ws) Facet := by
  intro p q a b h
  exact (oriented f h).imp_right (Or.imp (grid_step d a.1 b.1) (grid_step d b.1 a.1))

theorem raw_meeting (d : 0 < δ) (a : Box f p) (b : Box f q)
    (s : (cells f δ).Hull p x) (t : (cells f δ).Hull q x) : Touch p q := by
  apply (contact_iff f _ _).mp
  intro i
  have u := range_iff.mpr a i
  have v := range_iff.mpr b i
  exact RealAxis.meeting d u.1 u.2 v.1 v.2 (s i) (t i)

def Faithful (f : Spec) (ws : List Word) :=
  ∀ {p q : Site}, Allowed f ws p → Allowed f ws q → Touch p q → Walk Facet (Allowed f ws) p q

theorem grid_chains (d : 0 < δ) (h : Faithful f ws) :
    (cells f δ).Chains (Allowed f ws) Facet :=
  Products.chains_of_contacts (regular_grid d f ws) ((finite_box f).sub (fun _ t => t.1))
    (fun _ _ a b _ u v => h a b (raw_meeting d a.1 b.1 u v))

def BetweenOutputs (f : Spec) (δ : K) (I : Interval) (x : K) :=
  ∃ j, Rounds δ (format f) x j ∧
    RealAxis.centre δ (format f) (rank f I.lo) ≤ RealAxis.centre δ (format f) j ∧
    RealAxis.centre δ (format f) j ≤ RealAxis.centre δ (format f) (rank f I.hi)

def Takes (f : Spec) (δ : K) (w : Word) (v : VecD Int 3) :=
  let c := RealAxis.centre δ (format f)
  BetweenOutputs f δ w.horiz (c (v 0) + c (v 1)) ∧
  BetweenOutputs f δ w.vert (c (v 0) + c (v 2))

/-- Original physical set. Both sums use the same rounded anchor.
The three inputs are arbitrary field elements in the clipped box.
An overflow cannot witness any of the finite comparisons. -/
def Physical (f : Spec) (δ : K) (ws : List Word) (x : VecD K 3) :=
  (∀ i, RealAxis.InClip δ (format f) (first f i) (last f i) (x i)) ∧
  ∃ v : VecD Int 3, (∀ i, Rounds δ (format f) (x i) (v i)) ∧
    ∃ w ∈ ws, Takes f δ w v

theorem center_le (d : 0 < δ) (F : Rank.Format) (i j : Int) :
    RealAxis.centre δ F i ≤ RealAxis.centre δ F j ↔ i ≤ j := by
  have lt (a b : Int) (h : a < b) : RealAxis.centre δ F a < RealAxis.centre δ F b := by
    apply RealAxis.embed_pos d
    have m := Rank.increasing F (d:=1) (by decide) a b h
    simp only [Rank.center,Int.ofNat_one,Int.mul_one] at m; omega
  rcases (show i<j ∨ i=j ∨ j<i by omega) with h|h|h
  · have := lt i j h; grind
  · rw [h]; grind
  have := lt j i h; grind

theorem exact_output (d : 0 < δ) {I : Interval} (g : I.Good f) (k x : Int) :
    BetweenOutputs f δ I (RealAxis.centre δ (format f) (anchorRank f k) +
      RealAxis.centre δ (format f) (rank f x)) ↔ Interval.Uses f k x I := by
  rw [Interval.Uses,finite_guard g.2.1]
  simp only [BetweenOutputs,Rounds,RealAxis.real_sum d,center_le d,sum,val,
    Int.add_comm (Rank.val (format f) (rank f x))]
  constructor
  · rintro ⟨j,⟨_,m⟩,l,u⟩; exact ⟨j,l,u,m⟩
  rintro ⟨j,l,u,m⟩
  have := g.1; have := g.2.2
  exact ⟨j,⟨⟨by omega,by omega⟩,m⟩,l,u⟩

theorem takes_iff (d : 0 < δ) {w : Word} (u : w.Good f) (p : Site) :
    Takes f δ w (coords f p) ↔ Word.Accepts f p w :=
  and_congr (exact_output d u.1 p.k p.x) (exact_output d u.2 p.k (zInput f p.z))

theorem physical_grid (d : 0 < δ) (g : ∀ w ∈ ws, w.Good f) :
    Physical f δ ws = (cells f δ).Region (Allowed f ws) := by
  funext x
  apply propext
  constructor
  · rintro ⟨inside,v,round,w,h,u⟩
    let p := fromCoords f v
    have eq : coords f p = v := to_from _ _
    have mem : (cells f δ).Member p x := by
      intro i
      simp only [cells,eq]; exact ⟨inside i,(round i).2⟩
    have box : Box f p := range_iff.mp (fun i => RealAxis.slot_idx d (mem i))
    rw [← eq] at u
    exact ⟨p,⟨box,w,h,(takes_iff d (g _ h) _).mp u⟩,mem⟩
  rintro ⟨p,⟨box,w,h,u⟩,mem⟩
  refine ⟨fun i => (mem i).1,coords f p,?_,w,h,(takes_iff d (g _ h) _).mpr u⟩
  intro i
  have := all_finite box i
  exact ⟨⟨by omega,by omega⟩,(mem i).2⟩


def region (K : Type) [LE K] [LT K] [Field K] (f : Spec) (ws : List Word) (σ : Bool) :=
  Erode (Physical f ((1:K) / (2:K)^(2*f.prec+1)) ws) σ 0

theorem grid_count (complete : CompleteD K) (d : 0 < δ) (g : ∀ w ∈ ws, w.Good f)
    (v : Faithful f ws) (σ : Bool) {n : Nat} (c : Count (Allowed f ws) (Walk Facet (Allowed f ws)) n) :
    Components (Erode (Physical f δ ws) σ 0) n := by
  rw [physical_grid d g]
  exact Products.count_transfer complete (regular_grid d f ws) (grid_facets d f ws)
    (grid_chains d v) (by grind) (grid_thick d (by grind) f ws) σ c

end Wiring.Rows
