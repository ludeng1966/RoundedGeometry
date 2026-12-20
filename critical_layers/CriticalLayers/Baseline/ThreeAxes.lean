import ClippedCells
open Lean.Grind Std RN Margin
namespace Wiring.Frame
open Pillar
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {f : Formula} {δ e : K} {p q : Site} {x y : VecD K 3}
variable {A : Site → Prop} {ws : List Word} {σ : Bool}

def triple {X : Type} (a b c : X) (i : Fin 3) := if i = 0 then a else if i = 1 then b else c
theorem each {P : Fin 3 → Prop} (h : P 0) (g : P 1) (u : P 2) : ∀ i, P i := by
  intro i
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> assumption

def coords (f : Formula) (p : Site) : VecD Int 3 :=
  triple (anchorRank f p.k) (rank f p.x) (rank f (zInput f p.z))
def first (f : Formula) : VecD Int 3 :=
  coords f ⟨scale f.n/2, farL f,-ticks f/16⟩
def last (f : Formula) : VecD Int 3 :=
  coords f ⟨3*scale f.n/2-1, xHi f,ticks f/16⟩

def fromCoords (f : Formula) (v : VecD Int 3) : Site :=
  ⟨v 0 - anchorRank f 0, v 1 + block f (baseExp f), v 2 - rank f (zInput f 0)⟩

theorem from_to (f : Formula) (p : Site) : fromCoords f (coords f p) = p := by
  cases p
  simp [fromCoords,coords,triple,rank,zInput,anchorRank]
  <;> omega

theorem to_from (f : Formula) (v : VecD Int 3) : coords f (fromCoords f v) = v := by
  funext i
  refine each (P:=fun j => coords f (fromCoords f v) j = v j) ?_ ?_ ?_ i <;>
    simp [fromCoords,coords,triple,rank,zInput,anchorRank] <;> omega

def InRanges (f : Formula) (v : VecD Int 3) :=
  ∀ i, first f i ≤ v i ∧ v i ≤ last f i

theorem range_iff : InRanges f (coords f p) ↔ Box f p := by
  have t := tick_mod f
  constructor
  · intro u
    have a := u 0; have b := u 1; have c := u 2
    simp only [first,last,coords,triple,show (1:Fin 3) ≠ 0 by decide,
      show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,↓reduceIte,rank,zInput,anchorRank] at a b c
    unfold Box Anchor Vertical; omega
  intro h
  unfold Box Anchor Vertical at h
  apply each <;> simp [first,last,coords,triple,rank,zInput,anchorRank] <;> omega

theorem strict_ranges (f : Formula) : ∀ i, first f i < last f i := by
  have m := tick_size f
  have := scale_mod f.n
  have := block_mono f (i:=2) (j:=exponent f.n) (by unfold exponent; omega)
  apply each <;> simp [first,last,coords,triple,anchorRank,rank,zInput,farL,xHi] <;> omega

theorem all_finite (b : Box f p) :
    ∀ i, -(Rank.K (format f):Int) < coords f p i ∧ coords f p i < (Rank.K (format f):Int) := by
  have h := input_ranks b
  apply each
  · change _ < anchorRank f p.k ∧ anchorRank f p.k < _; omega
  · change _ < rank f p.x ∧ rank f p.x < _; omega
  change _ < rank f (zInput f p.z) ∧ rank f (zInput f p.z) < _; omega

theorem contact_iff (f : Formula) (p q : Site) :
    (∀ i, Next (coords f p i) (coords f q i)) ↔ Touch p q := by
  constructor
  · intro h
    have := h 0; have := h 1; have := h 2
    simp [Touch,Next,coords,triple,anchorRank,rank,zInput] at *; omega
  intro h
  unfold Touch Next at h
  apply each <;> simp [Next,coords,triple,anchorRank,rank,zInput] <;> omega

def AxisStep (f : Formula) (p q : Site) :=
  ∃ i, coords f q i = coords f p i + 1 ∧ ∀ j, j ≠ i → coords f q j = coords f p j

theorem oriented (f : Formula) (h : Facet p q) : p = q ∨ AxisStep f p q ∨ AxisStep f q p := by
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

theorem finite_box (f : Formula) : FiniteOn (Box f) := by
  refine ⟨(intList (scale f.n/2) (3*scale f.n/2-1)).flatMap fun k =>
    (intList (farL f) (xHi f)).flatMap fun x =>
      (intList (-ticks f/16) (ticks f/16)).map fun z => Site.mk k x z,?_⟩
  intro p h
  unfold Box Anchor Vertical at h
  exact List.mem_flatMap.mpr ⟨p.k,int_mem.mpr (by omega),
    List.mem_flatMap.mpr ⟨p.x,int_mem.mpr (by omega),List.mem_map.mpr ⟨p.z,int_mem.mpr (by omega),rfl⟩⟩⟩

end Wiring.Frame
