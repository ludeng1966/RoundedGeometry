import PostPaths
namespace Wiring
open Pillar
variable {f : Formula} {j i : Nat} {a b k l z w r s : Int}
variable {G : Geometry f} {p q : Site} {u v : Port} {E : Site → Site → Prop}

abbrev Assignment := Nat → Prop

def literal (f : Formula) (e : Assignment) (c i : Nat) := e (f.variableAt c i) ↔ f.positive c i = true
def Matrix (f : Formula) (e : Assignment) := ∀ c, c < f.m → ∃ i, i < 3 ∧ literal f e c i
def assign (e : Assignment) (j : Nat) (b : Bool) : Assignment :=
  fun i => if i = j then b = true else e i

def Eval (f : Formula) : Nat → Assignment → Prop
  | 0, e => Matrix f e
  | j+1, e =>
    if f.universal j then
      Eval f j (assign e j true) ∧ Eval f j (assign e j false)
    else
      Eval f j (assign e j true) ∨ Eval f j (assign e j false)

def Truth (f : Formula) := Eval f f.n (fun _ => False)

/-- The period is 2 D_j = D_{j+1}/4. The zero lobe is strict on live
slices, because the quarter-period threshold cannot be attained there. -/
def Selected (j : Nat) (k : Int) := ∀ a : Int, scale j/2 < mag (k-a*(2*scale j))
def bits (k : Int) : Assignment := fun i => branchOne i k

theorem selected_iff (l : Live k) (j : Nat) : Selected j k ↔ idx j k % 2 = 1 := by
  have h : Selected j k ↔ ∃ s : Int, inBlock j (2*s+1) k := by
    conv => lhs; rw [l.form]
    conv => rhs; rw [l.form]
    exact odd_filter_iff j (phase k)
  rw [h]
  constructor
  · rintro ⟨s,m⟩; rw [idx_unique m]; omega
  intro odd
  exact ⟨idx j k/2,by rw [show 2*(idx j k/2)+1 = idx j k by omega]; exact l.support j⟩

theorem filter_phase (l : Live k) (j : Nat) :
    Selected j k ↔ ¬ ∃ a : Int, mag (k-a*(2*scale j)) < scale j/2 := by
  constructor
  · rintro m ⟨a,h⟩
    have := m a; omega
  intro no a
  have lt : ¬ mag (k-a*(2*scale j)) < scale j/2 := fun v => no ⟨a,v⟩
  have div := (scale_mod j).1
  have tie := (live_no_quarter_tie (j+1) (by omega) (phase k) (2*scale j) a
    (by simp [scale_step]; omega)).1
  rw [← l.form] at tie
  omega

/-- The actual row tests. A zero-filter test is on every connector.
The fourth matrix lane takes the complement of the root filter. -/
inductive Test where
  | variableBit (j : Nat) (one : Bool)
  | filterBit (j : Nat) (one : Bool)
  deriving DecidableEq

def Pass (k : Int) : Test → Prop
  | .variableBit j v => bits k j ↔ v = true
  | .filterBit j v => ¬ Selected j k ↔ v = true

def rowTests (f : Formula) : Bridge → List Test
  | .wire j g => .filterBit j false ::
      (if f.universal j then [.variableBit j g.inner] else [])
  | .lane c i => if i < 3 then [.variableBit (f.variableAt c i) (f.positive c i)]
      else [.filterBit (f.n-1) true]
  | .bottom | .top => []

/-- Interface to the one-dimensional rounding calculation. Missing ranks
are specified pointwise. No connection or component property is assumed. -/
structure Decoder (G : Geometry f) where
  loc : Int → Test → Int
  inside : ∀ k, Anchor f k → Live k → ∀ b, ValidBridge f b → ∀ t ∈ rowTests f b, ¬ Pass k t →
    west (G.lay k) b < loc k t ∧ loc k t < east (G.lay k) b
  deletes : ∀ k, Anchor f k → Live k → ∀ b, ValidBridge f b → ∀ x,
    west (G.lay k) b < x → x < east (G.lay k) b →
    (G.holes k b x ↔ ∃ t ∈ rowTests f b, ¬ Pass k t ∧ x = loc k t)

theorem Decoder.clear (d : Decoder G) (a : Anchor f k) (l : Live k)
    {b : Bridge} (v : ValidBridge f b) :
    Through (G.lay k) (G.holes k) b ↔ ∀ t ∈ rowTests f b, Pass k t := by
  constructor
  · intro through t ht
    apply Classical.byContradiction
    intro no
    obtain ⟨m,n⟩ := d.inside k a l b v t ht no
    exact through _ m n ((d.deletes k a l b v _ m n).mpr ⟨t,ht,no,rfl⟩)
  intro ok x lo hi h
  obtain ⟨t,ht,no,_⟩ := (d.deletes k a l b v _ lo hi).mp h
  exact no (ok t ht)

theorem Decoder.wire (d : Decoder G) (a : Anchor f k) (l : Live k)
    {g : Gate} (v : ValidBridge f (.wire j g)) :
    Through (G.lay k) (G.holes k) (.wire j g) ↔
      Selected j k ∧ (f.universal j = true → (bits k j ↔ g.inner = true)) := by
  rw [d.clear a l v]
  cases e : f.universal j <;> simp [rowTests,e,Pass]

theorem Decoder.lane (d : Decoder G) (a : Anchor f k) (l : Live k)
    {c : Nat} (h : c < f.m) :
    Cross (G.lay k) (G.holes k) c ↔
      (∃ i, i < 3 ∧ literal f (bits k) c i) ∨ ¬ Selected (f.n-1) k := by
  constructor
  · rintro ⟨i,hi,p⟩
    rw [d.clear a l (b:=.lane c i) ⟨h,hi⟩] at p
    by_cases t : i < 3
    · exact .inl ⟨i,t,by simpa [rowTests,t,Pass,literal] using p⟩
    exact .inr (by simpa [rowTests,t,Pass] using p)
  rintro (⟨i,t,m⟩|off)
  · refine ⟨i,by omega,(d.clear a l (b:=.lane c i) ⟨h,by omega⟩).mpr ?_⟩
    simpa [rowTests,t,Pass,literal] using m
  refine ⟨3,by omega,(d.clear a l (b:=.lane c 3) ⟨h,by omega⟩).mpr ?_⟩
  simpa [rowTests,Pass] using off

theorem Decoder.matrix (d : Decoder G) (a : Anchor f k) (l : Live k)
    (active : Selected (f.n-1) k) :
    AllCross (G.lay k) (G.holes k) ↔ Matrix f (bits k) :=
  ⟨fun h c hc => ((d.lane a l hc).mp (h c hc)).resolve_right (fun no => no active),
    fun h c hc => (d.lane a l hc).mpr (.inl (h c hc))⟩

end Wiring
