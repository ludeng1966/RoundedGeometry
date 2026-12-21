import SpanDAG
import ClippedCells

/-! Ticks are half a subnormal spacing. A lower cut is one above
the last rank on the left of its predecessor wall. An upper cut is
the last rank on the left of its own wall. Sentinel ranks are allowed. -/
namespace Wiring.Phase.Guards
open Rank
variable {F : Format} {x y z i j : Int}

/-- Return the first false position (or the right endpoint) and the
number of probes. No monotonicity is needed by the implementation. -/
def bisect (p : Nat → Bool) : Nat → Nat → Nat → Nat × Nat
  | 0, l, _ => (l,0)
  | k+1, l, u =>
    if l < u then
      let m := (l+u)/2
      let a := if p m then bisect p k (m+1) u else bisect p k l m
      (a.1,a.2+1)
    else (l,0)

theorem bisect_ok (p : Nat → Bool) (k l u : Nat) (ord : l ≤ u) (width : u-l < 2^k)
    (mono : ∀ a b, l ≤ a → a ≤ b → b < u → p b = true → p a = true) :
    let v := bisect p k l u
    l ≤ v.1 ∧ v.1 ≤ u ∧ v.2 ≤ k ∧
    ∀ i, l ≤ i → i < u → (i < v.1 ↔ p i = true) := by
  induction k generalizing l u with
  | zero =>
    rw [Nat.pow_zero] at width
    simp only [bisect]; exact ⟨by omega,by omega,by omega,fun i a b => by omega⟩
  | succ k ih =>
    rw [Nat.pow_succ] at width
    by_cases h : l < u
    · let m := (l+u)/2
      have lm : l ≤ m := by unfold m; omega
      have um : m < u := by unfold m; omega
      rw [bisect,ite_eq_left h]
      cases e : p m with
      | false =>
        obtain ⟨a,b,c,f⟩ := ih l m lm (by unfold m; omega)
          (fun i j s t v => mono i j s t (by omega))
        simp only [show (l+u)/2 = m from rfl,e,Bool.false_eq_true,↓reduceIte]
        refine ⟨a,by omega,by omega,?_⟩
        intro i v w
        by_cases g : i < m
        · exact f i v g
        have no : p i ≠ true := fun ok => Bool.false_ne_true (e.symm.trans
          (mono _ _ lm (by omega) w ok))
        exact ⟨fun h => by omega,fun t => False.elim (no t)⟩
      | true =>
        obtain ⟨a,b,c,f⟩ := ih (m+1) u um (by unfold m; omega)
          (fun i j s t v => mono i j (by omega) t v)
        simp only [show (l+u)/2 = m from rfl,e,↓reduceIte]
        refine ⟨by omega,b,by omega,?_⟩
        intro i v w
        by_cases g : m < i
        · exact f i g w
        exact ⟨fun _ => mono _ _ v (by omega) um e,fun _ => by omega⟩
    simp only [bisect,ite_eq_right h]; exact ⟨by omega,by omega,by omega,fun i a b => by omega⟩

def steps (n : Nat) := n.log2 + 1

theorem prefix_ok (p : Nat → Bool) (n : Nat)
    (mono : ∀ a b, a ≤ b → b < n → p b = true → p a = true) :
    let v := bisect p (steps n) 0 n
    v.1 ≤ n ∧ v.2 ≤ steps n ∧ ∀ i, i < n → (i < v.1 ↔ p i = true) := by
  obtain ⟨_,a,b,f⟩ := bisect_ok p (steps n) 0 n (by omega)
    (by rw [Nat.sub_zero]; exact Nat.lt_log2_self) (fun i j _ => mono i j)
  exact ⟨a,b,fun i => f i (by omega)⟩

structure Axis where
  a : Int
  b : Int
  valid : a ≤ b
  deriving DecidableEq

structure Rule where
  axis : Axis
  w : Int
  bump : Bool
  deriving DecidableEq

def Axis.len (A : Axis) := (A.b+1-A.a).toNat
def lo (A : Axis) (r : Int) : Rule := ⟨A,r-1,true⟩
def hi (A : Axis) (r : Int) : Rule := ⟨A,r,false⟩

def fast (F : Format) (i : Int) : Int :=
  let m : Int := (sig F i.natAbs : Int) * 2^(i.natAbs / B F - 1)
  if i<0 then -m else m

theorem fast_eq (F : Format) (i : Int) : fast F i = val F i := by
  simp only [fast,val,encoding,Int.natCast_mul,Int.natCast_pow]; rfl

def tick (F : Format) (i : Int) := 2*fast F i

theorem tick_mono (F : Format) (h : i ≤ j) : tick F i ≤ tick F j := by
  by_cases e : i=j
  · rw [e]; exact Int.le_refl _
  have := increasing F (d:=1) (by decide) i j (by omega)
  simp only [Rank.center,tick,fast_eq,Int.ofNat_one,Int.mul_one] at *
  omega

def threshold (F : Format) (w : Int) :=
  fast F w + fast F (w+1) + if w%2=0 then 1 else 0

theorem threshold_eq (F : Format) (w : Int) :
    threshold F w = wall F 1 w + if w%2=0 then 1 else 0 := by
  simp [threshold,fast_eq,wall]

def inspect (F : Format) (c : Rule) (y : Int) (k : Nat) :=
  decide (y + tick F (c.axis.a+k) < threshold F c.w)

def locate (F : Format) (c : Rule) (y : Int) :=
  bisect (inspect F c y) (steps c.axis.len) 0 c.axis.len

def last (F : Format) (c : Rule) (y : Int) : Int :=
  c.axis.a + (locate F c y).1 - 1

def rankAt (F : Format) (c : Rule) (y : Int) : Int :=
  last F c y + c.bump.toNat

theorem locate_ok (F : Format) (c : Rule) (y : Int) :
    (locate F c y).2 ≤ steps c.axis.len ∧
    c.axis.a - 1 ≤ last F c y ∧ last F c y ≤ c.axis.b ∧
    ∀ i, c.axis.a ≤ i → i ≤ c.axis.b →
      (i ≤ last F c y ↔ y + tick F i < threshold F c.w) := by
  have mono : ∀ i j, i ≤ j → j < c.axis.len →
      inspect F c y j = true → inspect F c y i = true := by
    intro a b le _ t
    simp only [inspect,decide_eq_true_eq] at t ⊢
    have := tick_mono F (i:=c.axis.a+a) (j:=c.axis.a+b) (by omega)
    omega
  obtain ⟨a,b,m⟩ := prefix_ok _ _ mono
  change (locate F c y).1 ≤ c.axis.len at a
  have len : (c.axis.len:Int) = c.axis.b+1-c.axis.a := by
    have := c.axis.valid; unfold Axis.len; omega
  refine ⟨b,by unfold last; omega,by unfold last; omega,?_⟩
  intro i u v
  have h := m (i-c.axis.a).toNat (by omega)
  simp only [inspect,decide_eq_true_eq,show c.axis.a+↑(i-c.axis.a).toNat=i by omega] at h
  rw [← h]; unfold last locate; omega

theorem range (F : Format) (c : Rule) (y : Int) :
    c.axis.a-1 ≤ rankAt F c y ∧ rankAt F c y ≤ c.axis.b+1 := by
  obtain ⟨_,l,u,_⟩ := locate_ok F c y
  unfold rankAt; cases c.bump <;> simp <;> omega

theorem anti (F : Format) (c : Rule) (h : x ≤ y) : rankAt F c y ≤ rankAt F c x := by
  obtain ⟨_,l,_,p⟩ := locate_ok F c x
  obtain ⟨_,_,u,q⟩ := locate_ok F c y
  unfold rankAt
  by_cases e : c.axis.a ≤ last F c y
  · have := (q _ e u).mp (Int.le_refl _)
    have := (p _ e u).mpr (by omega)
    omega
  omega

theorem active (F : Format) (c : Rule) (l : x ≤ y) :
    rankAt F c x ≠ rankAt F c y ↔
      ∃ u v, x ≤ u ∧ u ≤ v ∧ v ≤ y ∧ rankAt F c u ≠ rankAt F c v := by
  refine ⟨fun h => ⟨x,y,by omega,l,by omega,h⟩,?_⟩
  rintro ⟨u,v,a,b,d,e⟩
  have := anti F c a; have := anti F c b; have := anti F c d; omega

/-- The same search works even on a clipped-out guard or at overflow. -/
theorem cuts_iff (F : Format) (A : Axis) (l u y : Int) (a : A.a ≤ i) (b : i ≤ A.b) :
    rankAt F (lo A l) y ≤ i ∧ i ≤ rankAt F (hi A u) y ↔
      span F 1 l u (y+tick F i) := by
  have t := (locate_ok F (lo A l) y).2.2.2 i a b
  have s := (locate_ok F (hi A u) y).2.2.2 i a b
  simp only [rankAt,lo,hi,Bool.toNat_true,Bool.toNat_false,threshold_eq,span,parity,
    Int.natCast_zero,Int.natCast_one] at t s ⊢
  split at t <;> split at s <;> omega

theorem real_guard_iff {K : Type} [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
    [Lean.Grind.Field K] [Lean.Grind.OrderedRing K] {δ : K} (d : 0 < δ)
    (F : Format) (A : Axis) (l u y : Int) (ord : l ≤ u) (a : A.a ≤ i) (b : i ≤ A.b) :
    (rankAt F (lo A l) (tick F y) ≤ i ∧ i ≤ rankAt F (hi A u) (tick F y)) ↔
    ∃ k, l ≤ k ∧ k ≤ u ∧ RealAxis.Cell δ F k
      (RealAxis.centre δ F y + RealAxis.centre δ F i) := by
  rw [cuts_iff F A l u _ a b]
  simp only [RealAxis.real_sum d,tick,fast_eq,← Int.mul_add]
  exact (Rank.union F (by decide) l u _ ord).symm

end Wiring.Phase.Guards
