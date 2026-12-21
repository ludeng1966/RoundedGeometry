import GuardFront

/-! Continuous clips. A closed box endpoint may belong to an even
rank whose intersection with the box is just that point. The two
tracks must then use different tests. -/
open Lean.Grind Std RN Unified
namespace Wiring.Phase.Guards.Clip
open Wiring.RealAxis
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {F : Rank.Format} {δ L U : K} {A : Axis} {l h : Int}

def strip (δ : K) (F : Rank.Format) (L U : K) (l h : Int) (x : K) :=
  L ≤ x ∧ x ≤ U ∧ ∃ i, l ≤ i ∧ i ≤ h ∧ Cell δ F i x

def live (σ : Bool) (s : K → Prop) :=
  if σ then ∃ x y, s x ∧ s y ∧ x < y else ∃ x, s x

structure Box (δ : K) (F : Rank.Format) (L U : K) (A : Axis) : Prop where
  positive : 0 < δ
  ordered : L ≤ U
  left : Cell δ F A.a L
  right : Cell δ F A.b U

theorem middle {a b c d : K} (ac : a < c) (ad : a < d) (bc : b < c) (bd : b < d) :
    ∃ x : K, a < x ∧ b < x ∧ x < c ∧ x < d := by
  by_cases ab : a ≤ b
  · by_cases cd : c ≤ d
    · exact ⟨(b+c)/2,by grind⟩
    exact ⟨(b+d)/2,by grind⟩
  by_cases cd : c ≤ d
  · exact ⟨(a+c)/2,by grind⟩
  exact ⟨(a+d)/2,by grind⟩

/-- Every interior point of a contiguous rank range belongs to a
rank of that range, including a tie at an internal wall. -/
theorem interior_rank (d : 0 < δ) (ord : l ≤ h) {x : K}
    (a : wall δ F (l-1) < x) (b : x < wall δ F h) :
    ∃ i, l ≤ i ∧ i ≤ h ∧ Cell δ F i x := by
  generalize e : (h-l).toNat = n
  induction n generalizing h with
  | zero => exact ⟨l,by omega,ord,Or.inl a,Or.inl (by rwa [show l=h by omega])⟩
  | succ n ih =>
    by_cases u : x < wall δ F (h-1)
    · obtain ⟨i,v,m,c⟩ := ih (h:=h-1) (by omega) u (by omega)
      exact ⟨i,v,by omega,c⟩
    by_cases v : wall δ F (h-1) < x
    · exact ⟨h,ord,by omega,Or.inl v,Or.inl b⟩
    have t : x = wall δ F (h-1) := by grind
    by_cases z : h%2=0
    · exact ⟨h,ord,by omega,Or.inr ⟨t.symm,(Rank.parity _ _).mpr z⟩,Or.inl b⟩
    exact ⟨h-1,by omega,by omega,Or.inl (by rw [t]; exact skips d F (by omega)),
      Or.inr ⟨t,(Rank.parity _ _).mpr (by omega)⟩⟩

theorem nonempty (q : Box δ F L U A) (lo : A.a ≤ l) (hi : h ≤ A.b) :
    live false (strip δ F L U l h) ↔ l ≤ h := by
  change (∃ x, strip δ F L U l h x) ↔ _
  constructor
  · rintro ⟨_,_,_,i,a,b,_⟩; omega
  intro ord
  by_cases a : l=A.a
  · exact ⟨L,by grind,q.ordered,l,by omega,ord,a.symm ▸ q.left⟩
  by_cases b : h=A.b
  · exact ⟨U,q.ordered,by grind,h,ord,by omega,b.symm ▸ q.right⟩
  have v := monotone q.positive F (show A.a ≤ l-1 by omega)
  have w := monotone q.positive F (show l ≤ A.b-1 by omega)
  have p := q.left.2; have r := q.right.1
  have z := around q.positive F l
  have := q.positive
  exact ⟨centre δ F l,by grind,by grind,l,by omega,ord,.inl (by grind),.inl (by grind)⟩

theorem positive_width (q : Box δ F L U A) (lo : A.a ≤ l) (hi : h ≤ A.b) :
    live true (strip δ F L U l h) ↔ l ≤ h ∧ L < U ∧
      (l = A.b → wall δ F (A.b-1) < U) ∧ (h = A.a → L < wall δ F A.a) := by
  change (∃ x y, strip δ F L U l h x ∧ strip δ F L U l h y ∧ x < y) ↔ _
  constructor
  · rintro ⟨x,y,⟨xl,xr,i,ai,bi,c⟩,⟨yl,yr,j,aj,bj,d⟩,xy⟩
    refine ⟨by omega,by grind,?_,?_⟩
    · intro e
      have t := c.1
      rw [show i=A.b by omega] at t
      grind
    intro e
    have t := d.2
    rw [show j=A.a by omega] at t
    grind
  rintro ⟨ord,width,a,b⟩
  have v : wall δ F (l-1) < U := by
    by_cases t : l=A.b
    · rw [t]; exact a t
    have := skips q.positive F (show l-1 < A.b-1 by omega)
    have := q.right.1
    grind
  have w : L < wall δ F h := by
    by_cases t : h=A.a
    · rw [t]; exact b t
    have := skips q.positive F (show A.a < h by omega)
    have := q.left.2
    grind
  have z := skips q.positive F (show l-1<h by omega)
  obtain ⟨y,ly,ay,yu,yb⟩ := middle width w v z
  obtain ⟨x,lx,ax,xy,_⟩ := middle ly w ay z
  exact ⟨x,y,⟨by grind,by grind,interior_rank q.positive ord ax (by grind)⟩,
    ⟨by grind,by grind,interior_rank q.positive ord ay yb⟩,xy⟩

/-- The two face tests are occupied at the original track and require
positive remaining width on the interior track. -/
theorem singleton_face (q : Box δ F L U A) (t : L = wall δ F A.a) :
    live false (strip δ F L U A.a A.a) ∧ ¬ live true (strip δ F L U A.a A.a) := by
  have := A.valid
  rw [nonempty q (by omega) (by omega),positive_width q (by omega) (by omega)]
  grind

theorem cmp_le (i j : Int) : cmp i j ≤ 0 ↔ i ≤ j := by unfold cmp; omega
theorem cmp_gap (i j : Int) : cmp i j = -1 ↔ i+1 = j := by unfold cmp; omega

def recorded {g : Input} (s : g.Table) (u v : g.Key) (σ : Bool)
    (width lower upper : Prop) : Prop :=
  s.2.2.2 u v ≤ 0 ∧ (σ = true → width ∧
    ((s.2.2.1 u).2.2 = true → lower) ∧ ((s.2.2.1 v).2.1 = true → upper))

theorem read_live {g : Input} {u v : g.Key} (q : Box δ g.fmt L U A)
    (a : u.1.val.axis = A) (b : v.1.val.axis = A) (j : Nat)
    (low : A.a ≤ g.read j u) (high : g.read j v ≤ A.b) (σ : Bool) :
    recorded (g.seam j) u v σ (L < U) (wall δ g.fmt (A.b-1) < U) (L < wall δ g.fmt A.a) ↔
      live σ (strip δ g.fmt L U (g.read j u) (g.read j v)) := by
  cases σ
  · rw [nonempty q low high]
    simp [recorded,Input.seam,a,b,cmp_le]
  rw [positive_width q low high]
  simp [recorded,Input.seam,a,b,cmp_le]

end Wiring.Phase.Guards.Clip
