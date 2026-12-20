import FacetPaths
open Lean.Grind Std RN Wiring
namespace Margin
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S T : VecD K d → Prop} {x y z : VecD K d} {e r t : K} {σ : Bool}
variable {X : Type} {A : X → Prop} {E : X → X → Prop} {p q : X}
variable {C : Products X K d}
namespace Products

private theorem avoid_list (T : Space X) (B : Y → X → Prop) (L : List Y) (p : X) :
    ∃ U, T.nh p U ∧ ∀ q, U q → ∀ y ∈ L, B y q → T.closure (B y) p := by
  induction L with
  | nil => exact ⟨_,T.all _,by simp⟩
  | cons b L ih =>
    obtain ⟨U,a,u⟩ := ih
    by_cases e : T.closure (B b) p
    · refine ⟨U,a,?_⟩
      intro q v y m h
      rcases List.mem_cons.mp m with rfl|t
      · exact e
      exact u _ v _ t h
    obtain ⟨V,g,r⟩ : ∃ V, T.nh p V ∧ ¬ ∃ q, V q ∧ B b q :=
      Classical.byContradiction fun no => e fun V v => Classical.byContradiction fun n => no ⟨V,v,n⟩
    refine ⟨_,T.inter _ _ _ a g,?_⟩
    intro q v y m h
    rcases List.mem_cons.mp m with rfl|t
    · exact False.elim (r ⟨q,v.2,h⟩)
    exact u _ v.1 _ t h

theorem hull_of_closure (g : C.Regular A) (a : A p)
    (h : (metricD K d).closure (C.Member p) x) : C.Hull p x := by
  intro i
  have local_ (r : K) (hr : 0 < r) : ∃ y, BallD x r y ∧ C.Member p y :=
    h _ ⟨r,hr,fun _ b => b⟩
  constructor
  · apply Classical.byContradiction; intro no
    obtain ⟨y,b,j⟩ := local_ (C.lo p i-x i) (by grind)
    have := b i; have := g.bound a j i; grind
  apply Classical.byContradiction; intro no
  obtain ⟨y,b,j⟩ := local_ (x i-C.hi p i) (by grind)
  have := b i; have := g.bound a j i; grind

/-- The finite family can be exponential. No bounded path length or
explicit enumeration is needed to establish the absence of shortcuts. -/
theorem chains_of_contacts (g : C.Regular A) (finite : FiniteOn A)
    (raw : ∀ p q, A p → A q → ∀ x, C.Hull p x → C.Hull q x → Walk E A p q) :
    C.Chains A E := by
  classical
  intro p q a b x y m n same
  obtain ⟨L,all⟩ := finite
  let Red := fun z => ∃ v, A v ∧ C.Member v z ∧ Walk E A p v
  let ink := fun z => if Red z then (1:Nat) else 0
  have loc : (metricD K d).localColor (C.Region A) ink := by
    rintro w ⟨u,s,t⟩
    obtain ⟨U,l,h⟩ := avoid_list (metricD K d) C.Member L w
    refine ⟨U,l,?_⟩
    rintro z dz ⟨v,r,j⟩
    have yz (k) (gk : A k) (ck : C.Member k z) :=
      hull_of_closure g gk (h z dz k (all k gk) ck)
    have e : Red z ↔ Red w := by
      constructor
      · rintro ⟨k,o,i,c⟩
        exact ⟨u,s,t,c.join (raw k u o s w (yz k o i) (g.bound s t))⟩
      rintro ⟨k,o,i,c⟩
      exact ⟨v,r,j,c.join (raw k v o r w (g.bound o i) (yz v r j))⟩
    simp only [ink,e]
  have eq := same.colours ink loc
  have r : Red x := ⟨p,a,m,.point a⟩
  have t : Red y := by
    apply Classical.byContradiction
    intro u; simp [ink,r,u] at eq
  obtain ⟨k,s,h,w⟩ := t
  exact w.join (raw k q s b y (g.bound s h) (g.bound b n))

end Products
end Margin
