import CriticalLayers.Bipartite

/-! The three graph regimes and a complete list of component roots
in each. Every right vertex is a root at the critical radius. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring Margin
namespace Station
variable {P Q J : Type} [DecidableEq P] [DecidableEq Q] [DecidableEq J]
variable {n m d : Nat} {f : P → Q} {G : Net (P ⊕ Q) J} {r : K}

variable {i j : P ⊕ Q}

section logic
omit [DecidableEq P] [DecidableEq Q] [DecidableEq J]

omit [LE K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Fans.lower (h : Fans G f) (p : P) (q : Q) (lt : r < rho K G.inside) :
    Linked G r i j := by
  have step (v : P) (w : Q) : Linked G r (.inl v) (.inr w) :=
    .step trivial trivial ⟨(h.edges _ _).mpr trivial,.inl lt⟩
  cases i with
  | inl x =>
    cases j with
    | inl y => exact (step x q).join (step y q).rev
    | inr y => exact step x y
  | inr x =>
    cases j with
    | inl y => exact (step y x).rev
    | inr y => exact (step p x).rev.join (step p y)

theorem Fans.root (h : Fans G f) (K : Type) [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [Field K] [OrderedRing K] (i : P ⊕ Q) :
    Linked G (rho K G.inside) i (.inr (colour f i)) := by
  cases i with
  | inl v =>
    exact .step trivial trivial ⟨(h.edges _ _).mpr trivial,
      .inr ⟨rfl,(h.live (.inl v) (.inr (f v)) trivial).mpr rfl⟩⟩
  | inr w => exact .point trivial

theorem Fans.middle (h : Fans G f) (K : Type) [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [Field K] [OrderedRing K] (i j : P ⊕ Q) :
    Linked G (rho K G.inside) i j ↔ colour f i = colour f j := by
  constructor
  · intro w
    apply w.const (colour f)
    rintro a b _ _ ⟨e,l|⟨_,m⟩⟩
    · grind
    exact (h.live _ _ ((h.edges _ _).mp e)).mp m
  intro eq
  have u := h.root K i
  rw [eq] at u
  exact u.join (h.root K j).rev

theorem upper_iff {V : Type} {G : Net V J} {i j : V} (gt : rho K G.inside < r) :
    Linked G r i j ↔ i = j := by
  constructor
  · intro w
    exact w.const id (by rintro a b _ _ ⟨_,e⟩; grind)
  rintro rfl
  exact .point trivial

theorem Fans.all_links (h : Fans G f) (p : P) (q : Q) (i j : P ⊕ Q) (r : K) :
    Linked G r i j ↔ (i = j ∨ r < rho K G.inside ∨
      r = rho K G.inside ∧ colour f i = colour f j) := by
  by_cases l : r < rho K G.inside
  · exact iff_of_true (h.lower p q l) (.inr (.inl l))
  by_cases m : r = rho K G.inside
  · subst r; rw [h.middle]; grind
  rw [upper_iff (by grind)]
  grind

omit [LE K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Fans.reps_lower (h : Fans G f) (p : P) (q : Q) (lt : r < rho K G.inside) :
    Reps (fun _ => True) (Linked G r) [.inl p] :=
  ⟨by simp,fun _ _ => ⟨.inl p,by simp,h.lower p q lt⟩,by simp⟩

theorem Fans.reps_middle (h : Fans G f) (K : Type) [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [Field K] [OrderedRing K] (B : Deck Q m) :
    Reps (fun _ => True) (Linked G (rho K G.inside)) (B.all.map Sum.inr) := by
  refine ⟨by simp,fun v _ => ⟨_,List.mem_map.mpr ⟨_,B.full _,rfl⟩,h.root K v⟩,?_⟩
  exact List.pairwise_map.mpr (B.once.imp fun {a b} ne w => ne ((h.middle K (.inr a) (.inr b)).mp w))

theorem reps_upper {V : Type} {G : Net V J} (gt : rho K G.inside < r) (A : Deck V n) :
    Reps (fun _ => True) (Linked G r) A.all :=
  ⟨by simp,fun i _ => ⟨i,A.full _,.point trivial⟩,A.once.imp fun {_ _} ne w =>
    ne ((upper_iff gt).mp w)⟩

end logic

theorem Fans.physical_matrix (h : Fans G f) (complete : CompleteD K)
    (p : P) (q : Q) (L : Layout (P ⊕ Q) J n m) (i j : P ⊕ Q) (n0 : 0 ≤ r) :
    ArcD (SafeMargin (makeProgram L G).Region r) (embedPointD (probe L G i))
      (embedPointD (probe L G j)) ↔
      r ≤ 3 ∧ (i = j ∨ r < rho K G.inside ∨
        r = rho K G.inside ∧ colour f i = colour f j) := by
  rw [physical_path complete n0,h.all_links p q]

theorem Fans.pair_spectrum (h : Fans G f) (complete : CompleteD K)
    (L : Layout (P ⊕ Q) J n m) {a b : P} (ne : a ≠ b) (n0 : 0 ≤ r) :
    ArcD (SafeMargin (makeProgram L G).Region r) (embedPointD (probe L G (.inl a)))
      (embedPointD (probe L G (.inl b))) ↔
      r < rho K G.inside ∨ r = rho K G.inside ∧ f a = f b := by
  rw [h.physical_matrix complete a (f a) L _ _ n0]
  have cap : rho K G.inside ≤ 3 := by unfold rho; split <;> grind
  simp only [Sum.inl.injEq,ne,false_or,colour,Sum.elim_inl]
  grind

end Station
end CriticalLayers
