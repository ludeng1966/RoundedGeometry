import Products
open Lean.Grind Std RN Wiring
namespace Margin
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {S T : VecD K d → Prop} {x y z : VecD K d} {e r t : K} {σ : Bool}
variable {X : Type} {A : X → Prop} {E : X → X → Prop} {p q : X}
variable {C : Products X K d}
namespace Products

theorem Glue.connect (u : C.Glue p q) (g : C.Regular A)
    (he : 0 ≤ e) (h : C.Thick A e) (a : A p) (b : A q) (σ : Bool) :
    PolyD (Erode (C.Region A) σ e) (C.Mid p) (C.Mid q) := by
  obtain ⟨i,seam,covered,fixed⟩ := u
  have union (z : VecD K d) (s : ∀ j, C.lo p j < z j ∧ z j < C.hi q j) :
      C.Region A z := by
    have cross : C.slot p i (z i) ∨ C.slot q i (z i) := by
      have := s i
      by_cases left : z i < C.hi p i
      · exact .inl (g.openSlot a i _ this.1 left)
      by_cases right : C.lo q i < z i
      · exact .inr (g.openSlot b i _ right this.2)
      rw [show z i = C.hi p i by grind]; exact covered
    rcases cross with l|r
    · refine ⟨_,a,?_⟩
      intro j
      by_cases k : j = i
      · rw [k]; exact l
      exact g.openSlot a j _ (s j).1 (by rw [(fixed j k).2]; exact (s j).2)
    refine ⟨_,b,?_⟩
    intro j
    by_cases k : j = i
    · rw [k]; exact r
    exact g.openSlot b j _ (by rw [← (fixed j k).1]; exact (s j).1) (s j).2
  refine .leg ?_
  intro t lt ht z hz
  have between := between_line (C.Mid p) (C.Mid q) lt ht
  have c (j) : C.lo p j < z j ∧ z j < C.hi q j := by
    have m := h.room a j
    have n := h.room b j
    have k := between j
    have d := hz j
    by_cases c : j = i
    · subst j; grind
    have := fixed j c; grind
  split
  · exact open_box c union
  exact union z c

theorem mid_walk (g : C.Regular A) (edges : C.Facets A E)
    (he : 0 ≤ e) (h : C.Thick A e) (σ : Bool) (w : Walk E A p q) :
    PolyD (Erode (C.Region A) σ e) (C.Mid p) (C.Mid q) := by
  induction w with
  | point a => exact .point ((h.room a).erode g a σ)
  | step a b edge =>
    rcases edges _ _ a b edge with rfl|t|t
    · exact .point ((h.room a).erode g a σ)
    · exact t.connect g he h a b σ
    exact (t.connect g he h b a σ).rev
  | rev _ t => exact t.rev
  | join _ _ a b => exact a.join b

/-- The hypotheses of the thick-product lemma separate the metric
and connectivity assumptions. This is the latter, at zero erosion. -/
def Chains (C : Products X K d) (A : X → Prop) (E : X → X → Prop) :=
  ∀ p q, A p → A q → ∀ x y, C.Member p x → C.Member q y →
    SameComponentD (C.Region A) x y → Walk E A p q

theorem reach_iff (complete : CompleteD K) (g : C.Regular A) (edges : C.Facets A E)
    (old : C.Chains A E) (he : 0 ≤ e) (h : C.Thick A e)
    (a : A p) (b : A q) (v : C.Member p x) (w : C.Member q y)
    (sx : Erode (C.Region A) σ e x) (sy : Erode (C.Region A) σ e y) :
    (SameComponentD (Erode (C.Region A) σ e) x y ↔ Walk E A p q) ∧
    (ArcD (Erode (C.Region A) σ e) x y ↔ Walk E A p q) := by
  have upper (j : SameComponentD (Erode (C.Region A) σ e) x y) : Walk E A p q :=
    old _ _ a b _ _ v w (j.widen (fun _ u => u.inSet he))
  have lower (j : Walk E A p q) : ArcD (Erode (C.Region A) σ e) x y :=
    (((to_mid complete g he h a v sx).join (mid_walk g edges he h σ j)).join
      (to_mid complete g he h b w sy).rev).arc
  exact ⟨⟨upper,fun j => (lower j).same complete⟩,⟨fun j => upper (j.same complete),lower⟩⟩

theorem count_transfer (complete : CompleteD K) (g : C.Regular A) (edges : C.Facets A E)
    (old : C.Chains A E) (he : 0 ≤ e) (h : C.Thick A e) (σ : Bool)
    {n : Nat} (m : Count A (Walk E A) n) : Components (Erode (C.Region A) σ e) n := by
  apply m.transport (componentClasses _) C.Mid (fun _ a => (h.room a).erode g a σ)
  · intro p q a b
    exact (reach_iff complete g edges old he h a b
      ((h.room a).member g a he) ((h.room b).member g b he)
      ((h.room a).erode g a σ) ((h.room b).erode g b σ)).1
  intro z hz
  obtain ⟨p,a,v⟩ := hz.inSet he
  exact ⟨p,a,(to_mid complete g he h a v hz).arc.same complete⟩

/-- Both counts, both tracks and the unperturbed count; 2e suffices. -/
theorem thick_products (complete : CompleteD K) (g : C.Regular A) (edges : C.Facets A E)
    (old : C.Chains A E) (finite : FiniteOn A) (he : 0 ≤ e) (h : C.Thick A e) :
    ∃ n, Components (C.Region A) n ∧ Components (Erode (C.Region A) false e) n ∧
      Components (Erode (C.Region A) true e) n := by
  obtain ⟨L,m⟩ := finite.enumerate (walkClasses E _)
  have v : Count A (Walk E A) L.length := ⟨L,m,rfl⟩
  have original := count_transfer complete g edges old (e:=0) (by grind) (h.down he) false v
  rw [zero_original] at original
  exact ⟨_,original,count_transfer complete g edges old he h false v,
    count_transfer complete g edges old he h true v⟩

theorem probe_decision (complete : CompleteD K) (g : C.Regular A) (edges : C.Facets A E)
    (old : C.Chains A E) (he : 0 ≤ e) (h : C.Thick A e)
    (a : A p) (b : A q) (v : C.Room p x e) (w : C.Room q y e) (σ : Bool) :
    ArcD (Erode (C.Region A) σ e) x y ↔ ArcD (C.Region A) x y := by
  have same := reach_iff complete g edges old he h a b (v.member g a he) (w.member g b he)
    (v.erode g a σ) (w.erode g b σ)
  have z := reach_iff complete g edges old (e:=0) (by grind) (h.down he) a b
    (v.member g a he) (w.member g b he) (σ:=false)
    (by rw [zero_original]; exact ⟨_,a,v.member g a he⟩)
    (by rw [zero_original]; exact ⟨_,b,w.member g b he⟩)
  rw [zero_original] at z
  exact same.2.trans z.2.symm

end Products
end Margin
