import RN32Proof.ClippedQuotient
import RN32Proof.CellPaths
import RN32Proof.ShiftBands
import SpanGraph

/-! The clipped-tile quotient, with arbitrary finite labels and with
endpoints anywhere in a retained tile hull. The numbering used by RN is
local to the proof. No list of all slices is needed by the evaluator. -/
open Lean.Grind Std RN
namespace Wiring.Phase.Slices
variable {K X : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat} {w : Fin d → Int → K} {b : X → RN.Box d}
variable {σ : Bool} {C S : VecD K d → Prop} {c : X → VecD K d}

def body (w : Fin d → Int → K) (b : X → RN.Box d) (p : VecD K d) :=
  ∃ i, RealBox w (b i) p

def domain (C : VecD K d → Prop) (w : Fin d → Int → K) (b : X → RN.Box d)
    (σ : Bool) (p : VecD K d) :=
  C p ∧ (if σ then InteriorD (body w b) else body w b) p

def adjacent (b : X → RN.Box d) (σ : Bool) (i j : X) : Prop := touch σ (b i) (b j)

structure Atlas (C : VecD K d → Prop) (w : Fin d → Int → K)
    (b : X → RN.Box d) (σ : Bool) (c : X → VecD K d) : Prop where
  inc : IncreasingD w
  live : ∀ i, liveND (b i)
  finite : FiniteOn (fun _ : X => True)
  rect : RectD C
  pins : ∀ i, C (c i) ∧ AnchorD w (b i) σ (c i)

theorem Atlas.on_tile (A : Atlas C w b σ c) (i : X) :
    domain C w b σ (c i) ∧ RealBox w (b i) (c i) := by
  obtain ⟨cp,h⟩ := A.pins i
  cases σ
  · exact ⟨⟨cp,i,h⟩,h⟩
  obtain ⟨r,u,v⟩ := core_openD (show CoreD w (b i) (c i) from h)
  exact ⟨⟨cp,r,u,fun z a => ⟨i,core_bodyD (v z a)⟩⟩,core_bodyD h⟩

theorem host {p : VecD K d} (h : domain C w b σ p) :
    ∃ i, HullD w (b i) p := by
  have m : body w b p := by
    cases σ
    · exact h.2
    exact (metricD K d).centre p _ h.2
  obtain ⟨i,v⟩ := m
  exact ⟨i,fun j => ⟨(v j).1,(v j).2.1⟩⟩

theorem indexed_walk {f : Nat → X} {A : Nat → Prop}
    (live : ∀ x, liveND (b x)) (onto : ∀ i, ∃ k, A k ∧ f k = i) {i j : Nat} (a : A i) (u : A j) :
    RN.Walk (TileGraphD A (fun n => b (f n)) σ) i j ↔
      Wiring.Walk (adjacent b σ) (fun _ => True) (f i) (f j) := by
  constructor
  · intro h
    clear a u
    induction h with
    | refl => exact .point trivial
    | edge h => exact .step trivial trivial h.2.2
    | symm _ ih => exact ih.rev
    | trans _ _ h k => exact h.join k
  have aux {x y} (h : Wiring.Walk (adjacent b σ) (fun _ => True) x y) :
      ∀ m n, A m → A n → f m = x → f n = y →
      RN.Walk (TileGraphD A (fun k => b (f k)) σ) m n := by
    induction h with
    | @point x _ =>
      intro m n am an e t
      by_cases l : liveND (b x)
      · apply RN.Walk.edge
        refine ⟨am,an,?_⟩
        dsimp only
        rw [e,t,touch_spec]
        have ov (k) : overlap (b x k) (b x k) := by
          simp [overlap,show (b x k).a ≤ (b x k).b from l k]
        unfold contactP
        split
        · refine ⟨?_,fun k _ bad => False.elim (bad (ov k))⟩
          intro k
          have := l k
          simp only [near,Bool.and_eq_true,decide_eq_true_eq,Seg.live] at *
          omega
        exact .inl fun k => by simp [owns,ov k]
      · exact False.elim (l (live x))
    | step _ _ h =>
      rintro m n am an rfl rfl
      exact .edge ⟨am,an,h⟩
    | rev _ h => exact fun m n am an e t => (h n m an am t e).symm
    | @join x y z _ _ h k =>
      obtain ⟨r,ar,er⟩ := onto y
      exact fun m n am an e t => (h m r am ar e er).trans (k r n ar an er t)
  exact fun h => aux h _ _ a u rfl rfl

theorem Atlas.link (A : Atlas C w b σ c) (complete : CompleteD K)
    {x y : VecD K d} (sx : domain C w b σ x) (sy : domain C w b σ y)
    {i j : X} (hx : HullD w (b i) x) (hy : HullD w (b j) y) :
    PolyD (domain C w b σ) x y ↔ Wiring.Walk (adjacent b σ) (fun _ => True) i j := by
  obtain ⟨L,all⟩ := A.finite
  let f (n : Nat) := L[n]?.getD i
  let P (n : Nat) := n < L.length
  have onto (v : X) : ∃ n, P n ∧ f n = v := by
    obtain ⟨n,h,e⟩ := List.getElem_of_mem (all v trivial)
    exact ⟨n,h,by simp [f,List.getElem?_eq_getElem h,e]⟩
  let B := fun n => b (f n)
  let a := fun n => c (f n)
  have live (n) (_ : P n) : liveND (B n) := A.live _
  have finite : ∃ k, ∀ n, P n → n < k := ⟨L.length,fun _ h => h⟩
  have anc (n) (_ : P n) : C (a n) ∧ AnchorD w (B n) σ (a n) := A.pins _
  have e : body w b = UnionD P w B := by
    funext p; apply propext
    constructor
    · rintro ⟨v,g⟩
      obtain ⟨n,h,rfl⟩ := onto v
      exact ⟨n,h,g⟩
    rintro ⟨n,_,g⟩
    exact ⟨f n,g⟩
  have eq : domain C w b σ = CutDomainD C P w B σ := by
    funext p; simp only [domain,CutDomainD,DomainD,e]
  obtain ⟨r,ar,er⟩ := onto i
  obtain ⟨s,as',es⟩ := onto j
  rw [← er] at hx ⊢
  rw [← es] at hy ⊢
  rw [eq] at sx sy ⊢
  have l := clipped_legD A.rect ar sx (b:=B) hx (anc r ar).1 (anc r ar).2
  have u := clipped_legD A.rect as' sy (b:=B) hy (anc s as').1 (anc s as').2
  obtain ⟨m,p⟩ := anchor_inD (b:=B) ar (anc r ar).1 (anc r ar).2
  obtain ⟨n,q⟩ := anchor_inD (b:=B) as' (anc s as').1 (anc s as').2
  rw [← indexed_walk A.live onto ar as',
    ← clipped_quotientD complete A.inc live finite A.rect anc ar as' m n p q]
  exact ⟨fun h => l.rev.join (h.join u),fun h => l.join (h.join u.rev)⟩

end Wiring.Phase.Slices
