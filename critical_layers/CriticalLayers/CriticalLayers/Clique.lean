import CriticalLayers.PackedFans

/-! Every station can carry a label. A complete graph of potential
edges and nonempty colour classes remove the extra right axes. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring Margin
namespace Station
variable {P Q J : Type} [DecidableEq P] [DecidableEq Q] [DecidableEq J]
variable {n m d : Nat} {f : P → Q} {G : Net (P ⊕ Q) J} {r : K}

open Quotients
namespace Clique
variable {A : Deck P m} {i j : P}


def edges (A : Deck P m) := (pairs A.all A.all).filter (fun p => decide (p.1 ≠ p.2))

theorem edge (A : Deck P m) (i j : P) : (i,j) ∈ edges A ↔ i ≠ j := by
  simp [edges,mem_pairs,A.full]

def net (A : Deck P m) (f : P → Q) : Net P (Fin 1) where
  arrows := edges A
  nodup := List.filter_sublist.nodup (pairs_once A.once A.once)
  different := fun i j => (edge A i j).mp
  reverse := fun i j h => (edge A j i).mpr (Ne.symm ((edge A i j).mp h))
  port := fun _ _ => 0
  symmetric := fun _ _ _ => rfl
  inside := false
  marked := fun i j => decide (f i = f j)
  shared := by intro i j _; simp [eq_comm]
  phase := fun _ => false

def layout (A : Deck P m) : Layout P (Fin 1) m 1 := ⟨A,Deck.fin 1⟩
def program (A : Deck P m) (f : P → Q) := makeProgram (layout A) (net A f)

theorem size (A : Deck P m) (f : P → Q) : (program A f).words.length = m*m := by
  let l := (pairs A.all A.all).map (fun x => (x,false))
  have p : (codes (layout A) (net A f)).Perm l := by
    apply (List.perm_ext_iff_of_nodup (codes_once _ _)
      (nodup_image (pairs_once A.once A.once) (by grind))).mpr
    rintro ⟨⟨i,j⟩,b⟩
    rw [codes_iff]
    simp [net,edge,choices,mem_pairs,A.full]
    grind
  rw [program,makeProgram,List.length_map,p.length_eq]
  simp [l,pairs_length,A.size]

theorem shared (A : Deck P m) (f g : P → Q) :
    Shared (net A f) (net A g) := ⟨rfl,rfl,fun _ _ _ => rfl⟩

theorem rename (A : Deck P m) (f g : P → Q) (σ : Perm P) (eq : ∀ x, g (σ.toFun x) = f x) :
    Rename (net A f) (net A g) σ := by
  refine ⟨rfl,rfl,?_,fun _ _ => rfl,?_⟩
  · intro i j; simp [net,edge]
  intro i j; simp [net,eq]

theorem fixed (A : Deck P m) (f g : P → Q) :
    let L := layout A
    template (L.Y 0) (program A f) = template (L.Y 0) (program A g) := by
  let L := layout A
  let U := net A f
  let V := net A g
  have one (c : Code P) (k : Fin (m+1+1)) :
      unmark (L.Y 0) (mkGate k (bands L U c k)) = unmark (L.Y 0) (mkGate k (bands L V c k)) := by
    rcases L.split k with rfl|⟨i,rfl⟩|⟨j,rfl⟩
    · rfl
    · simp only [bands,Layout.at_x]
    have z : j = 0 := Fin.ext (by omega)
    subst j
    simp only [bands,Layout.at_y,yBand,U,V,net]
    split
    · rfl
    have normalize (bit : Bool) :
        unmark (L.Y 0) (mkGate (L.Y 0) (testPort false bit)) = mkGate (L.Y 0) minusY := by
      cases bit <;> simp [unmark,mkGate,testPort,plusY,minusY]
    rw [normalize,normalize]
  change ((codes L U).map (word L U)).map (List.map (unmark (L.Y 0))) =
    ((codes L U).map (word L V)).map (List.map (unmark (L.Y 0)))
  simp only [List.map_map,Function.comp_def,word]
  exact List.map_congr_left (fun c _ => List.map_congr_left (fun k _ => one c k.succ))

theorem links (A : Deck P m) (f : P → Q) (i j : P) (r : K) :
    Linked (net A f) r i j ↔ (i=j ∨ r < 5/2 ∨ r = 5/2 ∧ f i = f j) := by
  constructor
  · intro w
    by_cases lt : r < 5/2
    · exact .inr (.inl lt)
    by_cases eq : r = 5/2
    · refine .inr (.inr ⟨eq,w.const f ?_⟩)
      intro x y _ _ h
      simp only [active,net,Net.live,rho,Bool.false_eq_true,ite_false,decide_eq_true_eq] at h
      grind
    exact .inl ((upper_iff (G:=net A f) (by simp only [net,rho]; grind)).mp w)
  intro h
  by_cases e : i=j
  · subst j; exact .point trivial
  apply Walk.step trivial trivial
  exact ⟨(edge _ _ _).mpr e,by simp [net,rho,Net.live]; grind⟩

end Clique
end Station
end CriticalLayers
