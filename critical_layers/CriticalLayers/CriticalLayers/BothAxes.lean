import CriticalLayers.InteriorGates

/-! Reindex station and port axes simultaneously. A changed physical
phase is allowed, provided it follows the port under the permutation. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
variable {V J : Type} {n m : Nat} [DecidableEq V] [DecidableEq J]
variable {L : Layout V J n m} {G : Net V J} {i j k : V} {e : J}
variable {x y z : VecD K (n+m+1)} {r t u : K}

namespace Layout
variable (L : Layout V J n m) (σ : Perm V) (τ : Perm J)

def both := L.pack 0 (fun i => L.X (σ.toFun i)) (fun e => L.Y (τ.toFun e))

theorem both_inv (k : Fin (n+m+1)) :
    L.both σ.symm τ.symm (L.both σ τ k) = k := by
  rcases L.split k with rfl|⟨i,rfl⟩|⟨e,rfl⟩ <;> simp [both,Perm.symm,σ.left,τ.left]

def coordPerm : Perm (Fin (n+m+1)) :=
  ⟨L.both σ τ,L.both σ.symm τ.symm,L.both_inv σ τ,L.both_inv σ.symm τ.symm⟩

@[simp] theorem both_anchor {U : Type} (x : VecD U (n+m+1)) : (L.coordPerm σ τ).act x 0 = x 0 := rfl
@[simp] theorem both_x {U : Type} (x : VecD U (n+m+1)) (i : V) :
    (L.coordPerm σ τ).act x (L.X i) = x (L.X (σ.inv i)) := by simp [Perm.act,coordPerm,both,Perm.symm]
@[simp] theorem both_y {U : Type} (x : VecD U (n+m+1)) (j : J) :
    (L.coordPerm σ τ).act x (L.Y j) = x (L.Y (τ.inv j)) := by simp [Perm.act,coordPerm,both,Perm.symm]

end Layout

structure Reindex (G H : Net V J) (σ : Perm V) (τ : Perm J) : Prop where
  form : G.inside = H.inside
  phase : ∀ e, H.phase (τ.toFun e) = G.phase e
  edges : ∀ i j, (i,j) ∈ G.arrows ↔ (σ.toFun i,σ.toFun j) ∈ H.arrows
  port : ∀ i j, (i,j) ∈ G.arrows → H.port (σ.toFun i) (σ.toFun j) = τ.toFun (G.port i j)
  live : ∀ i j, (i,j) ∈ G.arrows → H.live (σ.toFun i) (σ.toFun j) = G.live i j

variable {H : Net V J} {σ : Perm V} {τ : Perm J}

omit [DecidableEq V] [DecidableEq J] in
theorem Reindex.symm (a : Reindex G H σ τ) : Reindex H G σ.symm τ.symm := by
  have ed (i j) : (i,j) ∈ H.arrows ↔ (σ.inv i,σ.inv j) ∈ G.arrows := by
    simpa only [σ.right] using (a.edges (σ.inv i) (σ.inv j)).symm
  refine ⟨a.form.symm,?_,ed,?_,?_⟩
  · intro e; simpa only [Perm.symm,τ.right] using (a.phase (τ.inv e)).symm
  · intro i j h
    have w := congrArg τ.inv (a.port _ _ ((ed i j).mp h))
    simpa only [Perm.symm,σ.right,τ.left] using w.symm
  intro i j h
  simpa only [Perm.symm,σ.right] using (a.live _ _ ((ed i j).mp h)).symm

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Reindex.local_map (a : Reindex G H σ τ) (u : Region L G x) :
    Region L H ((L.coordPerm σ τ).act x) := by
  obtain ⟨box,i,hi,w⟩ := u
  refine ⟨?_,σ.toFun i,?_,?_⟩
  · rw [← a.form]
    exact ⟨box.1,fun j => by rw [Layout.both_x]; exact box.2.1 _,
      fun e => by rw [Layout.both_y]; exact box.2.2 _⟩
  · rwa [Layout.both_x,σ.left]
  have ne (k v : V) (p : k ≠ σ.toFun v) : σ.inv k ≠ v := by
    intro eq
    exact p ((σ.right k).symm.trans (congrArg σ.toFun eq))
  rcases w with room|⟨j,edge,other,pass⟩
  · exact .inl (fun k m => by rw [Layout.both_x]; exact room _ (ne k i m))
  refine .inr ⟨σ.toFun j,(a.edges i j).mp edge,?_,?_⟩
  · intro k m n; rw [Layout.both_x]; exact other _ (ne k i m) (ne k j n)
  rwa [Layout.both_y,a.port _ _ edge,τ.left,a.live _ _ edge,← a.form]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Reindex.absolute (a : Reindex G H σ τ) (L : Layout V J n m) (x : VecD K (n+m+1)) :
    (L.coordPerm σ τ).act (Station.absolute L G x) =
      Station.absolute L H ((L.coordPerm σ τ).act x) := by
  refine L.ext ?_ ?_ ?_
  · rfl
  · intro i; simp only [Layout.both_x,Station.absolute,origin,Layout.at_x]
  intro e
  have eq : G.phase (τ.inv e) = H.phase e := by rw [← a.phase,τ.right]
  simp only [Layout.both_y,Station.absolute,origin,Layout.at_y,a.form,eq]

theorem Reindex.physical_map (a : Reindex G H σ τ) (L : Layout V J n m) :
    Matches (makeProgram L G).Region (makeProgram L H).Region
      ((L.coordPerm σ τ).act (U:=K)) ((L.coordPerm σ τ).symm.act) := by
  refine ⟨(L.coordPerm σ τ).isometry,?_⟩
  intro y
  obtain ⟨x,rfl⟩ : ∃ x, Station.absolute L G x = y := ⟨_,abs_rel L G y⟩
  rw [a.absolute,region_iff,region_iff]
  refine ⟨a.local_map,?_⟩
  intro m
  have v := a.symm.local_map m
  exact ((L.coordPerm σ τ).isometry (K:=K)).left x ▸ v

end Station
end CriticalLayers
