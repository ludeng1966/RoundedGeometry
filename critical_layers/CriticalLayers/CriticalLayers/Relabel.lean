import CriticalLayers.Permutations

/-! Relabeling a network permutes its full input axes and its word
codes. The correspondence is between whole programs, not individual
answers. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
variable {V J : Type} {n m : Nat} [DecidableEq V] [DecidableEq J]
variable {L : Layout V J n m} {G : Net V J} {i j k : V} {e : J}
variable {x y z : VecD K (n+m+1)} {r t u : K}
variable {H : Net V J} {σ : Perm V}

structure Rename (G H : Net V J) (σ : Perm V) : Prop where
  form : G.inside = H.inside
  phase : G.phase = H.phase
  edges : ∀ i j, (i,j) ∈ G.arrows ↔ (σ.toFun i,σ.toFun j) ∈ H.arrows
  port : ∀ i j, H.port (σ.toFun i) (σ.toFun j) = G.port i j
  tag : ∀ i j, H.marked (σ.toFun i) (σ.toFun j) = G.marked i j

omit [DecidableEq V] [DecidableEq J] in
theorem Rename.symm (a : Rename G H σ) : Rename H G σ.symm := by
  refine ⟨a.form.symm,a.phase.symm,?_,?_,?_⟩
  · intro i j; simpa only [Perm.symm,σ.right] using (a.edges (σ.inv i) (σ.inv j)).symm
  · intro i j; simpa only [Perm.symm,σ.right] using (a.port (σ.inv i) (σ.inv j)).symm
  intro i j; simpa only [Perm.symm,σ.right] using (a.tag (σ.inv i) (σ.inv j)).symm

omit [DecidableEq V] [DecidableEq J] in
theorem Rename.live (a : Rename G H σ) (i j : V) :
    H.live (σ.toFun i) (σ.toFun j) = G.live i j := by
  rw [Net.live,Net.live,a.port,a.tag,a.form,a.phase]

def recode (σ : Perm V) (c : Code V) : Code V := ((σ.toFun c.1.1,σ.toFun c.1.2),c.2)

omit [DecidableEq V] [DecidableEq J] in
theorem Rename.code_iff (a : Rename G H σ) (L : Layout V J n m) (c : Code V) :
    c ∈ codes L G ↔ recode σ c ∈ codes L H := by
  obtain ⟨⟨i,j⟩,b⟩ := c
  simp only [recode,codes_iff,σ.inj_iff,a.edges,a.form]

theorem Rename.gates (a : Rename G H σ) (L : Layout V J n m) (c : Code V) (k : Fin (n+m+1)) :
    bands L H (recode σ c) ((L.axesPerm σ).toFun k) = bands L G c k := by
  rcases L.split k with rfl|⟨i,rfl⟩|⟨j,rfl⟩
  · rfl
  · simp only [Layout.x_map,bands,recode,Layout.at_x,xBand,σ.inj_iff]
  simp only [Layout.y_map,bands,recode,Layout.at_y,yBand,σ.inj_iff,a.port,selector,a.tag,a.form]

theorem Rename.words (a : Rename G H σ) (L : Layout V J n m) (c : Code V)
    (k : Fin (n+m+1)) (I : Band) :
    mkGate k I ∈ word L G c ↔
    mkGate ((L.axesPerm σ).toFun k) I ∈ word L H (recode σ c) := by
  have mem (U : Net V J) (b : Code V) (z : Fin (n+m+1)) :
      mkGate z I ∈ word L U b ↔ z ≠ 0 ∧ bands L U b z = I := by
    constructor
    · intro h
      obtain ⟨v,_,eq⟩ := List.mem_map.mp h
      have q : v.succ = z := congrArg Gate.b eq
      subst z
      refine ⟨Fin.succ_ne_zero _,?_⟩
      exact congrArg (fun g => Band.mk (Gate.lo g) g.hi) eq
    rintro ⟨ne,h⟩
    cases z using Fin.cases with
    | zero => contradiction
    | succ v => exact List.mem_map.mpr ⟨v,List.mem_finRange _,by rw [h]⟩
  rw [mem,mem,a.gates]
  have eq : (L.axesPerm σ).toFun k = 0 ↔ k = 0 :=
    (L.axesPerm σ).inj_iff k 0
  simp only [ne_eq,eq]

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Rename.local_map (a : Rename G H σ) (u : Region L G x) :
    Region L H ((L.axesPerm σ).act x) := by
  obtain ⟨box,i,hi,w⟩ := u
  refine ⟨?_,σ.toFun i,?_,?_⟩
  · rw [← a.form]
    exact ⟨box.1,fun j => by rw [Layout.x_move]; exact box.2.1 _,
      fun e => by rw [Layout.y_move]; exact box.2.2 _⟩
  · rwa [Layout.x_move,σ.left]
  have ne (k v : V) (p : k ≠ σ.toFun v) : σ.inv k ≠ v := by
    intro eq
    exact p ((σ.right k).symm.trans (congrArg σ.toFun eq))
  rcases w with room|⟨j,edge,other,pass⟩
  · exact .inl (fun k m => by rw [Layout.x_move]; exact room _ (ne k i m))
  refine .inr ⟨σ.toFun j,(a.edges i j).mp edge,?_,?_⟩
  · intro k m n; rw [Layout.x_move]; exact other _ (ne k i m) (ne k j n)
  rwa [Layout.y_move,a.port,a.live,← a.form]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Rename.absolute (a : Rename G H σ) (L : Layout V J n m) (x : VecD K (n+m+1)) :
    (L.axesPerm σ).act (Station.absolute L G x) = Station.absolute L H ((L.axesPerm σ).act x) := by
  refine L.ext ?_ ?_ ?_
  · rfl
  · intro i; simp only [Layout.x_move,Station.absolute,origin,Layout.at_x]
  intro e; simp only [Layout.y_move,Station.absolute,origin,Layout.at_y,a.phase,a.form]

theorem Rename.physical_map (a : Rename G H σ) (L : Layout V J n m) :
    Matches (makeProgram L G).Region (makeProgram L H).Region
      ((L.axesPerm σ).act (U:=K)) ((L.axesPerm σ).symm.act) := by
  refine ⟨(L.axesPerm σ).isometry,?_⟩
  intro y
  obtain ⟨x,rfl⟩ : ∃ x, Station.absolute L G x = y := ⟨_,abs_rel L G y⟩
  rw [a.absolute,region_iff,region_iff]
  refine ⟨a.local_map,?_⟩
  intro m
  have v := a.symm.local_map m
  exact ((L.axesPerm σ).isometry (K:=K)).left x ▸ v

theorem Rename.all_tracks (a : Rename G H σ) (L : Layout V J n m) :
    ∀ (mode : Unified.Quotients.Mode) (r : K), Matches
      (mode.track (makeProgram L G).Region r) (mode.track (makeProgram L H).Region r)
      ((L.axesPerm σ).act) ((L.axesPerm σ).symm.act) :=
  (a.physical_map L).track

theorem Rename.probes (a : Rename G H σ) (L : Layout V J n m) (i : V) :
    (L.axesPerm σ).act (probe L G i) = probe L H (σ.toFun i) := by
  rw [probe,probe,a.absolute]
  apply congrArg
  refine L.ext ?_ ?_ ?_
  · rfl
  · intro k
    have eq : σ.inv k = i ↔ k = σ.toFun i := by
      rw [← σ.inj_iff,σ.right]
    simp only [Layout.x_move,pin,Layout.at_x,eq]
  intro j; simp only [Layout.y_move,pin,Layout.at_y,a.form]

end Station
end CriticalLayers
