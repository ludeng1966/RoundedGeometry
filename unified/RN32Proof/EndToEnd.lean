import RN32Proof.QueryStar
open Lean.Grind Std
namespace RN
theorem parse_successD {α : Type} (p : Parse α) (s : String) (x : α)
    (h : parseAll p s = .ok x) : Occurs p x := by
  unfold parseAll at h
  generalize e : StateT.run p _ = u at h
  cases u with
  | error msg => contradiction
  | ok a =>
    obtain ⟨v,r⟩ := a
    cases r
    · change Except.ok (ε:=String) v = .ok x at h
      cases h;exact ⟨_,_,e⟩
    · contradiction

variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {s : Stmt} {f : Int → K} {o : Bool}
def PinD (s : Stmt) (f : Int → K) (k : Nat) := QueryPointD s f s.pts[k]!
def ReachableD (s : Stmt) (f : Int → K) (o : Bool) :=
  0 < s.pts.size ∧ 1 < s.pts.size ∧ TrackD s f o (PinD s f 0) ∧ TrackD s f o (PinD s f 1) ∧
    PolyD (TrackD s f o) (PinD s f 0) (PinD s f 1)

omit [Field K] [OrderedRing K] in
theorem pin_ranksD (hf : EmbedD f) (g : GoodD s) {k} (hk : k < s.pts.size) :
    RankedD f (PinD s f k) (fun d : Fin (Dim s) => s.pins[k]![d.val]!) := by
  obtain ⟨n,t⟩ := g.points k hk
  intro d
  have u := g.axes _ d.isLt
  have v := t _ d.isLt
  have j : d.val < s.pts[k]!.size := by rw [n];exact d.isLt
  have e : s.pins[k]![d.val]! = key s.pts[k]![d.val]! := by
    rw [g.pins,getElem!_pos _ k (by simpa using hk),Array.getElem_map,← getElem!_pos s.pts k hk,
      getElem!_pos _ d.val (by simpa using j),Array.getElem_map,getElem!_pos s.pts[k]! d.val j]
  dsimp only; rw [e]
  exact key_embedD hf _ (by have := u.1;omega) (by have := u.2.1;omega)

theorem marker_physicalD (hf : EmbedD f) (g : GoodD s) {k} (hk : k < 2) (i : Nat) :
    fullGraph s o i k ↔ k < s.pts.size ∧ ActiveD s o i ∧ TrackD s f o (PinD s f k) ∧
      RealBox (GridD s f) (block s o i) (PinD s f k) := by
  rw [active_markerD s o hk]
  constructor
  · rintro ⟨a,_,_,h,_,adm,c⟩
    have hit : RealBox (GridD s f) (block s o i) (PinD s f k) :=
      (rank_realD hf (pin_ranksD hf g h) i).mpr (of_decide_eq_true c)
    refine ⟨h,a,?_,hit⟩
    cases o
    · have clip : ClipD s f false (PinD s f k) := fun d =>
        ⟨(emb_leD hf _ _).mpr ((g.points k h).2 _ d.isLt).1,
          (emb_leD hf _ _).mpr ((g.points k h).2 _ d.isLt).2⟩
      exact (physical_unionD hf g clip).mpr ⟨i,a,hit⟩
    · exact (query_interiorD hf g _).mp adm
  · rintro ⟨h,a,u,hit⟩
    have v := (rank_realD hf (pin_ranksD hf g h) i).mp hit
    have z := v ⟨0,g.dim⟩
    simp only [block,cell,ite_true,Seg.has,Bool.and_eq_true,decide_eq_true_eq] at z
    refine ⟨a,hk,by rw [g.pins,Array.size_map];exact h,h,Int.le_antisymm z.2 z.1,?_,decide_eq_true v⟩
    cases o
    · rfl
    · exact (query_interiorD hf g _).mpr u

theorem physical_queryD (complete : CompleteD K) (hf : EmbedD f) (g : GoodD s) :
    Query (fullGraph s o) ↔ ReachableD s f o := by
  obtain ⟨c,a⟩ := clip_anchorsD hf g o
  have equiv (i j) (ai : ActiveD s o i) (aj : ActiveD s o j)
      (x : TrackD s f o (PinD s f 0)) (y : TrackD s f o (PinD s f 1))
      (u : RealBox (GridD s f) (block s o i) (PinD s f 0))
      (v : RealBox (GridD s f) (block s o j) (PinD s f 1)) :
      PolyD (TrackD s f o) (PinD s f 0) (PinD s f 1) ↔ Walk (Plain (fullGraph s o)) i j := by
    rw [track_eqD hf g] at x y ⊢
    rw [active_plainD s o g.dim]
    exact clipped_quotientD complete (grid_strictD hf s) (fun _ h => h.2.2)
      (active_finiteD s o) (clip_rectD s f o) a ai aj x y u v
  constructor
  · rintro ⟨i,j,b,d,w⟩
    obtain ⟨lo,ai,x,u⟩ := (marker_physicalD hf g (by decide : 0 < 2) i).mp b
    obtain ⟨hi,aj,y,v⟩ := (marker_physicalD hf g (by decide : 1 < 2) j).mp d
    exact ⟨lo,hi,x,y,(equiv i j ai aj x y u v).mpr w⟩
  · rintro ⟨lo,hi,x,y,t⟩
    have find (k) (u : TrackD s f o (PinD s f k)) :
        UnionD (ActiveD s o) (GridD s f) (block s o) (PinD s f k) := by
      rw [track_eqD hf g] at u;exact domain_inD u.2
    obtain ⟨i,ai,u⟩ := find 0 x
    obtain ⟨j,aj,v⟩ := find 1 y
    exact ⟨i,j,(marker_physicalD hf g (by decide) _).mpr ⟨lo,ai,x,u⟩,
      (marker_physicalD hf g (by decide) _).mpr ⟨hi,aj,y,v⟩,(equiv i j ai aj x y u v).mp t⟩

theorem dag_euclidean_soundness (complete : CompleteD K) (hf : EmbedD f)
    {stmt dag : String} {r : Result} (ok : checkDAGPure stmt dag = .ok r) :
    dag.startsWith (digest stmt ++ "\n" ++ stmt) = true ∧
    ∃ s, parseAll statement stmt = .ok s ∧
      ComponentsD (PhysicalD s f) r.totalComponents ∧
      ComponentsD (InteriorD (PhysicalD s f)) r.openComponents ∧
      (r.sameTotal = true ↔ ReachableD s f false) ∧
      (r.sameOpen = true ↔ ReachableD s f true) := by
  obtain ⟨s,h,x,y,u,v⟩ := dag_block_soundness ok
  have g := statement_goodD (parse_successD _ _ _ h)
  exact ⟨(checkerE_bound ok).1,s,h,physical_countD complete hf g x,physical_countD complete hf g y,
    u.trans (physical_queryD complete hf g),v.trans (physical_queryD complete hf g)⟩
end RN