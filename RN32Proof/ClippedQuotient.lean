import RN32Proof.Clip
open Lean.Grind Std
namespace RN
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
variable {d : Nat} {A : Nat → Prop} {b : Nat → Box d} {w : Fin d → Int → K}
variable {C : VecD K d → Prop} {o : Bool} {c : Nat → VecD K d}

theorem clip_edgeD (hw : IncreasingD w) (live : ∀ i, A i → liveND (b i)) (rect : RectD C)
    (anchors : ∀ i, A i → C (c i) ∧ AnchorD w (b i) o (c i))
    {i j} (edge : TileGraphD A b o i j) :
    PolyD (CutDomainD C A w b o) (c i) (c j) := by
  obtain ⟨a,u,t⟩ := edge
  obtain ⟨ca,ax⟩ := anchors i a
  obtain ⟨cc,cy⟩ := anchors j u
  have meet : ∃ p, CutDomainD C A w b o p ∧ HullD w (b i) p ∧ HullD w (b j) p := by
    cases o with
    | true =>
      obtain ⟨p,cp,x,y,r,hr,v⟩ := clipped_portalD hw (live i a) (live j u) t rect ca cc ax cy
      refine ⟨p,⟨cp,⟨r,hr,?_⟩⟩,x,y⟩
      intro z hz
      rcases v z hz with h|h
      · exact ⟨i,a,h⟩
      · exact ⟨j,u,h⟩
    | false =>
      rcases (OrthotopeContactD hw (live i a) (live j u)).mpr t with ⟨p,x,y⟩|⟨p,y,x⟩
      · obtain ⟨z,h,g,v⟩ := clipped_contactD rect ca cc ax cy x ((closureD hw (live j u) p).mp y)
        exact ⟨z,⟨h,⟨i,a,g⟩⟩,fun k => ⟨(g k).1,(g k).2.1⟩,v⟩
      · obtain ⟨z,h,g,v⟩ := clipped_contactD rect cc ca cy ax y ((closureD hw (live i a) p).mp x)
        exact ⟨z,⟨h,⟨j,u,g⟩⟩,v,fun k => ⟨(g k).1,(g k).2.1⟩⟩
  obtain ⟨p,h,x,y⟩ := meet
  exact (clipped_legD rect a h x ca ax).rev.join (clipped_legD rect u h y cc cy)

theorem clipped_walkD (hw : IncreasingD w) (live : ∀ i, A i → liveND (b i)) (rect : RectD C)
    (anchors : ∀ i, A i → C (c i) ∧ AnchorD w (b i) o (c i))
    {i j} (ai : A i) (walk : Walk (TileGraphD A b o) i j) :
    PolyD (CutDomainD C A w b o) (c i) (c j) := by
  have transfer {i j} (h : Walk (TileGraphD A b o) i j) (a : A i) : A j :=
    (tile_incidentD live o j).mp ((walk_incident h).mp ((tile_incidentD live o i).mpr a))
  induction walk with
  | refl u =>
    obtain ⟨cp,v⟩ := anchors u ai
    obtain ⟨s,t⟩ := anchor_inD ai cp v
    exact clipped_legD rect ai s (fun k => ⟨(t k).1,(t k).2.1⟩) cp v
  | edge e => exact clip_edgeD hw live rect anchors e
  | symm h ih => exact (ih (transfer h.symm ai)).rev
  | trans h _ ih jh => exact (ih ai).join (jh (transfer h ai))

theorem clipped_quotientD (complete : CompleteD K) (hw : IncreasingD w)
    (live : ∀ i, A i → liveND (b i)) (finite : ∃ n, ∀ i, A i → i < n)
    (rect : RectD C) (anchors : ∀ i, A i → C (c i) ∧ AnchorD w (b i) o (c i))
    {i j} (ai : A i) (aj : A j) {x y : VecD K d}
    (sx : CutDomainD C A w b o x) (sy : CutDomainD C A w b o y)
    (hx : RealBox w (b i) x) (hy : RealBox w (b j) y) :
    PolyD (CutDomainD C A w b o) x y ↔ Walk (TileGraphD A b o) i j := by
  constructor
  · intro path
    exact (tile_quotientD complete hw live finite ai aj sx.2 sy.2 hx hy).mp
      (path_monoD (fun _ h => h.2) path)
  · intro h
    exact (clipped_legD rect ai sx (fun k => ⟨(hx k).1,(hx k).2.1⟩)
      (anchors i ai).1 (anchors i ai).2).join ((clipped_walkD hw live rect anchors ai h).join
      (clipped_legD rect aj sy (fun k => ⟨(hy k).1,(hy k).2.1⟩)
        (anchors j aj).1 (anchors j aj).2).rev)

theorem clipped_countD (complete : CompleteD K) (hw : IncreasingD w)
    (live : ∀ i, A i → liveND (b i)) (finite : ∃ n, ∀ i, A i → i < n)
    (rect : RectD C) (anchors : ∀ i, A i → C (c i) ∧ AnchorD w (b i) o (c i))
    {n : Nat} (count : Count (TileGraphD A b o) n) :
    ComponentsD (CutDomainD C A w b o) n := by
  obtain ⟨xs,B,e⟩ := count
  have act (i) (h : i ∈ xs) := (tile_incidentD live o i).mp (B.valid i h)
  have dom (i) (h : i ∈ xs) := anchor_inD (act i h) (anchors i (act i h)).1 (anchors i (act i h)).2
  refine ⟨xs.map c,?_,?_,?_,by simp [e]⟩
  · intro x h
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
    exact (dom i m).1
  · rw [List.pairwise_map]
    exact B.separate.imp_of_mem fun {i j} a b h p => h
      ((clipped_quotientD complete hw live finite rect anchors (act i a) (act j b)
        (dom i a).1 (dom j b).1 (dom i a).2 (dom j b).2).mp p)
  · intro x h
    obtain ⟨i,a,t⟩ := domain_inD h.2
    obtain ⟨j,m,v⟩ := B.cover i ((tile_incidentD live o i).mpr a)
    exact ⟨c j,List.mem_map_of_mem m,(clipped_quotientD complete hw live finite rect anchors a (act j m)
      h (dom j m).1 t (dom j m).2).mpr v⟩
end RN