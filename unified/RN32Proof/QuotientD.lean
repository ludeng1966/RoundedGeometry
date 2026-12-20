import RN32Proof.Portal
open Lean.Grind Std
namespace RN
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
variable {d : Nat} {A : Nat → Prop} {b : Nat → Box d} {w : Fin d → Int → K}
def DomainD (A : Nat → Prop) (w : Fin d → Int → K) (b : Nat → Box d) (o : Bool) :=
  if o then InteriorD (UnionD A w b) else UnionD A w b

theorem domain_inD {o : Bool} {p : VecD K d} (h : DomainD A w b o p) : UnionD A w b p := by
  unfold DomainD at h; split at h
  · exact (metricD K d).centre p _ h
  · exact h

theorem domain_coreD (o : Bool) {i : Nat} (ai : A i) {p : VecD K d}
    (h : CoreD w (b i) p) : DomainD A w b o p := by
  unfold DomainD; split
  · obtain ⟨r,u,v⟩ := core_openD h
    exact ⟨r,u,fun z a => ⟨i,ai,core_bodyD (v z a)⟩⟩
  · exact ⟨i,ai,core_bodyD h⟩

theorem edge_pathD (hw : IncreasingD w) (live : ∀ i, A i → liveND (b i))
    {o : Bool} {i j} (edge : TileGraphD A b o i j) :
    PolyD (DomainD A w b o) (centerD w (b i)) (centerD w (b j)) := by
  obtain ⟨a,c,t⟩ := edge
  have meet : ∃ p, DomainD A w b o p ∧ HullD w (b i) p ∧ HullD w (b j) p := by
    cases o with
    | true =>
      obtain ⟨p,x,y,r,hr,u⟩ := portal_ballD hw (live i a) (live j c) t
      refine ⟨p,⟨r,hr,?_⟩,x,y⟩
      intro z hz
      rcases u z hz with h|h
      · exact ⟨i,a,h⟩
      · exact ⟨j,c,h⟩
    | false =>
      rcases (OrthotopeContactD hw (live i a) (live j c)).mpr t with ⟨p,x,y⟩|⟨p,y,x⟩
      · exact ⟨p,⟨i,a,x⟩,fun k => ⟨(x k).1,(x k).2.1⟩,(closureD hw (live j c) p).mp y⟩
      · exact ⟨p,⟨j,c,y⟩,(closureD hw (live i a) p).mp x,fun k => ⟨(y k).1,(y k).2.1⟩⟩
  obtain ⟨p,h,x,y⟩ := meet
  exact (hull_pathD hw (live i a) (fun _ => domain_coreD o a) h x).rev.join
    (hull_pathD hw (live j c) (fun _ => domain_coreD o c) h y)

theorem tile_incidentD (live : ∀ i, A i → liveND (b i)) (o : Bool) (i) :
    incident (TileGraphD A b o) i ↔ A i := by
  constructor
  · rintro ⟨_,h|h⟩
    · exact h.1
    · exact h.2.1
  · intro a
    refine ⟨i,.inl ⟨a,a,?_⟩⟩
    have ov (k) : overlap (b i k) (b i k) := by
      simp only [overlap,Bool.and_eq_true,decide_eq_true_eq];exact ⟨live i a k,live i a k⟩
    rw [touch_spec]; unfold contactP; split
    · refine ⟨?_,fun k _ h => False.elim (h (ov k))⟩
      intro k; have u := live i a k; simp only [near,Bool.and_eq_true,decide_eq_true_eq,Seg.live] at *; omega
    · exact .inl (fun k => by simp [owns,ov k])

theorem walk_centersD (hw : IncreasingD w) (live : ∀ i, A i → liveND (b i))
    {o : Bool} {i j} (ai : A i) (walk : Walk (TileGraphD A b o) i j) :
    PolyD (DomainD A w b o) (centerD w (b i)) (centerD w (b j)) := by
  have transfer {i j} (h : Walk (TileGraphD A b o) i j) (a : A i) : A j :=
    (tile_incidentD live o j).mp ((walk_incident h).mp ((tile_incidentD live o i).mpr a))
  induction walk with
  | refl u =>
    have h := center_coreD hw (live u ai)
    exact hull_pathD hw (live u ai) (fun _ => domain_coreD o ai) (domain_coreD o ai h)
      (fun k => ⟨(core_bodyD h k).1,(core_bodyD h k).2.1⟩)
  | edge e => exact edge_pathD hw live e
  | symm h ih => exact (ih (transfer h.symm ai)).rev
  | trans h _ ih jh => exact (ih ai).join (jh (transfer h ai))

theorem local_tileD (hw : IncreasingD w) (live : ∀ i, A i → liveND (b i))
    (finite : ∃ n, ∀ i, A i → i < n) {o : Bool} {p : VecD K d}
    (hp : DomainD A w b o p) {i j} (ai : A i) (aj : A j)
    (x : RealBox w (b i) p) (y : HullD w (b j) p) : Walk (TileGraphD A b o) i j := by
  cases o with
  | false => exact .edge ⟨ai,aj,(OrthotopeContactD hw (live i ai) (live j aj)).mp
      (.inl ⟨p,x,(closureD hw (live j aj) p).mpr y⟩)⟩
  | true => exact face_starD hw live finite hp ai aj (fun k => ⟨(x k).1,(x k).2.1⟩) y

theorem tile_quotientD (complete : CompleteD K) (hw : IncreasingD w)
    (live : ∀ i, A i → liveND (b i)) (finite : ∃ n, ∀ i, A i → i < n)
    {o : Bool} {i j} (ai : A i) (aj : A j) {x y : VecD K d}
    (sx : DomainD A w b o x) (sy : DomainD A w b o y)
    (hx : RealBox w (b i) x) (hy : RealBox w (b j) y) :
    PolyD (DomainD A w b o) x y ↔ Walk (TileGraphD A b o) i j := by
  classical
  constructor
  · intro path
    rw [← reach_walk]
    intro f hf
    let S := DomainD A w b o
    let pick (p) := if h : S p then Classical.choose (domain_inD h) else 0
    have spec (p) (t : S p) : A (pick p) ∧ RealBox w (b (pick p)) p := by
      simp only [pick,dite_eq_left t]; exact Classical.choose_spec (domain_inD t)
    have eq (p) (t : S p) (u) (au : A u) (g : HullD w (b u) p) : f (pick p) = f u :=
      (reach_walk _ _ _).mpr (local_tileD hw live finite t (spec p t).1 au (spec p t).2 g) f hf
    have color : (metricD K d).localColor S (fun p => f (pick p)) := by
      intro p t
      obtain ⟨r,hr,h⟩ := local_hullsD hw live finite p
      exact ⟨BallD p r,⟨r,hr,fun _ v => v⟩,fun z v sz =>
        (eq p t _ (spec z sz).1 (h z v _ (spec z sz).1 (spec z sz).2)).symm⟩
    exact (eq x sx i ai (fun k => ⟨(hx k).1,(hx k).2.1⟩)).symm.trans
      ((path_componentD complete path _ color).trans (eq y sy j aj (fun k => ⟨(hy k).1,(hy k).2.1⟩)))
  · intro h
    exact (hull_pathD hw (live i ai) (fun _ => domain_coreD o ai) sx
      (fun k => ⟨(hx k).1,(hx k).2.1⟩)).join ((walk_centersD hw live ai h).join
      (hull_pathD hw (live j aj) (fun _ => domain_coreD o aj) sy
        (fun k => ⟨(hy k).1,(hy k).2.1⟩)).rev)

def ComponentsD (S : VecD K d → Prop) (n : Nat) :=
  ∃ xs : List (VecD K d), (∀ x ∈ xs, S x) ∧ xs.Pairwise (fun x y => ¬ PolyD S x y) ∧
    (∀ x, S x → ∃ y ∈ xs, PolyD S x y) ∧ xs.length = n

theorem tile_countD (complete : CompleteD K) (hw : IncreasingD w)
    (live : ∀ i, A i → liveND (b i)) (finite : ∃ n, ∀ i, A i → i < n)
    {o : Bool} {n : Nat} (count : Count (TileGraphD A b o) n) :
    ComponentsD (DomainD A w b o) n := by
  obtain ⟨xs,B,e⟩ := count
  let c := fun i => centerD w (b i)
  have act (i) (h : i ∈ xs) := (tile_incidentD live o i).mp (B.valid i h)
  have core (i) (h : i ∈ xs) := center_coreD hw (live i (act i h))
  have dom (i) (h : i ∈ xs) := domain_coreD o (act i h) (core i h)
  refine ⟨xs.map c,?_,?_,?_,by simp [e]⟩
  · intro x h
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
    exact dom i m
  · rw [List.pairwise_map]
    exact B.separate.imp_of_mem fun {i j} a b h p => h
      ((tile_quotientD complete hw live finite (act i a) (act j b) (dom i a) (dom j b)
        (core_bodyD (core i a)) (core_bodyD (core j b))).mp p)
  · intro x h
    obtain ⟨i,a,t⟩ := domain_inD h
    obtain ⟨j,m,v⟩ := B.cover i ((tile_incidentD live o i).mpr a)
    exact ⟨c j,List.mem_map_of_mem m,(tile_quotientD complete hw live finite a (act j m)
      h (dom j m) t (core_bodyD (core j m))).mpr v⟩
end RN