import RN32Proof.Answer
namespace RN
def Plain (G : Graph) : Graph := fun i j => 2 ≤ i ∧ 2 ≤ j ∧ G i j
def Query (G : Graph) := ∃ i j, G i 0 ∧ G j 1 ∧ Walk (Plain G) i j
structure Markers (G : Graph) : Prop where
  source : ∀ i j, G i j → 2 ≤ i
  clique : ∀ i j k, k < 2 → G i k → G j k → G i j

theorem pin_overlap {D : Nat} {x y : Box D} {p : Array Int} (a : containsPt x p) (b : containsPt y p)
    (o : Bool) : touch o x y := by
  simp only [containsPt,decide_eq_true_eq] at a b
  have aux (i) : overlap (x i) (y i) ∧ near (x i) (y i) := by
    have u := a i
    have v := b i
    simp only [Seg.has,overlap,near,Bool.and_eq_true,decide_eq_true_eq] at *
    omega
  simp only [touch_spec,contactP]
  split
  · exact ⟨fun i => (aux i).2,fun i _ h => False.elim (h (aux i).1)⟩
  · exact .inl fun i => by simp [owns,(aux i).1]

theorem world_markers (s : Stmt) (o : Bool) : Markers (fullGraph s o) := by
  unfold fullGraph; split
  · exact ⟨by simp,by simp⟩
  constructor
  · exact fun _ _ e => e.1.1
  · rintro i j k hk ⟨u,a,x⟩ ⟨v,b,y⟩
    have left := x.resolve_right fun z => (Nat.not_le.mpr hk) z.1.1
    have right := y.resolve_right fun z => (Nat.not_le.mpr hk) z.1.1
    have eq := left.2.2.2.1.symm.trans right.2.2.2.1
    exact ⟨u,a,.inr ⟨v,b,by omega,by omega,pin_overlap left.2.2.2.2.2 right.2.2.2.2.2 o⟩⟩

noncomputable def project (G : Graph) (i : Nat) : Nat := by
  classical
  exact if i < 2 then if h : ∃ j, G j i then Classical.choose h else i else i

theorem project_fixed {G : Graph} {i : Nat} (h : 2 ≤ i) : project G i = i := by
  simp [project,Nat.not_lt.mpr h]

theorem project_marker {G : Graph} (g : Markers G) {i : Nat} (hi : i < 2) (x : incident G i) :
    G (project G i) i := by
  have t : ∃ j, G j i := by
    rcases x with ⟨j,e|e⟩
    · have := g.source _ _ e; omega
    · exact ⟨j,e⟩
  simp only [project,ite_eq_left hi,dite_eq_left t]
  exact Classical.choose_spec t

theorem project_edge {G : Graph} (g : Markers G) {i j : Nat} (e : G i j) :
    Plain G (project G i) (project G j) := by
  have a := g.source _ _ e
  rw [project_fixed a]
  by_cases b : 2 ≤ j
  · rw [project_fixed b]; exact ⟨a,b,e⟩
  have t := project_marker g (show j < 2 by omega) ⟨i,.inr e⟩
  exact ⟨a,g.source _ _ t,g.clique _ _ _ (by omega) e t⟩

theorem project_walk {G : Graph} (g : Markers G) {i j : Nat} (h : Walk G i j) :
    Walk (Plain G) (project G i) (project G j) := by
  induction h with
  | refl => exact .refl _
  | edge e => exact .edge (project_edge g e)
  | symm _ a => exact a.symm
  | trans _ _ a b => exact a.trans b

theorem project_link {G : Graph} (g : Markers G) {i : Nat} (h : incident G i) :
    Walk G i (project G i) := by
  by_cases t : i < 2
  · exact .symm (.edge (project_marker g t h))
  · rw [project_fixed (by omega)]; exact .refl _

theorem markers_count {G : Graph} {n : Nat} (g : Markers G) (c : Count G n) :
    Count (Plain G) n := by
  obtain ⟨xs,b,h⟩ := c
  refine ⟨xs.map (project G),?_,by simp [h]⟩
  constructor
  · intro x hx
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hx
    rcases b.valid _ m with ⟨j,e|e⟩
    · exact ⟨_,.inl (project_edge g e)⟩
    · exact ⟨_,.inr (project_edge g e)⟩
  · rw [List.pairwise_map]
    apply b.separate.imp_of_mem
    intro i j u v ne w
    have lift : Walk G (project G i) (project G j) := walk_imp w fun _ _ e => .edge e.2.2
    exact ne (((project_link g (b.valid _ u)).trans lift).trans (project_link g (b.valid _ v)).symm)
  · intro i a
    have t : 2 ≤ i ∧ incident G i := by
      rcases a with ⟨j,e|e⟩
      · exact ⟨e.1,j,.inl e.2.2⟩
      · exact ⟨e.2.1,j,.inr e.2.2⟩
    obtain ⟨j,m,w⟩ := b.cover _ t.2
    have u := project_walk g w
    rw [project_fixed t.1] at u
    exact ⟨_,List.mem_map_of_mem m,u⟩

theorem markers_same {G : Graph} (g : Markers G) : Same G ↔ Query G := by
  constructor
  · rintro ⟨x,y,w⟩
    exact ⟨_,_,project_marker g (by decide) x,project_marker g (by decide) y,project_walk g w⟩
  · rintro ⟨i,j,x,y,w⟩
    have lift : Walk G i j := walk_imp w fun _ _ e => .edge e.2.2
    exact ⟨⟨i,.inr x⟩,⟨j,.inr y⟩,((Walk.edge x).symm.trans lift).trans (.edge y)⟩
end RN
