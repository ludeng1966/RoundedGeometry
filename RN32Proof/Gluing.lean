import RN32Proof.PortMonoid
namespace RN
abbrev Graph := Nat → Nat → Prop
def unionG (L R : Graph) : Graph := fun i j => L i j ∨ R i j
def incident (G : Graph) (x : Nat) := ∃ y, G x y ∨ G y x
def boundaryG (G : Graph) (S : Nat → Prop) : Graph :=
  fun i j => S i ∧ S j ∧ Walk G i j
def Sep (L R : Graph) (S : Nat → Prop) := ∀ x, incident L x → incident R x → S x

theorem extend_color (G : Graph) (S : Nat → Prop) (f : Nat → Nat)
    (constant : ∀ i j, boundaryG G S i j → f i = f j) :
    ∃ g : Nat → Nat, (∀ i, S i → g i = f i) ∧ ∀ i j, G i j → g i = g j := by
  classical
  let sees := fun i => ∃ j, S j ∧ Walk G i j
  let g := fun i => if h : sees i then f (Classical.choose h) else 0
  have eq (i j : Nat) (s : S j) (w : Walk G i j) : g i = f j := by
    have h : sees i := ⟨j,s,w⟩
    obtain ⟨u,v⟩ := Classical.choose_spec h
    simp only [g,dite_eq_left h]
    exact constant _ _ ⟨u,s,v.symm.trans w⟩
  refine ⟨g,fun i s => eq i i s (.refl i),?_⟩
  intro i j e
  by_cases a : sees i
  · obtain ⟨k,b,c⟩ := a
    exact (eq i k b c).trans (eq j k b ((Walk.edge e).symm.trans c)).symm
  · have b : ¬ sees j := fun ⟨k,s,w⟩ => a ⟨k,s,(Walk.edge e).trans w⟩
    simp [g,a,b]

theorem separator_glue {L R : Graph} {S : Nat → Prop} (sep : Sep L R S)
    {i j : Nat} (si : S i) (sj : S j) :
    Walk (unionG L R) i j ↔ Walk (unionG (boundaryG L S) (boundaryG R S)) i j := by
  classical
  rw [← reach_walk,← reach_walk]
  constructor
  · intro h f hf
    obtain ⟨a,u,v⟩ := extend_color L S f (fun _ _ e => hf _ _ (.inl e))
    obtain ⟨b,w,z⟩ := extend_color R S f (fun _ _ e => hf _ _ (.inr e))
    let g := fun x => if incident L x then a x else b x
    have left (x) (l : incident L x) : g x = a x := by simp [g,l]
    have right (x) (r : incident R x) : g x = b x := by
      unfold g; split
      · rename_i l; rw [u x (sep _ l r), w x (sep _ l r)]
      · rfl
    have keep (x) (s : S x) : g x = f x := by unfold g; split <;> simp [u x s,w x s]
    refine (keep _ si).symm.trans ((h g ?_).trans (keep _ sj))
    rintro x y (e|e)
    · rw [left x ⟨y,.inl e⟩,left y ⟨x,.inr e⟩,v x y e]
    · rw [right x ⟨y,.inl e⟩,right y ⟨x,.inr e⟩,z x y e]
  · intro h f hf
    apply h
    rintro x y (e|e)
    · exact (reach_walk L x y).mpr e.2.2 f fun _ _ a => hf _ _ (.inl a)
    · exact (reach_walk R x y).mpr e.2.2 f fun _ _ a => hf _ _ (.inr a)

def hidden (G : Graph) (S : Nat → Prop) (i : Nat) :=
  incident G i ∧ ∀ j, S j → ¬ Walk G i j
theorem sealed_left {L R : Graph} {S : Nat → Prop} (sep : Sep L R S)
    {i : Nat} (hi : hidden L S i) (j : Nat) : Walk (unionG L R) i j ↔ Walk L i j := by
  classical
  constructor
  · intro h
    let f := fun k => if Walk L i k then 1 else 0
    have hf (x y : Nat) (e : unionG L R x y) : f x = f y := by
      have t : Walk L i x ↔ Walk L i y := by
        rcases e with a|a
        · exact ⟨fun b => b.trans (.edge a),fun b => b.trans (.symm (.edge a))⟩
        · have away (k : Nat) (r : incident R k) (b : Walk L i k) : False := by
            have l : incident L k := by
              by_cases v : incident L k
              · exact v
              · let c := fun n => if n = k then 1 else 0
                have p := (reach_walk L i k).mpr b c (by
                  intro u w uw
                  have hu : u ≠ k := by rintro rfl; exact v ⟨w,.inl uw⟩
                  have hw : w ≠ k := by rintro rfl; exact v ⟨u,.inr uw⟩
                  simp [c,hu,hw])
                have ik : i = k := by simpa [c] using p
                exact ik ▸ hi.1
            exact hi.2 k (sep k l r) b
          exact iff_of_false (away x ⟨y,.inl a⟩) (away y ⟨x,.inr a⟩)
      simp [f,t]
    have := (reach_walk _ _ _).mpr h f hf
    simpa [f,Walk.refl] using this
  · intro h
    exact (reach_walk _ _ _).mp fun f hf =>
      (reach_walk _ _ _).mpr h f fun _ _ a => hf _ _ (.inl a)

def exposed (m : Nat) := (Array.range (2*m+2)).map fun i => if i < m then i else i+m
theorem join_count (m : Nat) (l r : Summary) :
    (joinSummary m l r).closed = l.closed + r.closed +
      (vanished (seamEdges m l r).toList (exposed m).toList).length := rfl
theorem join_slots (m : Nat) (l r : Summary) :
    (joinSummary m l r).ports =
      (exposed m).map (label (seamEdges m l r).toList (exposed m).toList) := rfl
structure Basis (G : Graph) (P : Nat → Prop) (xs : List Nat) : Prop where
  valid : ∀ x ∈ xs, P x
  separate : xs.Pairwise (fun i j => ¬ Walk G i j)
  cover : ∀ i, P i → ∃ x ∈ xs, Walk G i x

theorem sealed_right {L R : Graph} {S : Nat → Prop} (sep : Sep L R S)
    {i : Nat} (hi : hidden R S i) (j : Nat) : Walk (unionG L R) i j ↔ Walk R i j := by
  have eq : unionG L R = unionG R L := by funext x y; exact propext (Or.comm)
  rw [eq]
  exact sealed_left (fun k r l => sep k l r) hi j

def seamGraph (L R : Graph) (S : Nat → Prop) := unionG (boundaryG L S) (boundaryG R S)
def lost (L R : Graph) (S O : Nat → Prop) (i : Nat) :=
  S i ∧ ∀ j, O j → ¬ Walk (seamGraph L R S) i j

theorem closed_basis {L R : Graph} {S O : Nat → Prop} (sep : Sep L R S)
    (outer : ∀ i, O i → S i) (active : ∀ i, S i → incident (unionG L R) i)
    {a b c : List Nat} (A : Basis L (hidden L S) a) (B : Basis R (hidden R S) b)
    (C : Basis (seamGraph L R S) (lost L R S O) c) :
    Basis (unionG L R) (hidden (unionG L R) O) (a ++ b ++ c) := by
  have left (x) (hx : x ∈ a) := A.valid x hx
  have right (x) (hx : x ∈ b) := B.valid x hx
  have seam (x) (hx : x ∈ c) := C.valid x hx
  have lr (x) (hx : x ∈ a) (y) (hy : y ∈ b) (e : Walk (unionG L R) x y) : False := by
    have l := left x hx
    have r := right y hy
    have w := (sealed_left sep l y).mp e
    by_cases t : incident L y
    · exact l.2 y (sep y t r.1) w
    · classical
      let f := fun i => if i = y then 1 else 0
      have h := (reach_walk L x y).mpr w f (by
        intro i j u
        have m : i ≠ y := by rintro rfl; exact t ⟨j,.inl u⟩
        have n : j ≠ y := by rintro rfl; exact t ⟨i,.inr u⟩
        simp [f,m,n])
      have eq : x = y := by simpa [f] using h
      exact t (eq ▸ l.1)
  constructor
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (u|u)|u
    · obtain ⟨k,h⟩ := (left x u).1
      exact ⟨⟨k,h.imp Or.inl Or.inl⟩,fun j o w =>
        (left x u).2 j (outer j o) ((sealed_left sep (left x u) j).mp w)⟩
    · obtain ⟨k,h⟩ := (right x u).1
      exact ⟨⟨k,h.imp Or.inr Or.inr⟩,fun j o w =>
        (right x u).2 j (outer j o) ((sealed_right sep (right x u) j).mp w)⟩
    · have h := seam x u
      exact ⟨active x h.1,fun j o w => h.2 j o ((separator_glue sep h.1 (outer j o)).mp w)⟩
  · rw [List.pairwise_append,List.pairwise_append]
    refine ⟨⟨A.separate.imp_of_mem ?_,B.separate.imp_of_mem ?_,lr⟩,C.separate.imp_of_mem ?_,?_⟩
    · exact fun hx _ h e => h ((sealed_left sep (left _ hx) _).mp e)
    · exact fun hx _ h e => h ((sealed_right sep (right _ hx) _).mp e)
    · exact fun hx hy h e => h ((separator_glue sep (seam _ hx).1 (seam _ hy).1).mp e)
    · intro i hi j hj w
      rcases List.mem_append.mp hi with u|u
      · exact (left i u).2 j (seam j hj).1 ((sealed_left sep (left i u) j).mp w)
      · exact (right i u).2 j (seam j hj).1 ((sealed_right sep (right i u) j).mp w)
  · intro i h
    by_cases t : ∃ j, S j ∧ Walk (unionG L R) i j
    · obtain ⟨j,s,w⟩ := t
      have l : lost L R S O j := ⟨s,fun k o e =>
        h.2 k o (w.trans ((separator_glue sep s (outer k o)).mpr e))⟩
      obtain ⟨x,u,v⟩ := C.cover j l
      exact ⟨x,by simp [u],w.trans ((separator_glue sep s (seam x u).1).mpr v)⟩
    · have side : incident L i ∨ incident R i := by
        obtain ⟨j,(e|e)|(e|e)⟩ := h.1
        · exact .inl ⟨j,.inl e⟩
        · exact .inr ⟨j,.inl e⟩
        · exact .inl ⟨j,.inr e⟩
        · exact .inr ⟨j,.inr e⟩
      rcases side with u|u
      · have l : hidden L S i := ⟨u, fun j s w => t ⟨j,s,(reach_walk _ _ _).mp
          fun f hf => (reach_walk _ _ _).mpr w f fun _ _ e => hf _ _ (.inl e)⟩⟩
        obtain ⟨x,m,v⟩ := A.cover i l
        exact ⟨x,by simp [m],(sealed_left sep l x).mpr v⟩
      · have r : hidden R S i := ⟨u, fun j s w => t ⟨j,s,(reach_walk _ _ _).mp
          fun f hf => (reach_walk _ _ _).mpr w f fun _ _ e => hf _ _ (.inr e)⟩⟩
        obtain ⟨x,m,v⟩ := B.cover i r
        exact ⟨x,by simp [m],(sealed_right sep r x).mpr v⟩
end RN
