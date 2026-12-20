import RN32Proof.Gluing
namespace RN
theorem walk_imp {E F : Graph} {i j : Nat} (h : Walk E i j)
    (e : ∀ a b, E a b → Walk F a b) : Walk F i j := by
  induction h with
  | refl => exact .refl _
  | edge a => exact e _ _ a
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b

theorem vertex_iff (es : List Edge) (i : Nat) : i ∈ vertices es ↔ incident (relation es) i := by
  simp only [vertices,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,incident,relation]
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl|rfl⟩
    · exact ⟨y,.inl h⟩
    · exact ⟨x,.inr h⟩
  · rintro ⟨y,h|h⟩
    · exact ⟨(i,y),h,.inl rfl⟩
    · exact ⟨(y,i),h,.inr rfl⟩

theorem walk_incident {G : Graph} {i j : Nat} (h : Walk G i j) :
    incident G i ↔ incident G j := by
  induction h with
  | refl => rfl
  | edge e => exact iff_of_true ⟨_,.inl e⟩ ⟨_,.inr e⟩
  | symm _ a => exact a.symm
  | trans _ _ a b => exact a.trans b

theorem colors_walk (es : List Edge) (i : Nat) : Walk (relation es) i (colors es i) := by
  induction es generalizing i with
  | nil => exact .refl _
  | cons e es ih =>
    have lift (j : Nat) : Walk (relation (e::es)) j (colors es j) :=
      walk_imp (ih j) (fun _ _ a => .edge (List.mem_cons_of_mem _ a))
    have t : colors (e::es) = merge (colors es) e := by cases e; rfl
    rw [t]
    dsimp only [merge]
    split
    · rename_i h
      have w := lift i
      rw [h] at w
      exact ((w.trans (lift _).symm).trans (.symm (.edge (by simp [relation])))).trans (lift _)
    · exact lift _

theorem fixed_color (es : List Edge) (i : Nat) : colors es (colors es i) = colors es i :=
  (color_exact _ _ _).mpr ((reach_walk _ _ _).mpr (colors_walk es i).symm)

theorem vanished_basis (es : List Edge) (out : List Nat) :
    Basis (relation es) (hidden (relation es) (· ∈ out)) (vanished es out) := by
  have rep (x : Nat) (h : x ∈ vanished es out) : x ∈ vertices es ∧ colors es x = x := by
    rw [vanished_eq,(distinct_spec _).2,List.mem_filter] at h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h.1
    exact ⟨(vertex_iff _ _).mpr ((walk_incident (colors_walk _ _)).mp ((vertex_iff _ _).mp hi)),
      fixed_color _ _⟩
  constructor
  · intro x h
    obtain ⟨a,b⟩ := rep x h
    refine ⟨(vertex_iff _ _).mp a,?_⟩
    intro j hj w
    exact (vanished_spec es out x a).mp (by rwa [b]) j hj w.symm
  · have nd : (vanished es out).Nodup := (distinct_spec _).1
    apply nd.imp_of_mem
    intro i j hi hj ne w
    have eq := (color_exact _ _ _).mpr ((reach_walk _ _ _).mpr w)
    rw [(rep i hi).2,(rep j hj).2] at eq
    exact ne eq
  · rintro i ⟨a,b⟩
    exact ⟨_,(vanished_spec _ _ _ ((vertex_iff _ _).mpr a)).mpr fun j h w => b j h w.symm,
      colors_walk es i⟩

theorem idx_min (l : List Nat) (n i : Nat) (hi : i < l.length) (h : l[i] = n) :
    l.idxOf n ≤ i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.idxOf_cons]
    split
    · omega
    · rename_i e
      cases i with
      | zero => simp at h; simp [h] at e
      | succ i =>
        have a := ih i (by simpa using hi) (by simpa using h)
        omega

theorem minimal_port (es : List Edge) (out : List Nat) (x : Nat)
    (live : x ∈ vertices es) (hx : x ∈ out) :
    ∃ i, ∃ hi : i < out.length, label es out x = Int.ofNat i ∧
      Walk (relation es) x out[i] ∧ ∀ j, ∀ hj : j < out.length, Walk (relation es) x out[j] → i ≤ j := by
  let l := out.map (colors es)
  let i := l.idxOf (colors es x)
  have u : i < l.length := List.idxOf_lt_length_of_mem (List.mem_map_of_mem (f:=colors es) hx)
  have v : i < out.length := by simpa [l] using u
  refine ⟨i,v,by simp [label_eq,live,i,l],?_,?_⟩
  · rw [← reach_walk,← color_exact]
    have t := List.getElem_idxOf u
    rw [List.getElem_map] at t
    exact t.symm
  · intro j hj w
    apply idx_min l _ _ (by simpa [l] using hj)
    rw [List.getElem_map,color_exact,reach_walk]
    exact w.symm
end RN
