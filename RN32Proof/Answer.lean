import RN32Proof.World
namespace RN
theorem basis_le {G : Graph} {P : Region} {xs ys : List Nat} (a : Basis G P xs) (b : Basis G P ys) :
    xs.length ≤ ys.length := by
  classical
  let f := fun i => if h : P i then Classical.choose (b.cover i h) else i
  have pick (i) (m : i ∈ xs) : f i ∈ ys ∧ Walk G i (f i) := by
    simp only [f,dite_eq_left (a.valid i m)]
    exact Classical.choose_spec (b.cover i (a.valid i m))
  have nd : (xs.map f).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply a.separate.imp_of_mem
    intro x y u v n eq
    have w := (pick x u).2
    rw [eq] at w
    exact n (w.trans (pick y v).2.symm)
  have sub : xs.map f ⊆ ys := by
    intro i m
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
    exact (pick x h).1
  simpa using nd.length_le_of_subset sub

theorem basis_unique {G : Graph} {P : Region} {xs ys : List Nat}
    (a : Basis G P xs) (b : Basis G P ys) : xs.length = ys.length :=
  Nat.le_antisymm (basis_le a b) (basis_le b a)

def Count (G : Graph) (n : Nat) := ∃ xs, Basis G (incident G) xs ∧ xs.length = n
def Same (G : Graph) := incident G 0 ∧ incident G 1 ∧ Walk G 0 1
def Correct (G : Graph) (v : Nat × Bool) := Count G v.1 ∧ (v.2 = true ↔ Same G)

theorem correct_unique {G : Graph} {u v : Nat × Bool} (a : Correct G u) (b : Correct G v) :
    u = v := by
  obtain ⟨⟨_,x,h⟩,p⟩ := a
  obtain ⟨⟨_,y,k⟩,q⟩ := b
  exact Prod.ext (h.symm.trans ((basis_unique x y).trans k)) (Bool.eq_iff_iff.mpr (p.trans q.symm))

def finish (f : Frame) : Nat × Bool :=
  (f.closed+(vanished f.es []).length,
    (vertices f.es).contains 0 && (vertices f.es).contains 1 && colors f.es 0 == colors f.es 1)

theorem finish_exact {G : Graph} {A : Region} {f : Frame} (ex : Exact G A f)
    (q₀ : A 0) (q₁ : A 1) : Correct G (finish f) := by
  obtain ⟨t,xs,x,n⟩ := ex
  constructor
  · let ys := vanished f.es []
    have y : Basis (relation f.es) (incident (relation f.es)) ys := by
      have e : hidden (relation f.es) (· ∈ ([] : List Nat)) = incident (relation f.es) := by
        funext i; simp [hidden]
      have v := vanished_basis f.es []
      rw [e] at v; exact v
    have ext (j) (m : j ∈ ys) := (t.1 j).mp (y.valid j m)
    refine ⟨xs++ys,?_,by simp [finish,n,ys]⟩
    constructor
    · intro i h
      rcases List.mem_append.mp h with u|u
      · exact (x.valid i u).1
      · exact (ext i u).1
    · rw [List.pairwise_append]
      refine ⟨x.separate,y.separate.imp_of_mem ?_,?_⟩
      · exact fun u v h w => h ((t.2 _ _ (ext _ u).2 (ext _ v).2).mpr w)
      · exact fun i u j v w => (x.valid i u).2 j (ext j v).2 w
    · intro i h
      by_cases e : ∃ j, A j ∧ Walk G i j
      · obtain ⟨j,a,w⟩ := e
        obtain ⟨z,m,p⟩ := y.cover j ((t.1 j).mpr ⟨(walk_incident w).mp h,a⟩)
        exact ⟨z,List.mem_append_right _ m,w.trans ((t.2 _ _ a (ext z m).2).mp p)⟩
      · obtain ⟨z,m,w⟩ := x.cover i ⟨h,fun j a v => e ⟨j,a,v⟩⟩
        exact ⟨z,List.mem_append_left _ m,w⟩
  · simp only [finish,Same,Bool.and_eq_true,List.contains_iff_mem,vertex_iff,beq_iff_eq,color_exact,
      reach_walk,t.1,t.2 _ _ q₀ q₁,q₀,q₁,and_true,and_assoc]

def emptyBox (s : Stmt) (o : Bool) := s.axes.any fun t => (t.span o).a > (t.span o).b
def spanY (s : Stmt) (o : Bool) := s.axes[0]!.span o
def fullGraph (s : Stmt) (o : Bool) : Graph :=
  if emptyBox s o then fun _ _ => False else World s o (spanY s o).a (spanY s o).b

theorem empty_correct (s : Stmt) (o : Bool) (e : emptyBox s o = true) :
    Correct (fullGraph s o) (0,false) := by
  simp only [fullGraph,e,ite_true]
  constructor
  · refine ⟨[],⟨by simp,by simp,by simp [incident]⟩,rfl⟩
  · simp [Same,incident]

theorem root_correct (s : Stmt) (o : Bool) (e : emptyBox s o = false) (f : Frame)
    (h : Exact (World s o (spanY s o).a (spanY s o).b)
      (Port s.words.size (spanY s o).a (spanY s o).b) f) :
    Correct (fullGraph s o) (finish f) := by
  simp only [fullGraph,e,Bool.false_eq_true,ite_false]
  exact finish_exact h (.inl (by decide)) (.inl (by decide))
end RN
