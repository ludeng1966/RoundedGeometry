import RN32Proof.Append
namespace RN
variable {s : Stmt} {o : Bool} {l h p k : Int} {M : Nat}
theorem mask_plain (cp : AppendOK s o l h p k M) {a b : Int}
    (la : l ≤ a) (bh : b ≤ h) (i j : Nat) :
    masked s o a b M i j ↔ Here s.words.size a b i ∧ Here s.words.size a b j ∧
      M.testBit (wordAt s.words.size i) ∧ M.testBit (wordAt s.words.size j) ∧
      liveND (block s o i) ∧ liveND (block s o j) ∧
      layer s.words.size i ≤ layer s.words.size j+1 ∧ layer s.words.size j ≤ layer s.words.size i+1 ∧
      touch o (block s o i) (block s o j) := by
  constructor
  · rintro ⟨⟨x,y,m|⟨u,v,z⟩⟩,r,t⟩
    · have := cp.2.2.2.2.2.1 j m.2.1
      have := m.2.2.2.1
      unfold Here at x; omega
    · exact ⟨x,u,r.resolve_left (by have := x.1; omega),t.resolve_left (by have := u.1; omega),y,v,z⟩
  · rintro ⟨x,u,r,t,y,v,z⟩; exact ⟨⟨x,y,.inr ⟨u,v,z⟩⟩,.inr r,.inr t⟩

theorem mask_move (cp : AppendOK s o l h p k M) (i j : Nat) :
    let D := h-l-p
    let f := move s.words.size D
    masked s o (l+D) (l+p+D) M (f i) (f j) ↔ masked s o l (l+p) M i j := by
  intro D f
  have pos := cp.1
  have bd := append_bounds cp
  dsimp only [f]
  rw [mask_plain cp (by unfold D;omega) (by unfold D;omega),mask_plain cp (by omega) (by omega),
    here_move,here_move]
  by_cases x : Here s.words.size l (l+p) i
  case neg => simp [x]
  by_cases y : Here s.words.size l (l+p) j
  case neg => simp [y]
  obtain ⟨_,a,b⟩ := moving _ _ D x.1
  obtain ⟨_,c,d⟩ := moving _ _ D y.1
  unfold block
  rw [a,b,c,d]
  by_cases r : M.testBit (wordAt s.words.size i) = true
  case neg => simp [r]
  by_cases u : M.testBit (wordAt s.words.size j) = true
  case neg => simp [u]
  have t := append_edges cp x.2.1 r y.2.1 u x.2.2.1 x.2.2.2 y.2.2.1 y.2.2.2
  have v := (append_edges cp y.2.1 u x.2.1 r y.2.2.1 y.2.2.2 x.2.2.1 x.2.2.2).1
  unfold D
  rw [t.1,v]
  by_cases e : liveND (cell s o (layer s.words.size i) (wordAt s.words.size i))
  case neg => simp [e]
  by_cases g : liveND (cell s o (layer s.words.size j) (wordAt s.words.size j))
  case neg => simp [g]
  rw [t.2 e g]
  simp [Int.add_right_comm _ (h-l-p) 1]

theorem mask_copy (cp : AppendOK s o l h p k M) {x : Frame}
    (hx : Exact (masked s o l (l+p) M) (Port s.words.size l (l+p)) x) :
    Exact (masked s o (h-p) h M) (Port s.words.size (h-p) h)
      (renameFrame (move s.words.size (h-l-p)) x) := by
  let D := h-l-p
  let m := s.words.size
  have fg (i) : move m D (move m (-D) i) = i := by simpa using move_inv m (-D) i
  have g : Pull (move m (-D)) (masked s o l (l+p) M) = masked s o (h-p) h M := by
    funext i j; apply propext
    have t := mask_move cp (move m (-D) i) (move m (-D) j)
    change masked s o (l+D) (l+p+D) M (move m D (move m (-D) i)) (move m D (move m (-D) j)) ↔
        masked s o l (l+p) M _ _ at t
    rw [fg,fg,show l+D = h-p by unfold D;omega,show l+p+D = h by unfold D;omega] at t
    exact t.symm
  have t := rename_exact (move_inv m D) fg hx
  rw [g,port_move m D l (l+p),show l+D = h-p by unfold D;omega,
    show l+p+D = h by unfold D;omega] at t
  exact t

theorem mask_join {x y : Frame} (a : l < k) (b : k < h)
    (hx : Exact (masked s o l k M) (Port s.words.size l k) x)
    (hy : Exact (masked s o k h M) (Port s.words.size k h) y) :
    Exact (masked s o l h M) (Port s.words.size l h) (combine x y (sites s.words.size l h)) := by
  have eq : masked s o l h M = unionG (masked s o l k M) (masked s o k h M) := by
    funext i j; apply propext; simp only [masked,world_join s o a b,unionG]; grind
  rw [eq,← sites_spec]
  apply combine_exact _ hx hy
  rw [sites_spec]
  constructor
  · intro i x y; have := (located_mask x).1; have := (located_mask y).1
    unfold Here Port at *; omega
  · intro i x v; have := (located_mask x).1; unfold Here Port at *; omega
  · intro i y v; have := (located_mask y).1; unfold Here Port at *; omega

theorem mask_repeat {x y : Frame} (cp : AppendOK s o l h p k M)
    (hx : Exact (masked s o l (h-p) M) (Port s.words.size l (h-p)) x)
    (hy : Exact (masked s o l (l+p) M) (Port s.words.size l (l+p)) y) :
    Exact (masked s o l h M) (Port s.words.size l h)
      (combine x (renameFrame (move s.words.size (h-l-p)) y) (sites s.words.size l h)) := by
  have := append_bounds cp; have := cp.1
  exact mask_join (by omega) (by omega) hx (mask_copy cp hy)

def selectedSites (m M : Nat) (l h : Int) :=
  (sites m l h).filter fun i => decide (i < 2 ∨ M.testBit (wordAt m i))
theorem selected_spec (m M : Nat) (l h : Int) (i : Nat) :
    i ∈ selectedSites m M l h ↔ Port m l h i ∧ keeps m M i := by
  have t := congrFun (sites_spec m l h) i
  simp only [selectedSites,List.mem_filter,decide_eq_true_eq,keeps]; rw [← t]

instance maskedDec (s : Stmt) (o : Bool) (l h : Int) (M i j : Nat) :
    Decidable (masked s o l h M i j) := by unfold masked keeps; infer_instance

def leafGraphD (s : Stmt) (o : Bool) (l h : Int) (M : Nat) :=
  let a := selectedSites s.words.size M l h
  a.flatMap fun i => (a.filter fun j => decide (masked s o l h M i j)).map fun j => (i,j)

theorem mask_leaf (s : Stmt) (o : Bool) (M : Nat) (short : h-l ≤ 1) :
    Exact (masked s o l h M) (Port s.words.size l h) ⟨leafGraphD s o l h M,0⟩ := by
  have aux (i) (t : incident (masked s o l h M) i) : i ∈ selectedSites s.words.size M l h := by
    rw [selected_spec]
    obtain ⟨a,b⟩ := located_mask t
    exact ⟨by unfold Here Port at *; omega,b⟩
  have eq : relation (leafGraphD s o l h M) = masked s o l h M := by
    funext i j; apply propext
    simp only [relation,leafGraphD,List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq,
      Prod.mk.injEq]
    constructor
    · rintro ⟨x,_,y,⟨_,w⟩,rfl,rfl⟩; exact w
    · intro e; exact ⟨i,aux i ⟨j,.inl e⟩,j,⟨aux j ⟨i,.inr e⟩,e⟩,rfl,rfl⟩
  have port (i) (t : incident (masked s o l h M) i) := ((selected_spec _ _ _ _ _).mp (aux i t)).1
  refine ⟨?_,[],⟨by simp,by simp,?_⟩,rfl⟩
  · simp only [Trace,eq]; exact ⟨fun i => ⟨fun h => ⟨h,port i h⟩,And.left⟩,by simp⟩
  · rintro i ⟨t,u⟩; exact False.elim (u i (port i t) (.refl _))

theorem full_mask (s : Stmt) (o : Bool) (l h : Int) :
    masked s o l h (2^s.words.size-1) = World s o l h := by
  funext i j; apply propext
  have keep (x) (t : incident (World s o l h) x) : keeps s.words.size (2^s.words.size-1) x := by
    rcases located t with a|a
    · exact .inl a
    · right; simp [Nat.testBit_two_pow_sub_one,a.2.1]
  exact ⟨And.left,fun e => ⟨e,keep i ⟨j,.inl e⟩,keep j ⟨i,.inr e⟩⟩⟩
end RN