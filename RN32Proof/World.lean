import RN32Proof.BlockGraph
import RN32Proof.Rename
namespace RN
def sites (m : Nat) (l h : Int) :=
  [0,1] ++ ((List.range m).map (code m l)) ++ ((List.range m).map (code m h))
def Port (m : Nat) (l h : Int) (i : Nat) :=
  i < 2 ∨ (wordAt m i < m ∧ (layer m i = l ∨ layer m i = h))
theorem sites_spec (m : Nat) (l h : Int) : (fun i => i ∈ sites m l h) = Port m l h := by
  funext i; apply propext
  simp only [sites,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,List.mem_range,Port]
  constructor
  · rintro (((e|e)|⟨w,hw,rfl⟩)|⟨w,hw,rfl⟩)
    · omega
    · omega
    · rw [(decode m l w (by omega)).1,(decode m l w (by omega)).2]; omega
    · rw [(decode m h w (by omega)).1,(decode m h w (by omega)).2]; omega
  · rintro (a|⟨b,c⟩)
    · omega
    by_cases u : i < 2
    · omega
    have t := recode m i (by omega)
    rcases c with v|v
    · rw [v] at t; exact .inl (.inr ⟨_,b,t⟩)
    · rw [v] at t; exact .inr ⟨_,b,t⟩

def Here (m : Nat) (l h : Int) (i : Nat) :=
  2 ≤ i ∧ wordAt m i < m ∧ l ≤ layer m i ∧ layer m i ≤ h
def block (s : Stmt) (o : Bool) (i : Nat) :=
  cell s o (layer s.words.size i) (wordAt s.words.size i)
def marked (s : Stmt) (o : Bool) (i j : Nat) :=
  j < 2 ∧ j < s.pins.size ∧ j < s.pts.size ∧ s.pins[j]![0]! = layer s.words.size i ∧
  admissible s o s.pts[j]! ∧ containsPt (block s o i) s.pins[j]!
def World (s : Stmt) (o : Bool) (l h : Int) : Graph :=
  let m := s.words.size
  fun i j => Here m l h i ∧ liveND (block s o i) ∧
    (marked s o i j ∨ (Here m l h j ∧ liveND (block s o j) ∧
      layer m i ≤ layer m j + 1 ∧ layer m j ≤ layer m i + 1 ∧ touch o (block s o i) (block s o j)))

instance worldDec (s : Stmt) (o : Bool) (l h : Int) (i j : Nat) :
    Decidable (World s o l h i j) := by
  unfold World Here liveND Seg.live marked; infer_instance

theorem world_join (s : Stmt) (o : Bool) {l k h : Int} (a : l < k) (b : k < h) :
    World s o l h = unionG (World s o l k) (World s o k h) := by
  funext i j; apply propext
  simp only [unionG,World,Here]
  grind

theorem located {s : Stmt} {o : Bool} {l h : Int} {i : Nat} (t : incident (World s o l h) i) :
    i < 2 ∨ Here s.words.size l h i := by
  rcases t with ⟨j,e|e⟩
  · exact .inr e.1
  · rcases e.2.2 with m|u
    · exact .inl m.1
    · exact .inr u.1

theorem interface_world (s : Stmt) (o : Bool) {l k h : Int} (a : l < k) (b : k < h) :
    Interface (World s o l k) (World s o k h) (Port s.words.size l k)
      (Port s.words.size k h) (Port s.words.size l h) := by
  constructor
  · intro i x y
    have := located x; have := located y
    unfold Here Port at *; omega
  · intro i x v; have := located x; unfold Here Port at *; omega
  · intro i y v; have := located y; unfold Here Port at *; omega

def smallEdges (s : Stmt) (o : Bool) (l h : Int) :=
  let p := sites s.words.size l h
  p.flatMap fun i => (p.filter (fun j => decide (World s o l h i j))).map fun j => (i,j)
theorem leaf_graph (s : Stmt) (o : Bool) {l h : Int} (short : h-l ≤ 1) :
    relation (smallEdges s o l h) = World s o l h := by
  have aux (i) (t : incident (World s o l h) i) : i ∈ sites s.words.size l h := by
    change (fun j => j ∈ sites s.words.size l h) i
    rw [sites_spec]
    have := located t; unfold Here Port at *; omega
  funext i j; apply propext
  simp only [relation,smallEdges,List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq,
    Prod.mk.injEq]
  constructor
  · rintro ⟨x,_,y,⟨_,w⟩,rfl,rfl⟩; exact w
  · intro e; exact ⟨i,aux i ⟨j,.inl e⟩,j,⟨aux j ⟨i,.inr e⟩,e⟩,rfl,rfl⟩

def startFrame (s : Stmt) (o : Bool) (l h : Int) :=
  contract (smallEdges s o l h) (sites s.words.size l h) 0
theorem start_exact (s : Stmt) (o : Bool) {l h : Int} (short : h-l ≤ 1) :
    Exact (World s o l h) (Port s.words.size l h) (startFrame s o l h) := by
  have t := base_exact (smallEdges s o l h) (sites s.words.size l h)
  rw [leaf_graph s o short,sites_spec] at t
  exact t
theorem join_exact {s : Stmt} {o : Bool} {l k h : Int} {x y : Frame} (a : l < k) (b : k < h)
    (hx : Exact (World s o l k) (Port s.words.size l k) x)
    (hy : Exact (World s o k h) (Port s.words.size k h) y) :
    Exact (World s o l h) (Port s.words.size l h) (combine x y (sites s.words.size l h)) := by
  rw [world_join s o a b,← sites_spec]
  exact combine_exact _ hx hy (by rw [sites_spec]; exact interface_world s o a b)
theorem moving (m i : Nat) (p : Int) (hi : 2 ≤ i) :
    2 ≤ move m p i ∧ layer m (move m p i) = layer m i+p ∧
    wordAt m (move m p i) = wordAt m i := by
  unfold move; rw [ite_eq_right (by omega)]
  exact ⟨by unfold code; omega,decode _ _ _ (Nat.mod_lt _ (Nat.succ_pos m))⟩
theorem here_move (m i : Nat) (p l k : Int) :
    Here m (l+p) (k+p) (move m p i) ↔ Here m l k i := by
  unfold Here
  by_cases t : 2 ≤ i
  · obtain ⟨a,b,c⟩ := moving m i p t
    rw [b,c]; omega
  · rw [show move m p i = i by simp [move,show i < 2 by omega]]; omega

theorem port_move (m : Nat) (p l k : Int) :
    (fun i => Port m l k (move m (-p) i)) = Port m (l+p) (k+p) := by
  funext i; apply propext; unfold Port
  by_cases t : 2 ≤ i
  · obtain ⟨a,b,c⟩ := moving m i (-p) t
    rw [b,c]; omega
  · rw [show move m (-p) i = i by simp [move,show i < 2 by omega]]; omega

theorem unmarked {s : Stmt} {o : Bool} {l h a b : Int} (cp : CopyOK s o l h)
    (la : l ≤ a) (bh : b ≤ h) (i j : Nat) :
    World s o a b i j ↔ Here s.words.size a b i ∧ Here s.words.size a b j ∧
      liveND (block s o i) ∧ liveND (block s o j) ∧
      layer s.words.size i ≤ layer s.words.size j+1 ∧ layer s.words.size j ≤ layer s.words.size i+1 ∧
      touch o (block s o i) (block s o j) := by
  constructor
  · rintro ⟨x,y,m|⟨u,v,z⟩⟩
    · have := cp.2.2.2.1 j m.2.1
      have := m.2.2.2.1
      unfold Here at x; omega
    · exact ⟨x,u,y,v,z⟩
  · rintro ⟨x,u,y,v,z⟩; exact ⟨x,y,.inr ⟨u,v,z⟩⟩

theorem world_move {s : Stmt} {o : Bool} {l h : Int} (cp : CopyOK s o l h) (i j : Nat) :
    let p := (h-l)/2
    let f := move s.words.size p
    World s o (l+p) (l+p+p) (f i) (f j) ↔ World s o l (l+p) i j := by
  intro p f
  have pos := cp.1
  have even := cp.2.1
  dsimp only [f]
  rw [unmarked cp (by omega) (by omega),unmarked cp (by omega) (by omega),
    here_move,here_move]
  by_cases x : Here s.words.size l (l+p) i
  case neg => simp [x]
  by_cases y : Here s.words.size l (l+p) j
  case neg => simp [y]
  obtain ⟨_,a,b⟩ := moving _ _ p x.1
  obtain ⟨_,c,d⟩ := moving _ _ p y.1
  have t := copy_edges cp x.2.1 y.2.1 x.2.2.1 x.2.2.2 y.2.2.1 y.2.2.2
  have u := (copy_edges cp y.2.1 x.2.1 y.2.2.1 y.2.2.2 x.2.2.1 x.2.2.2).1
  unfold block
  rw [a,b,c,d,t.1,u]
  by_cases e : liveND (cell s o (layer s.words.size i) (wordAt s.words.size i))
  case neg => simp [e]
  by_cases g : liveND (cell s o (layer s.words.size j) (wordAt s.words.size j))
  case neg => simp [g]
  rw [t.2 e g]
  simp [Int.add_right_comm _ p 1]

theorem copy_exact {s : Stmt} {o : Bool} {l k h : Int} {x : Frame}
    (_a : l < k) (e : k-l = h-k) (cp : CopyOK s o l h)
    (hx : Exact (World s o l k) (Port s.words.size l k) x) :
    Exact (World s o k h) (Port s.words.size k h) (renameFrame (move s.words.size ((h-l)/2)) x) := by
  let p := (h-l)/2
  let m := s.words.size
  have kEq : l+p = k := by omega
  have hEq : k+p = h := by omega
  have fg (i) : move m p (move m (-p) i) = i := by simpa using move_inv m (-p) i
  have g : Pull (move m (-p)) (World s o l k) = World s o k h := by
    funext i j; apply propext
    have t := world_move cp (move m (-p) i) (move m (-p) j)
    change World s o (l+p) (l+p+p) (move m p (move m (-p) i)) (move m p (move m (-p) j)) ↔
      World s o l (l+p) _ _ at t
    rw [fg,fg,kEq,hEq] at t
    exact t.symm
  have t := rename_exact (move_inv m p) fg hx
  rw [g,port_move m p l k,kEq,hEq] at t
  exact t
end RN
