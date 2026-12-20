namespace RN
abbrev Edge := Nat × Nat
structure Summary where
  ports : Array Int
  closed : Nat
  deriving Inhabited, Repr
def merge (c : Nat → Nat) (e : Edge) : Nat → Nat :=
  let a := c e.1
  let b := c e.2
  fun i => if c i = b then a else c i

-- A graph path is indistinguishability under all edge-constant labellings.
def Reach (E : Nat → Nat → Prop) (i j : Nat) :=
  ∀ f : Nat → Nat, (∀ x y, E x y → f x = f y) → f i = f j
def relation (es : List Edge) (x y : Nat) := (x,y) ∈ es
def repaint : List Edge → Nat → Nat
  | [], i => i
  | (a,b)::tail, i =>
    let z := repaint tail i
    if z = b then a else z
def paints : List Edge → List Edge
  | [] => []
  | (i,j)::tail =>
    let t := paints tail
    (repaint t i,repaint t j) :: t
def colors (es : List Edge) := repaint (paints es)
theorem color_exact (es : List Edge) (i j : Nat) :
    colors es i = colors es j ↔ Reach (relation es) i j := by
  induction es generalizing i j with
  | nil =>
    constructor
    · intro e; change i = j at e; subst j; exact fun _ _ => rfl
    · intro h; exact h id (by simp [relation])
  | cons e es ih =>
    have hm : colors (e :: es) = merge (colors es) e := by cases e; rfl
    rw [hm]
    constructor
    · intro h f hf
      have old (x y : Nat) (a : colors es x = colors es y) : f x = f y :=
        (ih x y).mp a f (fun u v uv => hf u v (List.mem_cons_of_mem _ uv))
      have new := hf e.1 e.2 (by simp [relation])
      dsimp only [merge] at h
      split at h <;> split at h <;> grind
    · intro h
      apply h
      intro x y xy
      simp only [relation,List.mem_cons] at xy
      rcases xy with a|a
      · subst e; simp [merge]
      · have t := (ih x y).mpr (fun _ hf => hf x y a)
        simp [merge,t]


theorem glue (L R : Nat → Nat → Prop) (i j : Nat) :
    Reach (fun x y => L x y ∨ R x y) i j ↔
    Reach (fun x y => Reach L x y ∨ Reach R x y) i j := by
  constructor
  · intro h f hf
    apply h f
    rintro x y (a|a)
    · exact hf x y (.inl fun _ g => g x y a)
    · exact hf x y (.inr fun _ g => g x y a)
  · intro h f hf
    apply h f
    rintro x y (a|a)
    · exact a f fun x y t => hf x y (.inl t)
    · exact a f fun x y t => hf x y (.inr t)

inductive Walk (E : Nat → Nat → Prop) : Nat → Nat → Prop where
  | refl (i) : Walk E i i
  | edge {i j} : E i j → Walk E i j
  | symm {i j} : Walk E i j → Walk E j i
  | trans {i j k} : Walk E i j → Walk E j k → Walk E i k

theorem reach_walk (E : Nat → Nat → Prop) (i j : Nat) : Reach E i j ↔ Walk E i j := by
  constructor
  · intro h
    classical
    let f := fun k => if Walk E i k then 1 else 0
    have hf (x y) (e : E x y) : f x = f y := by
      have t : Walk E i x ↔ Walk E i y :=
        ⟨fun a => a.trans (.edge e),fun a => a.trans (.symm (.edge e))⟩
      simp [f,t]
    have g := h f hf
    simpa [f,Walk.refl] using g
  · intro h f hf
    induction h with
    | refl => rfl
    | edge e => exact hf _ _ e
    | symm _ ih => exact ih.symm
    | trans _ _ h₁ h₂ => exact h₁.trans h₂

def vertices (es : List Edge) := es.flatMap fun e => [e.1,e.2]
def label (es : List Edge) (out : List Nat) (i : Nat) : Int :=
  let t := paints es
  if i ∈ vertices es then Int.ofNat ((out.map (repaint t)).idxOf (repaint t i)) else -1
theorem label_eq (es : List Edge) (out : List Nat) (i : Nat) : label es out i =
  if i ∈ vertices es then Int.ofNat ((out.map (colors es)).idxOf (colors es i)) else -1 := rfl
def distinct : List Nat → List Nat
  | [] => []
  | i::is => if i ∈ is then distinct is else i :: distinct is
theorem distinct_spec (xs : List Nat) : (distinct xs).Nodup ∧ ∀ i, i ∈ distinct xs ↔ i ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    rw [distinct]; split <;> simp [ih.1,ih.2] <;> grind

def vanished (es : List Edge) (out : List Nat) :=
  let table := paints es
  let exposed := out.map (repaint table)
  distinct (((vertices es).map (repaint table)).filter (fun c => !exposed.contains c))
theorem vanished_eq (es : List Edge) (out : List Nat) : vanished es out =
  distinct (((vertices es).map (colors es)).filter (fun c => !(out.map (colors es)).contains c)) := rfl
theorem vanished_spec (es : List Edge) (out : List Nat) (i : Nat) (hi : i ∈ vertices es) :
    colors es i ∈ vanished es out ↔ ∀ j ∈ out, ¬ Walk (relation es) j i := by
  rw [vanished_eq,(distinct_spec _).2]
  simp only [List.mem_filter,List.mem_map,Bool.not_eq_true',List.contains_eq_mem,
    ← reach_walk,← color_exact]
  grind

theorem label_exact (es : List Edge) (out : List Nat) (i j : Nat)
    (hi : i ∈ vertices es) (hj : j ∈ vertices es) (oi : i ∈ out) (oj : j ∈ out) :
    label es out i = label es out j ↔ Walk (relation es) i j := by
  simp only [label_eq,ite_eq_left hi,ite_eq_left hj,← reach_walk,← color_exact]
  constructor
  · intro e
    have a := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_map_of_mem (f:=colors es) oi))
    have b := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_map_of_mem (f:=colors es) oj))
    grind
  · intro e; rw [e]

def summarize (_size : Nat) (out : Array Nat) (edges : Array Edge) (base : Nat) : Summary :=
  let es := edges.toList
  ⟨out.map (label es out.toList),base + (vanished es out.toList).length⟩

def portLinks (n : Nat) (part : Summary) (embed : Nat → Nat) : List Edge :=
  ((List.range n).filter fun idx => part.ports[idx]! ≥ 0).map fun idx =>
    (embed idx, embed part.ports[idx]!.toNat)

def leftSlot (m idx : Nat) := if idx < 2*m then idx else idx+m
def rightSlot (m idx : Nat) := idx+m
def seamEdges (m : Nat) (l r : Summary) : Array Edge :=
  (portLinks (2*m+2) l (leftSlot m) ++ portLinks (2*m+2) r (rightSlot m)).toArray
def joinSummary (m : Nat) (l r : Summary) :=
  summarize (3*m+2) ((Array.range (2*m+2)).map fun i => if i < m then i else i+m)
    (seamEdges m l r) (l.closed+r.closed)
end RN
