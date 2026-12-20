import RN32Proof.PortMonoid
namespace RN

structure ColorClass where
  tag : Nat
  weight : Nat
  members : List Nat
  deriving Inhabited

structure ClassTable where
  owner : Array Nat
  groups : Array ColorClass

def initClasses (size : Nat) : ClassTable :=
  ⟨Array.range size,(Array.range size).map fun idx => ⟨idx,1,[idx]⟩⟩

def transferOwners (owners : Array Nat) (members : List Nat) (target : Nat) :=
  members.foldl (fun table idx => table.setIfInBounds idx target) owners

def joinClasses (table : ClassTable) (keep drop tag : Nat) : ClassTable :=
  let ⟨owners,groups⟩ := table
  let large := groups[keep]!
  let small := groups[drop]!
  let combined : ColorClass := ⟨tag,large.weight+small.weight,small.members ++ large.members⟩
  ⟨transferOwners owners small.members keep,
   (groups.setIfInBounds drop ⟨0,0,[]⟩).setIfInBounds keep combined⟩

def linkClasses (edge : Edge) (table : ClassTable) : ClassTable :=
  let src := table.owner[edge.1]!
  let dst := table.owner[edge.2]!
  if src = dst then table else
  let tag := table.groups[src]!.tag
  if table.groups[src]!.weight < table.groups[dst]!.weight then joinClasses table dst src tag
  else joinClasses table src dst tag

structure ClassInvariant (size : Nat) (color : Nat → Nat) (table : ClassTable) : Prop where
  ownerSize : table.owner.size = size
  groupSize : table.groups.size = size
  bound : ∀ idx < size, table.owner[idx]! < size
  members : ∀ key < size, ∀ idx < size, idx ∈ table.groups[key]!.members ↔ table.owner[idx]! = key
  weight : ∀ key < size, table.groups[key]!.members.length = table.groups[key]!.weight
  exactTag : ∀ idx < size, table.groups[table.owner[idx]!]!.tag = color idx
  unique : ∀ left < size, ∀ right < size,
    table.owner[left]! = table.owner[right]! ↔ color left = color right

theorem initClasses_spec (size : Nat) : ClassInvariant size id (initClasses size) := by
  constructor
  · simp [initClasses]
  · simp [initClasses]
  · intro idx hi; simp [initClasses,getElem!_pos,hi]
  · intro key hk idx hi; simp [initClasses,getElem!_pos,hk,hi]
  · intro key hk; simp [initClasses,getElem!_pos,hk]
  · intro idx hi; simp [initClasses,getElem!_pos,hi]
  · intro left hl right hr; simp [initClasses,getElem!_pos,hl,hr]

theorem write_read {elem : Type} [Inhabited elem] (table : Array elem)
    (key : Nat) (val : elem) (idx : Nat) (bound : idx < table.size) :
    (table.setIfInBounds key val)[idx]! = if idx = key then val else table[idx]! := by
  rw [getElem!_pos _ _ (by simpa using bound),Array.getElem_setIfInBounds bound,
    getElem!_pos table idx bound]
  simp only [eq_comm]

theorem transfer_spec (owners : Array Nat) (members : List Nat) (target : Nat) :
    (transferOwners owners members target).size = owners.size ∧ ∀ idx < owners.size,
    (transferOwners owners members target)[idx]! = if idx ∈ members then target else owners[idx]! := by
  induction members generalizing owners with
  | nil => simp [transferOwners]
  | cons head tail ih =>
    obtain ⟨length,lookup⟩ := ih (owners.setIfInBounds head target)
    rw [show transferOwners owners (head::tail) target =
      transferOwners (owners.setIfInBounds head target) tail target from rfl]
    refine ⟨by simpa using length,fun idx hi => ?_⟩
    rw [lookup idx (by simpa using hi),write_read _ _ _ _ hi]
    simp only [List.mem_cons]
    grind

theorem joinClasses_spec {size keep drop : Nat} {color : Nat → Nat} {table : ClassTable}
    (ok : ClassInvariant size color table) (hk : keep < size) (hd : drop < size)
    (different : keep ≠ drop) (next : Nat → Nat)
    (tag : Nat) (newTag : ∀ idx < size,
      next idx = if table.owner[idx]! = keep ∨ table.owner[idx]! = drop then tag else color idx)
    (fresh : ∀ idx < size, color idx = tag → table.owner[idx]! = keep ∨ table.owner[idx]! = drop) :
    ClassInvariant size next (joinClasses table keep drop tag) := by
  let merged := joinClasses table keep drop tag
  have sizeO : merged.owner.size = size :=
    (transfer_spec table.owner table.groups[drop]!.members keep).1.trans ok.ownerSize
  have sizeG : merged.groups.size = size := by simp [merged,joinClasses,ok.groupSize]
  have owner (idx) (hi : idx < size) :
      merged.owner[idx]! = if table.owner[idx]! = drop then keep else table.owner[idx]! := by
    have prior := (transfer_spec table.owner table.groups[drop]!.members keep).2 idx
      (by rw [ok.ownerSize]; exact hi)
    simpa only [merged,joinClasses,ok.members drop hd idx hi] using prior
  have group (key) (bound : key < size) : merged.groups[key]! =
      if key = keep then ⟨tag,table.groups[keep]!.weight+table.groups[drop]!.weight,
        table.groups[drop]!.members ++ table.groups[keep]!.members⟩
      else if key = drop then ⟨0,0,[]⟩ else table.groups[key]! := by
    have limit : key < table.groups.size := by rwa [ok.groupSize]
    dsimp only [merged,joinClasses]
    rw [write_read _ _ _ _ (by simpa using limit),write_read _ _ _ _ limit]
  have bounded (idx) (hi : idx < size) : merged.owner[idx]! < size := by
    rw [owner idx hi]; split
    · exact hk
    · exact ok.bound idx hi
  refine ⟨sizeO,sizeG,bounded,?_,?_,?_,?_⟩
  · intro key limit idx hi
    rw [group key limit,owner idx hi]
    split
    · simp only [List.mem_append,ok.members drop hd idx hi,ok.members keep hk idx hi]; grind
    · split
      · simp only [List.not_mem_nil]; grind
      · rw [ok.members key limit idx hi]; grind
  · intro key limit
    rw [group key limit]
    split
    · simp [ok.weight _ hd,ok.weight _ hk,Nat.add_comm]
    · split
      · rfl
      · exact ok.weight key limit
  · intro idx hi
    rw [group _ (bounded idx hi),owner idx hi,newTag idx hi]
    have := ok.exactTag idx hi
    split <;> grind
  · intro left hl right hr
    rw [owner left hl,owner right hr,newTag left hl,newTag right hr]
    have := ok.unique left hl right hr
    have leftTag := fresh left hl
    have rightTag := fresh right hr
    grind

theorem linkClasses_spec {size : Nat} {edge : Edge} {color : Nat → Nat} {table : ClassTable}
    (ok : ClassInvariant size color table) (src : edge.1 < size) (dst : edge.2 < size) :
    ClassInvariant size (merge color edge) (linkClasses edge table) := by
  unfold linkClasses
  dsimp only
  rw [ok.exactTag _ src]
  split
  · rename_i eq
    have same := (ok.unique _ src _ dst).mp eq
    have fixed : merge color edge = color := by
      funext idx; dsimp only [merge]; split <;> grind
    rw [fixed]; exact ok
  · rename_i ne
    have source (idx) (hi : idx < size) := ok.unique idx hi _ src
    have target (idx) (hi : idx < size) := ok.unique idx hi _ dst
    split
    · apply joinClasses_spec ok (ok.bound _ dst) (ok.bound _ src) (Ne.symm ne)
      · intro idx hi; simp only [merge,target idx hi,source idx hi]; grind
      · exact fun idx hi eq => .inr ((source idx hi).mpr eq)
    · apply joinClasses_spec ok (ok.bound _ src) (ok.bound _ dst) ne
      · intro idx hi; simp only [merge,target idx hi,source idx hi]; grind
      · exact fun idx hi eq => .inl ((source idx hi).mpr eq)

end RN
