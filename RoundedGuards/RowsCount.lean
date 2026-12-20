import RowsClasses
namespace Wiring.Rows
open Pillar
variable {f : Spec} {i j e : Nat} {a b k x y z m n : Int}
variable {c v w l : Nat} {s t : Bool} {r : Int} {p q : Site}

def total (n : Nat) (g : Nat → Nat) := ((List.range n).map g).sum
@[simp] theorem total_zero (g : Nat → Nat) : total 0 g = 0 := rfl
theorem total_succ (n : Nat) (g : Nat → Nat) : total (n+1) g = total n g + g n := by
  simp [total,List.range_succ,List.sum_append]
theorem total_ext {n : Nat} {g h : Nat → Nat} (e : ∀ i, i < n → g i = h i) :
    total n g = total n h := by
  unfold total; congr 1
  exact List.map_congr_left (fun _ t => e _ (List.mem_range.mp t))
theorem total_const (n c : Nat) : total n (fun _ => c) = n*c := by
  induction n with
  | zero => simp
  | succ n ih => rw [total_succ,ih,Nat.succ_mul]
theorem total_add (n : Nat) (g h : Nat → Nat) :
    total n (fun i => g i + h i) = total n g + total n h := by
  induction n with
  | zero => simp
  | succ n ih => rw [total_succ,total_succ,total_succ,ih]; omega
theorem total_swap (n m : Nat) (g : Nat → Nat → Nat) :
    total n (fun i => total m (g i)) = total m (fun j => total n (fun i => g i j)) := by
  induction n with
  | zero => simp [total_const]
  | succ n ih => simp only [total_succ,ih,total_add]
theorem total_zero_iff (n : Nat) (g : Nat → Nat) :
    total n g = 0 ↔ ∀ i, i < n → g i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [total_succ,Nat.add_eq_zero_iff,ih]
    exact ⟨fun h i a => by by_cases e : i=n; exact e.symm ▸ h.2; exact h.1 _ (by omega),
      fun h => ⟨fun i a => h i (by omega),h n (by omega)⟩⟩

def collect (n : Nat) (g : Nat → List Code) := (List.range n).flatMap g
theorem collect_mem {n : Nat} {g : Nat → List Code} {u : Code} :
    u ∈ collect n g ↔ ∃ i, i < n ∧ u ∈ g i := by simp [collect]
theorem collect_size (n : Nat) (g : Nat → List Code) :
    (collect n g).length = total n (fun i => (g i).length) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total_succ,← ih]; simp [collect,List.range_succ]
theorem unique_flat {n : Nat} {g : Nat → List Code}
    (h : ∀ i, i < n → (g i).Nodup)
    (sep : ∀ i j u, u ∈ g i → u ∈ g j → i=j) : (collect n g).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun _ a => h _ (List.mem_range.mp a),?_⟩
  exact List.nodup_range.imp (fun {i j} ne x a y b (e : x=y) => ne (sep i j x a (e.symm ▸ b)))

def islands (f : Spec) (j c i : Nat) :=
  (List.range ((holes f j c i).length-1)).map fun n => Code.island j c i (n+1)
def middles (f : Spec) (j : Nat) :=
  collect f.m (fun c => collect f.d (islands f j c))
def remaining (b u : Nat) := if 2 ≤ b then u-1 else if 1 ≤ b then u else u+1
def nodes (f : Spec) (j : Nat) :=
  (List.range (remaining f.b (failures f j))).map fun n =>
    Code.node j (if 1 ≤ f.b then n+1 else n)
def localCodes (f : Spec) (j : Nat) := nodes f j ++ middles f j
def buses (f : Spec) :=
  (if 1 ≤ f.b then [Code.bus false] else []) ++
  (if 2 ≤ f.b ∧ wins f = false then [Code.bus true] else [])
def allCodes (f : Spec) := buses f ++ collect (N f) (localCodes f)

theorem local_nd (f : Spec) (j : Nat) : (localCodes f j).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.pairwise_map.mpr (List.nodup_range.imp ?_),?_,?_⟩
  · intro a b ne; split <;> simp [ne]
  · apply unique_flat
    · intro c _
      apply unique_flat
      · intro i _
        exact List.pairwise_map.mpr (List.nodup_range.imp (by intro x y ne; simp [ne]))
      intro i l u a b
      simp only [islands,List.mem_map] at a b
      obtain ⟨x,_,rfl⟩ := a; obtain ⟨y,_,e⟩ := b; cases e; rfl
    intro c v u a b
    simp only [collect_mem,islands,List.mem_map] at a b
    obtain ⟨i,_,x,_,rfl⟩ := a; obtain ⟨l,_,y,_,e⟩ := b; cases e; rfl
  intro u a v b
  simp only [nodes,middles,collect_mem,islands,List.mem_map] at a b
  obtain ⟨x,_,rfl⟩ := a; obtain ⟨c,_,i,_,y,_,rfl⟩ := b; simp

def owner : Code → Option Nat
  | .bus _ => none
  | .node j _ | .island j _ _ _ => some j

theorem private_owner {u : Code} (h : u ∈ localCodes f j) : owner u = some j := by
  simp only [localCodes,List.mem_append,nodes,middles,collect_mem,islands,List.mem_map] at h
  rcases h with ⟨_,_,rfl⟩|⟨_,_,_,_,_,_,rfl⟩ <;> rfl

theorem all_nd (f : Spec) : (allCodes f).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_,unique_flat (fun _ _ => local_nd f _) ?_,?_⟩
  · unfold buses; split <;> split <;> simp
  · intro j l u a b; exact Option.some.inj ((private_owner a).symm.trans (private_owner b))
  intro u a v b e; subst v
  obtain ⟨j,_,h⟩ := collect_mem.mp b
  have := private_owner h
  unfold buses at a; split at a <;> split at a <;> simp_all [owner] <;> grind [owner]

theorem all_mem (f : Spec) (u : Code) : u ∈ allCodes f ↔ Valid f u := by
  cases u with
  | bus t =>
    have no : Code.bus t ∉ collect (N f) (localCodes f) := by
      intro h
      obtain ⟨j,_,a⟩ := collect_mem.mp h
      have := private_owner a; contradiction
    simp only [allCodes,List.mem_append,no,or_false]
    cases t <;> unfold buses <;> split <;> split <;> simp_all [Valid,enabled] <;> omega
  | node j h =>
    have no : Code.node j h ∉ buses f := by unfold buses; split <;> split <;> simp
    simp only [allCodes,List.mem_append,no,false_or,collect_mem,localCodes,nodes,middles,
      islands,List.mem_map,List.mem_range,Code.node.injEq,reduceCtorEq,Valid]
    simp only [and_false,exists_false,or_false]
    constructor
    · rintro ⟨j',a,n,d,rfl,e⟩; unfold remaining at d
      split at e <;> split at d <;> try split at d
      all_goals omega
    rintro ⟨a,b,l,r⟩
    refine ⟨_,a,h-(if 1 ≤ f.b then 1 else 0),?_,rfl,?_⟩
    · unfold remaining; split <;> split <;> omega
    split <;> omega
  | island j c i h =>
    have no : Code.island j c i h ∉ buses f := by unfold buses; split <;> split <;> simp
    simp only [allCodes,List.mem_append,no,false_or,collect_mem,localCodes,nodes,middles,
      islands,List.mem_map,List.mem_range,Code.island.injEq,reduceCtorEq,Valid,
      and_false,exists_false]
    constructor
    · rintro ⟨j',a,c',b,i',d,n,t,rfl,rfl,rfl,e⟩; exact ⟨a,b,d,by omega,by omega⟩
    rintro ⟨a,b,d,l,r⟩
    exact ⟨_,a,_,b,_,d,h-1,by omega,rfl,rfl,rfl,by omega⟩

def trapped (f : Spec) (j : Nat) := total f.m (fun c =>
  total f.d (fun i => (holes f j c i).length - 1))
def formulaCount (f : Spec) := (buses f).length +
  total (N f) (fun j => remaining f.b (failures f j) + trapped f j)

theorem rank_count (f : Spec) : Count (On f) (Path f) (formulaCount f) := by
  have h := transport f _ (all_nd f) (all_mem f)
  simpa only [allCodes,List.length_append,collect_size,localCodes,nodes,List.length_map,
    List.length_range,middles,islands,formulaCount,trapped] using h

end Wiring.Rows
