import CriticalLayers.ProfileCheck

/-! Finite reindexing and exact cardinalities of dependent products.
The carrier types can vary with the event as well as the table. -/
open Lean.Grind Std RN
namespace CriticalLayers.Profile
open Station FiltrationCode


variable {X Y : Type} {m : Nat}

def via (D : Deck X m) (f : X → Y) (g : Y → X)
    (gf : ∀ x, g (f x) = x) (fg : ∀ y, f (g y) = y) : Deck Y m :=
  ⟨D.all.map f,fun y => List.mem_map.mpr ⟨g y,D.full _,fg _⟩,
    nodup_image D.once (fun x y e => by rw [← gf x,← gf y,e]),
    by rw [List.length_map,D.size]⟩

def single (x : X) (h : ∀ y, x=y) : Deck X 1 :=
  ⟨[x],fun y => by simp [h y],by simp,rfl⟩

abbrev Sections (P : X → Type) (xs : List X) := ∀ i, i ∈ xs → P i

variable {P : X → Type} {x : X} {xs : List X}

def attach [DecidableEq X] (u : P x) (f : Sections P xs) : Sections P (x::xs) := by
  intro i hi
  exact if e : i=x then e.symm ▸ u else f i ((List.mem_cons.mp hi).resolve_left e)

def splitSection (f : Sections P (x::xs)) : P x × Sections P xs :=
  (f x (List.mem_cons_self ..),fun i h => f i (List.mem_cons_of_mem _ h))

theorem split_attach [DecidableEq X] (fresh : x ∉ xs) (z : P x × Sections P xs) :
    splitSection (attach z.1 z.2) = z := by
  refine Prod.ext ?_ ?_
  · simp [splitSection,attach]
  funext i h
  have ne : i ≠ x := by rintro rfl; contradiction
  simp [splitSection,attach,ne]

theorem attach_split [DecidableEq X] (f : Sections P (x::xs)) :
    attach (splitSection f).1 (splitSection f).2 = f := by
  funext i e
  by_cases same : i=x
  · subst i; simp [attach,splitSection]
  simp [attach,splitSection,same]

theorem bundle (m : X → Nat) (D : ∀ i, Nonempty (Deck (P i) (m i))) (u : xs.Nodup) :
    Nonempty (Deck (Sections P xs) ((xs.map m).prod)) := by
  classical
  induction xs with
  | nil =>
    let e : Sections P [] := fun i h => False.elim (List.not_mem_nil h)
    exact ⟨single e (by intro f; funext i h; contradiction)⟩
  | cons x xs ih =>
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp u
    obtain ⟨A⟩ := D x
    obtain ⟨B⟩ := ih nodup
    rw [List.map_cons,List.prod_cons]
    exact ⟨via (A.prod B) (fun z => attach z.1 z.2) splitSection
      (split_attach fresh) attach_split⟩

/-- A deterministic deduplication, retaining the last occurrence. -/
def uniqueList [DecidableEq X] : List X → List X
  | [] => []
  | x::xs => let rest := uniqueList xs
             if x ∈ rest then rest else x::rest

theorem unique_mem [DecidableEq X] : x ∈ uniqueList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [uniqueList]
  | cons y xs ih =>
    rw [uniqueList,List.mem_cons]
    dsimp only
    split <;> grind

theorem unique_nodup [DecidableEq X] (xs : List X) : (uniqueList xs).Nodup := by
  induction xs with
  | nil => simp [uniqueList]
  | cons x xs ih =>
    rw [uniqueList]
    dsimp only
    split
    · exact ih
    next h => exact List.nodup_cons.mpr ⟨h,ih⟩

end CriticalLayers.Profile
