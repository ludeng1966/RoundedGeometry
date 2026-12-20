import CriticalLayers.CommonField

/-! All equivalence relations on the fixed labels. Selection is
noncomputable for a propositional relation. The finite generator
itself takes just a table of right-vertex indices. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring Margin
namespace Station
variable {P Q J : Type} [DecidableEq P] [DecidableEq Q] [DecidableEq J]
variable {n m d : Nat} {f : P → Q} {G : Net (P ⊕ Q) J} {r : K}

structure Partition (n : Nat) where
  rel : Fin n → Fin n → Prop
  laws : Equivalence rel

namespace Partition
variable {A B : Partition n}

theorem ext (h : ∀ i j, A.rel i j ↔ B.rel i j) : A = B := by
  have eq : A.rel = B.rel := funext fun i => funext fun j => propext (h i j)
  cases A; cases B; congr

def ofMap {X : Type} (g : Fin n → X) : Partition n :=
  ⟨fun i j => g i = g j,⟨fun _ => rfl,Eq.symm,Eq.trans⟩⟩

def diagonal (n : Nat) := ofMap (id : Fin n → Fin n)

noncomputable def label (A : Partition n) (i : Fin n) :=
  Classical.choose (show ∃ j, A.rel i j from ⟨i,A.laws.refl i⟩)

theorem label_mem (A : Partition n) (i : Fin n) : A.rel i (A.label i) :=
  Classical.choose_spec (show ∃ j, A.rel i j from ⟨i,A.laws.refl i⟩)

theorem label_iff (A : Partition n) (i j : Fin n) : A.label i = A.label j ↔ A.rel i j := by
  constructor
  · intro eq
    have v := A.label_mem i
    rw [eq] at v
    exact A.laws.trans v (A.laws.symm (A.label_mem j))
  intro e
  have eq : A.rel i = A.rel j := funext fun k => propext
    ⟨A.laws.trans (A.laws.symm e),A.laws.trans e⟩
  unfold label
  congr

theorem recover (A : Partition n) : ofMap A.label = A := ext A.label_iff

end Partition

def unmark {s : Nat} (port : Fin s) (g : Gate s) :=
  if g.b = port ∧ g.lo = plusY.lo ∧ g.hi = plusY.hi then {g with lo := minusY.lo} else g

def template {s : Nat} (port : Fin s) (p : Program s) :=
  p.words.map (List.map (unmark port))

def floorProgram (A : Deck P n) (B : Deck Q m) (f : P → Q) :=
  makeProgram (floorLayout A B) (floorNet A B f)



omit [DecidableEq P] in
theorem floor_shared (A : Deck P n) (B : Deck Q m) (f g : P → Q) :
    Shared (floorNet A B f) (floorNet A B g) := ⟨rfl,rfl,fun _ _ _ => rfl⟩

theorem fixed_template (A : Deck P n) (B : Deck Q m) (f g : P → Q) :
    let L := floorLayout A B
    template (L.Y 0) (floorProgram A B f) = template (L.Y 0) (floorProgram A B g) := by
  let L := floorLayout A B
  let U := floorNet A B f
  let V := floorNet A B g
  have one (c : Code (P ⊕ Q)) (k : Fin (n+m+1+1)) :
      unmark (L.Y 0) (mkGate k (bands L U c k)) = unmark (L.Y 0) (mkGate k (bands L V c k)) := by
    rcases L.split k with rfl|⟨i,rfl⟩|⟨j,rfl⟩
    · rfl
    · simp only [bands,Layout.at_x]
    have z : j = 0 := Fin.ext (by omega)
    subst j
    simp only [bands,Layout.at_y,yBand,U,V,floorNet]
    split
    · rfl
    have normalize (bit : Bool) :
        unmark (L.Y 0) (mkGate (L.Y 0) (testPort false bit)) = mkGate (L.Y 0) minusY := by
      cases bit <;> simp [unmark,mkGate,testPort,plusY,minusY]
    rw [normalize,normalize]
  change ((codes L U).map (word L U)).map (List.map (unmark (L.Y 0))) =
    ((codes L U).map (word L V)).map (List.map (unmark (L.Y 0)))
  simp only [List.map_map,Function.comp_def,word]
  exact List.map_congr_left (fun c _ => List.map_congr_left (fun k _ => one c k.succ))

theorem floor_size (A : Deck P n) (B : Deck Q m) (f : P → Q) :
    (floorProgram A B f).words.length = n+m+2*(n*m) := by
  rw [floorProgram,word_count]
  simp [floorNet,directed_size]

theorem floor_fields (complete : CompleteD K) (A : Deck P n) (B : Deck Q m) (g : P → Q) :
    ∃ c : VecD K (n+m+1+1) → K, ∀ f : P → Q, FieldOf (floorProgram A B f).Region c := by
  obtain ⟨c,h⟩ := field_exists complete (by omega) (program_bound (floorProgram A B g))
  exact ⟨c,fun f => transfer_field h ((floor_shared A B g f).floor_interior rfl (floorLayout A B))⟩

theorem floor_pins (A : Deck P n) (B : Deck Q m) (f g : P → Q) (i : P ⊕ Q) :
    probe (floorLayout A B) (floorNet A B f) i = probe (floorLayout A B) (floorNet A B g) i :=
  rfl

end Station
end CriticalLayers
