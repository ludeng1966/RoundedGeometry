import CriticalLayers.LocalDeck

/-! A partial equivalence on the child representatives. O lists the
children allowed to be absent. Everyone outside L must be absent. -/
open Lean.Grind Std RN
namespace CriticalLayers.Profile
open Station FiltrationCode
variable {X : Type} {L O : List X} {x y z : X}


structure Selection (L O : List X) where
  rel : X → X → Prop
  rev : ∀ ⦃i j⦄, rel i j → rel j i
  join : ∀ ⦃i j k⦄, rel i j → rel j k → rel i k
  inside : ∀ ⦃i j⦄, rel i j → i ∈ L
  required : ∀ ⦃i⦄, i ∈ L → i ∉ O → rel i i

namespace Selection

theorem ext {P Q : Selection L O} (h : ∀ i j, P.rel i j ↔ Q.rel i j) : P=Q := by
  have r : P.rel = Q.rel := funext fun i => funext fun j => propext (h i j)
  cases P; cases Q; congr

theorem loop (P : Selection L O) (e : P.rel x y) : P.rel x x := P.join e (P.rev e)

variable [DecidableEq X]

def whereIn (L : List X) (i : X) (h : i ∈ L) : Fin L.length :=
  ⟨L.idxOf i,List.idxOf_lt_length_iff.mpr h⟩

theorem where_get (d : L.Nodup) (i : Fin L.length) :
    whereIn L L[i.val] (List.getElem_mem _) = i := Fin.ext (d.idxOf_getElem _ _)

def fromPartition (L : List X) (P : Partition L.length) : Selection L [] where
  rel i j := ∃ a : i ∈ L, ∃ b : j ∈ L, P.rel (whereIn L i a) (whereIn L j b)
  rev := by rintro i j ⟨a,b,g⟩; exact ⟨b,a,P.laws.symm g⟩
  join := by rintro i j k ⟨a,b,g⟩ ⟨_,c,h⟩; exact ⟨a,c,P.laws.trans g h⟩
  inside := fun _ _ h => h.choose
  required := fun _ h _ => ⟨h,h,P.laws.refl _⟩

def extract (P : Selection L []) : Partition L.length where
  rel i j := P.rel L[i.val] L[j.val]
  laws := ⟨fun i => P.required (List.getElem_mem _) (by simp),fun e => P.rev e,fun e f => P.join e f⟩

theorem to_from (d : L.Nodup) (P : Partition L.length) :
    extract (fromPartition L P) = P := by
  apply Partition.ext
  intro i j
  change (∃ a, ∃ b, P.rel (whereIn L L[i.val] a) (whereIn L L[j.val] b)) ↔ P.rel i j
  constructor
  · rintro ⟨a,b,h⟩
    rw [where_get d,where_get d] at h
    exact h
  intro h
  refine ⟨List.getElem_mem _,List.getElem_mem _,?_⟩
  rwa [where_get d,where_get d]

theorem from_to (P : Selection L []) : fromPartition L (extract P) = P := by
  apply ext
  intro i j
  have q (a : i ∈ L) (b : j ∈ L) :
      (extract P).rel (whereIn L i a) (whereIn L j b) ↔ P.rel i j := by
    simp only [extract,whereIn,List.getElem_idxOf]
  constructor
  · rintro ⟨a,b,e⟩
    exact (q a b).mp e
  intro e
  exact ⟨P.inside e,P.inside (P.rev e),(q _ _).mpr e⟩

theorem mandatory (d : L.Nodup) : Nonempty (Deck (Selection L []) (bell L.length)) := by
  classical
  exact ⟨via (catalog L.length) (fromPartition L) extract (to_from d) from_to⟩

end Selection

end CriticalLayers.Profile
