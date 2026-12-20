import CriticalLayers.HeightAlgorithm

/-! Fixed-order coding of a single partial equivalence. The active
representatives use ordinary Bell numbering in their original order. -/
open Lean.Grind Std RN
namespace CriticalLayers.Profile
open Station FiltrationCode
variable {X : Type} [DecidableEq X] {L O : List X}
variable {M : X → X → Bool} {k d : Nat}
open Numbering


def Matches (M : X → X → Bool) (P : Selection L O) :=
  ∀ i j, M i j = true ↔ P.rel i j

def activeNames (L : List X) (M : X → X → Bool) :=
  fun i : Fin L.length => Solver.least i (fun j => M L[i.val] L[j.val])

def fixedRead (L : List X) (v : Vector (Fin L.length) L.length) (i j : X) :=
  if a : i ∈ L then
    if b : j ∈ L then
      decide (v[(Selection.whereIn L i a).val] = v[(Selection.whereIn L j b).val])
    else false
  else false

omit [DecidableEq X] in
theorem active_eq (P : Selection L []) (h : Matches M P) :
    activeNames L M = first P.extract := by
  funext i
  exact Solver.least_eq _ _ _ (fun j => h _ _)

theorem fixed_iff (P : Selection L []) (v : Vector (Fin L.length) L.length)
    (e : lookupNames v = first P.extract) (i j : X) :
    fixedRead L v i j = true ↔ P.rel i j := by
  unfold fixedRead
  split
  next a =>
    split
    next b =>
      rw [decide_eq_true_iff]
      change lookupNames v (Selection.whereIn L i a) = lookupNames v (Selection.whereIn L j b) ↔ _
      rw [e,Solver.first_iff]
      simp only [Selection.extract,Selection.whereIn,List.getElem_idxOf]
    next b =>
      exact iff_of_false (by decide) (fun r => b (P.inside (P.rev r)))
  next a =>
    exact iff_of_false (by decide) (fun r => a (P.inside r))

def localRank (M : X → X → Bool) : List X → List X → Nat
  | L, [] => index (activeNames L M)
  | L, x::xs =>
    if M x x then localRank M L xs
    else factorDP L.length xs.length + localRank M (L.erase x) xs

structure Word (X : Type) where
  active : List X
  names : Vector (Fin active.length) active.length

def localRead : List X → List X → Nat → Word X
  | L, [], t => ⟨L,labelData L.length t⟩
  | L, x::xs, t =>
    let w := factorDP L.length xs.length
    if t < w then localRead L xs t
    else localRead (L.erase x) xs (t-w)

def Word.related (v : Word X) := fixedRead v.active v.names

theorem local_correct (u : L.Nodup) (v : O.Nodup) (sub : O ⊆ L)
    (P : Selection L O) (h : Matches M P) :
    localRank M L O < factor L.length O.length ∧
      (localRead L O (localRank M L O)).related = M := by
  induction O generalizing L with
  | nil =>
    simp only [localRank,active_eq P h,List.length_nil,factor,localRead]
    refine ⟨index_lt_bell _,?_⟩
    funext i j
    apply Bool.eq_iff_iff.mpr
    exact (fixed_iff P _ ((lookup_correct ..).trans (labels_index P.extract)) _ _).trans
      (h i j).symm
  | cons x O ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp v
    have mem : x ∈ L := sub (by simp)
    have s : O ⊆ L := fun {_} h => sub (List.mem_cons_of_mem _ h)
    rw [List.length_cons,factor,localRank]
    by_cases active : M x x = true
    · have present := (h x x).mp active
      obtain ⟨l,k⟩ := ih u tail s (P.takeHead present) h
      rw [ite_eq_left active,localRead]
      dsimp only
      rw [factorDP_eq,ite_eq_left l]
      exact ⟨by omega,k⟩
    have rest : O ⊆ L.erase x := by
      intro y m
      have ne : y ≠ x := by rintro rfl; contradiction
      exact (List.mem_erase_of_ne ne).mpr (s m)
    have absent : ¬P.rel x x := fun w => active ((h x x).mpr w)
    obtain ⟨l,k⟩ := ih (u.erase x) tail rest (Selection.dropHead u P absent) h
    rw [List.length_erase_of_mem mem] at l
    rw [ite_eq_right active,localRead]
    dsimp only
    rw [factorDP_eq,ite_eq_right (by omega),Nat.add_sub_cancel_left]
    exact ⟨by omega,k⟩

end CriticalLayers.Profile
