import CriticalLayers.PhaseSymmetry

/-! Recovery from local metric and path data. The shared *absolute*
word list and unlabeled orbit are also visible. Absolute box origins
are deliberately absent, since they encode the phase. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring Margin
namespace Station
variable {P Q J : Type} [DecidableEq P] [DecidableEq Q] [DecidableEq J]
variable {n m d : Nat} {f : P → Q} {G : Net (P ⊕ Q) J} {r : K}

open Quotients
namespace Phase

open Capacity

theorem local_counts (complete : CompleteD K) (z : Fin n) (a : Partition n)
    (mode : Mode) (n0 : 0 ≤ r) :
    Components (mode.track (Region (layout n) (net z a)) r)
      (counts (size n+n) n true mode r) := by
  have h := phase_fans (seats n) (Deck.fin n) (designated z) z (assign a.label)
  exact ((physical _ _).track mode r).counts.mpr
    (h.all_radii_counts complete (designated z) (Deck.fin n) (layout n) mode n0)

theorem local_fields (complete : CompleteD K) (z : Fin n) :
    ∃ c : VecD K (size n+n+size n*n+1) → K, ∀ a, FieldOf (Region (layout n) (net z a)) c := by
  obtain ⟨c,h⟩ := phase_fields complete (seats n) (Deck.fin n) (designated z) z
  exact ⟨c,fun a => h (assign a.label)⟩

abbrev dim (n : Nat) := size n+n+size n*n+1
abbrev Report (K : Type) (n : Nat) :=
  View K (dim n) n × List (List (Unified.Gate (dim n))) × (Program (dim n) → Prop)

def pulled (pp : Fin n → VecD K d) (qq : Fin n → VecD Rat d)
    (lo hi : VecD Rat d) (S : VecD K d → Prop) : View K d n :=
  ⟨fun _ => binary32,lo,hi,qq,ClearanceD S,fun m t k => 0 ≤ t ∧ Components (m.track S t) k,
    fun i j t => 0 ≤ t ∧ t ≠ 2 ∧ ArcD (SafeMargin S t) (pp i) (pp j),
    fun t x => 0 ≤ t ∧ SafeMargin (InteriorD S) t x,fun t x => 0 < t ∧ SafeOpenD S t x⟩

noncomputable def observe (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [Field K] [OrderedRing K] (z : Fin n) (a : Partition n) : Report K n :=
  (pulled (pins K) (pins Rat) (lowerBox (layout n) true) (upperBox (layout n) true)
    (Region (layout n) (net z a)), (build z a).words,SameTower K (build z a))

theorem reported_words (z : Fin n) (a b : Partition n) :
    (observe K z a).2.1 = (build z b).words :=
  (phase_words (seats n) (Deck.fin n) (designated z) z (assign a.label) (assign b.label)).1

theorem pulled_equal {S T : VecD K d → Prop} {c : VecD K d → K}
    {N : Mode → K → Nat} {pp : Fin n → VecD K d} (qq : Fin n → VecD Rat d)
    (lo hi : VecD Rat d) (complete : CompleteD K) (a b : Partition n)
    (f : FieldOf S c) (g : FieldOf T c)
    (s : ∀ m t, 0 ≤ t → Components (m.track S t) (N m t))
    (v : ∀ m t, 0 ≤ t → Components (m.track T t) (N m t))
    (p : ∀ i j r, 0 ≤ r → (ArcD (SafeMargin S r) (pp i) (pp j) ↔
      r ≤ 3 ∧ (i=j ∨ r < 2 ∨ r = 2 ∧ a.rel i j)))
    (q : ∀ i j r, 0 ≤ r → (ArcD (SafeMargin T r) (pp i) (pp j) ↔
      r ≤ 3 ∧ (i=j ∨ r < 2 ∨ r = 2 ∧ b.rel i j))) :
    pulled pp qq lo hi S = pulled pp qq lo hi T := by
  have e := (distance_iff_interior complete f g).mp rfl
  unfold pulled
  congr 1
  · funext x t
    apply propext
    constructor
    · intro m; rw [m.unique (f x)]; exact g x
    intro m; rw [m.unique (g x)]; exact f x
  · funext m t k
    apply propext
    refine and_congr_right fun nt => ?_
    have u := s m t nt
    have w := v m t nt
    exact ⟨fun r => (components_unique u r) ▸ w,fun r => (components_unique w r) ▸ u⟩
  · funext i j t
    apply propext
    refine and_congr_right fun nt => and_congr_right fun ne => ?_
    rw [p i j t nt,q i j t nt]
    grind
  · rw [e]
  exact funext fun t => funext fun x =>
    propext (and_congr_right fun _ => by rw [limit_of_interior e t])

theorem common_data (complete : CompleteD K) (z : Fin n) (a b : Partition n) :
    observe K z a = observe K z b := by
  obtain ⟨c,h⟩ := local_fields complete z
  have l := pulled_equal (N:=counts (size n+n) n true) (pins Rat) (lowerBox (layout n) true)
    (upperBox (layout n) true) complete a b (h a) (h b)
    (fun m _ => local_counts complete z a m) (fun m _ => local_counts complete z b m)
    (fun i j _ => local_matrix complete z a i j) (fun i j _ => local_matrix complete z b i j)
  exact Prod.ext l (Prod.ext (reported_words (K:=K) z a b) (orbit_eq (symmetry K z a b)))

def Recover (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K]
    [Field K] [OrderedRing K] (z : Fin n) (bits : Nat) :=
  ∃ send : Partition n → Fin (2^bits), ∃ read : Report K n → Fin (2^bits) → Fin n → Fin n → Prop,
    ∀ a i j, read (observe K z a) (send a) i j ↔
      ArcD (SafeMargin (build z a).Region (2:K))
        (embedPointD (points z a i)) (embedPointD (points z a j))

theorem exact_bits (complete : CompleteD K) (z : Fin n) (bits : Nat) :
    Recover K z bits ↔ bell n ≤ 2^bits := by
  have critical (a i j) : ArcD (SafeMargin (build z a).Region (2:K))
      (embedPointD (points z a i)) (embedPointD (points z a j)) ↔ a.rel i j := by
    rw [matrix complete _ _ _ _ (by grind)]
    have := a.laws.refl i
    grind
  constructor
  · rintro ⟨send,read,h⟩
    have inj (a b) (e : send a = send b) : a=b := by
      apply Partition.ext
      intro i j
      rw [← critical,← critical,← h,← h,common_data complete z a b,e]
    have s := (nodup_image (catalog n).once inj).length_le_of_subset
      (l₂:=List.finRange (2^bits)) (fun {_} _ => List.mem_finRange _)
    simpa only [List.length_map,(catalog n).size,List.length_finRange] using s
  classical
  intro bound
  let D := catalog n
  let encode := fun a => (D.encode a).castLE bound
  let decode := fun k : Fin (2^bits) => if h : k.val < bell n then D.decode ⟨k.val,h⟩
    else Partition.diagonal n
  have inv (a) : decode (encode a) = a := by
    unfold decode encode
    split
    · exact D.decode_encode _
    next bad => exact False.elim (bad (D.encode a).isLt)
  refine ⟨encode,fun _ k => (decode k).rel,?_⟩
  intro a i j
  change (decode (encode a)).rel i j ↔ _
  rw [inv,critical]

end Phase
end Station
end CriticalLayers
