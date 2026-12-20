import CriticalLayers.Symmetry

/-! Exact information cost of recovering the labeled relation from a
fixed observation. Messages may depend on the whole input program. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring Margin Quotients
namespace Station
variable {n s w : Nat}
variable {lo hi : VecD Rat (s+1+1)} {pins : Fin n → VecD Rat (s+1+1)}
variable {port : Fin (s+1+1)} {make : Partition n → Program (s+1+1)}
variable {c : VecD K (s+1+1) → K}

theorem partitions_finite (n : Nat) :
    ∃ xs : List (Partition n), xs.Nodup ∧ ∀ a, a ∈ xs := by
  let maps := tuplesD (n:=n) (fun _ => List.finRange n)
  have cover : FiniteOn (fun _ : Partition n => True) := by
    refine ⟨maps.map Partition.ofMap,fun a _ => List.mem_map.mpr ⟨a.label,?_,a.recover⟩⟩
    exact (tuples_memD _ _).mpr (fun _ => List.mem_finRange _)
  obtain ⟨xs,h⟩ := cover.enumerate (R:=Eq)
    ⟨fun _ _ => rfl,Eq.symm,Eq.trans⟩
  refine ⟨xs,h.distinct,?_⟩
  intro a
  obtain ⟨b,m,e⟩ := h.covers a trivial
  rwa [e]

noncomputable def bell (n : Nat) := (Classical.choose (partitions_finite n)).length
noncomputable def catalog (n : Nat) : Deck (Partition n) (bell n) :=
  ⟨_,(Classical.choose_spec (partitions_finite n)).2,
    (Classical.choose_spec (partitions_finite n)).1,rfl⟩

theorem bell_unique (xs : List (Partition n)) (once : xs.Nodup) (full : ∀ a, a ∈ xs) :
    xs.length = bell n := by
  have lo := once.length_le_of_subset (l₂:=(catalog n).all) (fun {_} _ => (catalog n).full _)
  have hi := (catalog n).once.length_le_of_subset (l₂:=xs) (fun {_} _ => full _)
  rw [(catalog n).size] at lo hi
  omega

/-- Exactly the stipulated data remain indistinguishable. -/
def SameSummary (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K]
    [OrderedRing K] {d : Nat} (pins : Fin n → VecD Rat d) (U V : Program d) :=
  U.input = V.input ∧ U.lo = V.lo ∧ U.hi = V.hi ∧
  (∀ x : VecD K d, ∀ z, ClearanceD U.Region x z ↔ ClearanceD V.Region x z) ∧
  (∀ (mode : Mode) (t : K), 0 ≤ t → ∀ k,
    Components (mode.track U.Region t) k ↔ Components (mode.track V.Region t) k) ∧
  (∀ i j, ∀ t : K, 0 ≤ t → t ≠ 5/2 →
    (ArcD (SafeMargin U.Region t) (embedPointD (pins i)) (embedPointD (pins j)) ↔
     ArcD (SafeMargin V.Region t) (embedPointD (pins i)) (embedPointD (pins j)))) ∧
  (∀ t : K, 0 ≤ t → SafeMargin (InteriorD U.Region) t = SafeMargin (InteriorD V.Region) t) ∧
  (∀ t : K, 0 < t → SafeOpenD U.Region t = SafeOpenD V.Region t)

namespace Realization
variable (h : Realization n s w lo hi pins port make c)
include h

theorem summary (complete : CompleteD K) (a b : Partition n) :
    SameSummary K pins (make a) (make b) := by
  obtain ⟨sa,_,al,ah⟩ := h.shape a
  obtain ⟨sb,_,bl,bh⟩ := h.shape b
  obtain ⟨e,l,nc,p⟩ := h.fixed_summary complete a b
  refine ⟨funext fun i => (sa.1 i).trans (sb.1 i).symm,al.trans bl.symm,ah.trans bh.symm,
    ?_,nc,p,fun t _ => e t,l⟩
  intro x z
  constructor
  · intro k
    rw [k.unique (h.common a x)]
    exact h.common b x
  intro k
  rw [k.unique (h.common b x)]
  exact h.common a x

theorem program_injective {a b : Partition n} (eq : make a = make b) : a=b := by
  apply Partition.ext
  intro i j
  rw [← h.critical_labels,← h.critical_labels,eq]

variable {Ω M : Type} {obs : Program (s+1+1) → Ω} {msg : Program (s+1+1) → M}
variable {read : Ω → M → Fin n → Fin n → Prop}

theorem message_injective (blind : ∀ a b, obs (make a) = obs (make b))
    (correct : ∀ a i j, read (obs (make a)) (msg (make a)) i j ↔
      ArcD (SafeMargin (make a).Region (5/2:K)) (embedPointD (pins i)) (embedPointD (pins j)))
    {a b} (eq : msg (make a) = msg (make b)) : a = b := by
  apply Partition.ext
  intro i j
  rw [← h.critical_labels,← h.critical_labels,← correct,← correct,blind a b,eq]

theorem message_bound {k : Nat} {m : Program (s+1+1) → Fin k}
    {dec : Ω → Fin k → Fin n → Fin n → Prop}
    (blind : ∀ a b, obs (make a) = obs (make b))
    (correct : ∀ a i j, dec (obs (make a)) (m (make a)) i j ↔
      ArcD (SafeMargin (make a).Region (5/2:K)) (embedPointD (pins i)) (embedPointD (pins j))) :
    bell n ≤ k := by
  have inj (a b) : (m ∘ make) a = (m ∘ make) b → a = b :=
    h.message_injective blind correct
  have once := nodup_image (catalog n).once inj
  have v := once.length_le_of_subset (l₂:=List.finRange k) (fun {_} _ => List.mem_finRange _)
  simpa only [List.length_map,(catalog n).size,List.length_finRange] using v

theorem cost_iff (obs : Program (s+1+1) → Ω)
    (blind : ∀ a b, obs (make a) = obs (make b)) (k : Nat) :
    (∃ m : Program (s+1+1) → Fin k, ∃ dec : Ω → Fin k → Fin n → Fin n → Prop,
      ∀ a i j, dec (obs (make a)) (m (make a)) i j ↔
        ArcD (SafeMargin (make a).Region (5/2:K)) (embedPointD (pins i)) (embedPointD (pins j))) ↔
      bell n ≤ k := by
  classical
  constructor
  · rintro ⟨m,dec,ok⟩
    exact h.message_bound blind ok
  intro size
  let D := catalog n
  have get (P : Program (s+1+1)) : ∃ a : Partition n, ∀ b, make b = P → a=b := by
    by_cases e : ∃ a, make a = P
    · obtain ⟨a,v⟩ := e
      exact ⟨a,fun _ u => h.program_injective (v.trans u.symm)⟩
    exact ⟨Partition.diagonal n,fun b u => False.elim (e ⟨b,u⟩)⟩
  let encode := fun P => (D.encode (Classical.choose (get P))).castLE size
  let decode := fun q : Fin k => if p : q.val < bell n then D.decode ⟨q.val,p⟩
                                 else Partition.diagonal n
  have inv (a : Partition n) : decode (encode (make a)) = a := by
    unfold decode encode
    rw [Classical.choose_spec (get (make a)) a rfl]
    split
    · exact D.decode_encode a
    next bad => exact False.elim (bad (D.encode a).isLt)
  refine ⟨encode,fun _ q => (decode q).rel,?_⟩
  intro a i j
  change (decode (encode (make a))).rel i j ↔ _
  rw [inv,h.critical_labels]

theorem exact_bits (obs : Program (s+1+1) → Ω)
    (blind : ∀ a b, obs (make a) = obs (make b)) (bits : Nat) :
    (∃ m : Program (s+1+1) → Fin (2^bits), ∃ dec : Ω → Fin (2^bits) → Fin n → Fin n → Prop,
      ∀ a i j, dec (obs (make a)) (m (make a)) i j ↔
        ArcD (SafeMargin (make a).Region (5/2:K)) (embedPointD (pins i)) (embedPointD (pins j))) ↔
      bell n ≤ 2^bits := h.cost_iff obs blind _

end Realization
end Station
end CriticalLayers
