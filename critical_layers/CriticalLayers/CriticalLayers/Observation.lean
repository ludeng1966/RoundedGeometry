import CriticalLayers.Information
import CriticalLayers.CompactFamilies

/-! An explicit data type for the allowed observation. Its enhanced
version includes the orbit under all fixed coordinate permutations.
The final theorems take no observational blindness hypothesis. -/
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


structure View (K : Type) (d n : Nat) where
  input : Fin d → Rank.Format
  lo : VecD Rat d
  hi : VecD Rat d
  pins : Fin n → VecD Rat d
  distances : VecD K d → K → Prop
  numbers : Mode → K → Nat → Prop
  elsewhere : Fin n → Fin n → K → Prop
  strict : K → VecD K d → Prop
  limit : K → VecD K d → Prop

def view (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K]
    [OrderedRing K] (p : Fin n → VecD Rat d) (U : Program d) : View K d n :=
  ⟨U.input,U.lo,U.hi,p,ClearanceD U.Region,
   fun m t k => 0 ≤ t ∧ Components (m.track U.Region t) k,
   fun i j t => 0 ≤ t ∧ t ≠ 5/2 ∧
     ArcD (SafeMargin U.Region t) (embedPointD (p i)) (embedPointD (p j)),
   fun t x => 0 ≤ t ∧ SafeMargin (InteriorD U.Region) t x,
   fun t x => 0 < t ∧ SafeOpenD U.Region t x⟩

def enhanced (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K]
    [OrderedRing K] (p : Fin n → VecD Rat d) (U : Program d) :=
  (view K p U,SameTower K U)

theorem SameSummary.view_eq {p : Fin n → VecD Rat d} {U V : Program d}
    (h : SameSummary K p U V) : view K p U = view K p V := by
  obtain ⟨input,lo,hi,dist,count,path,inside,lim⟩ := h
  have a : ClearanceD (U.Region (K:=K)) = ClearanceD V.Region :=
    funext fun x => funext fun z => propext (dist x z)
  unfold view
  rw [input,lo,hi,a]
  congr 1
  · exact funext fun m => funext fun t => funext fun k =>
      propext (and_congr_right fun nt => count m t nt k)
  · exact funext fun i => funext fun j => funext fun t =>
      propext (and_congr_right fun nt => and_congr_right fun ne => path i j t nt ne)
  · exact funext fun t => funext fun x =>
      propext (and_congr_right fun nt => by rw [inside t nt])
  exact funext fun t => funext fun x =>
    propext (and_congr_right fun nt => by rw [lim t nt])

theorem SameTower.symm {U V : Program d} (h : SameTower K U V) : SameTower K V U := by
  obtain ⟨σ,m⟩ := h
  exact ⟨σ.symm,fun i t => (m i t).symm⟩

theorem SameTower.trans {U V W : Program d} (h : SameTower K U V) (g : SameTower K V W) :
    SameTower K U W := by
  obtain ⟨σ,m⟩ := h
  obtain ⟨τ,l⟩ := g
  exact ⟨τ.comp σ,fun i t => (m i t).comp (l i t)⟩

theorem orbit_eq {U V : Program d} (h : SameTower K U V) :
    SameTower K U = SameTower K V :=
  funext fun _ => propext ⟨h.symm.trans,h.trans⟩

def CanRead (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K]
    [OrderedRing K] {Ω : Type} (p : Fin n → VecD Rat d) (build : Partition n → Program d)
    (observe : Program d → Ω) (bits : Nat) :=
  ∃ m : Program d → Fin (2^bits), ∃ dec : Ω → Fin (2^bits) → Fin n → Fin n → Prop,
    ∀ a i j, dec (observe (build a)) (m (build a)) i j ↔
      ArcD (SafeMargin (build a).Region (5/2:K)) (embedPointD (p i)) (embedPointD (p j))

theorem Realization.view_cost (h : Realization n s w lo hi pins port make c)
    (complete : CompleteD K) (bits : Nat) :
    CanRead K pins make (view K pins) bits ↔ bell n ≤ 2^bits :=
  h.exact_bits _ (fun a b => (h.summary complete a b).view_eq) _

theorem Realization.enhanced_cost (h : Realization n s w lo hi pins port make c)
    (complete : CompleteD K) (sym : ∀ a b, SameTower K (make a) (make b)) (bits : Nat) :
    CanRead K pins make (enhanced K pins) bits ↔ bell n ≤ 2^bits := by
  apply h.exact_bits
  intro a b
  exact Prod.ext (h.summary complete a b).view_eq (orbit_eq (sym a b))

theorem enhanced_universality (complete : CompleteD K) (n : Nat) (hn : 2 ≤ n) :
    let D := Capacity.size n
    ∃ lo hi pins port construct, ∃ c : VecD K (D+1+1) → K,
      Realization n D (D*D) lo hi pins port construct c ∧
      (∀ a b, SameTower K (construct a) (construct b)) ∧
      (∀ a b, enhanced K pins (construct a) = enhanced K pins (construct b)) ∧
      ∀ bits, CanRead K pins construct (enhanced K pins) bits ↔ bell n ≤ 2^bits := by
  obtain ⟨l,u,p,j,g,c,h,w⟩ := Capacity.harmonic complete n hn
  exact ⟨l,u,p,j,g,c,h,w,
    fun a b => Prod.ext (h.summary complete a b).view_eq (orbit_eq (w a b)),
    h.enhanced_cost complete w⟩

end Station
end CriticalLayers
