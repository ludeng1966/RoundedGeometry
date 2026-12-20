import Unified.PromiseSpectrum
import Unified.Overflow

/-! The program is a legal instance of the single-format star problem.
The box lies strictly inside the outer walls, and both fixed probes have
a full unit cube inside the box, irrespective of the quantified truth. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}

open Pillar
namespace Endpoint
attribute [local instance] Semiring.natCast Ring.intCast
variable {p q : Site} {k l x z : Int} {j : Nat} {v : Port} {b c : Bool}


def Fmt (f : Formula) := shifted f (shiftBy f)

def GuardAt (F : Rank.Format) (i : Fin 3) (g : Unified.Gate 3) :=
  g.a=0 ∧ g.b=i ∧ g.output=F ∧ FiniteRank F g.lo ∧ g.lo ≤ g.hi ∧ FiniteRank F g.hi

def StarBox (g : Program 3) (a d : VecD Rat 3) :=
  ∃ F, (∀ i, g.input i=F) ∧
    (∀ row ∈ g.words, ∃ u v, row=[u,v] ∧ GuardAt F 1 u ∧ GuardAt F 2 v) ∧
    (∀ i, Unified.Inside F (g.lo i) ∧ Unified.Inside F (g.hi i) ∧
      g.lo i ≤ a i ∧ a i ≤ g.hi i ∧ g.lo i ≤ d i ∧ d i ≤ g.hi i)

theorem guard_at {I : Interval} (h : I.Good f) (i : Fin 3) :
    GuardAt (Fmt f) i (gate f (shiftBy f) i I) := by
  have a : rank f I.lo ≤ rank f I.hi := by have := h.2.1; unfold rank; omega
  have m := h.1; have n := h.2.2
  refine ⟨rfl,rfl,rfl,?_,a,?_⟩ <;> simp only [FiniteRank,gate,Fmt,shifted_limit] <;> omega

theorem star_rows (f : Formula) :
    ∀ row ∈ (instance3 f).words, ∃ u v, row=[u,v] ∧
      GuardAt (Fmt f) 1 u ∧ GuardAt (Fmt f) 2 v := by
  intro row m
  obtain ⟨w,h,rfl⟩ := List.mem_map.mp m
  have v := table_good f w h
  exact ⟨_,_,rfl,guard_at v.1 _,guard_at v.2 _⟩

theorem end_rank (f : Formula) (i : Fin 3) :
    FiniteRank (format f) (first f i) ∧ FiniteRank (format f) (last f i) := by
  let u : Site := ⟨scale f.n/2, farL f,-ticks f/16⟩
  let v : Site := ⟨3*scale f.n/2-1, xHi f,ticks f/16⟩
  have lo : Box f u := range_iff.mp (fun j => ⟨Int.le_refl _,Int.le_of_lt (strict_ranges f j)⟩)
  have hi : Box f v := range_iff.mp (fun j => ⟨Int.le_of_lt (strict_ranges f j),Int.le_refl _⟩)
  have a := all_finite lo i
  have d := all_finite hi i
  change FiniteRank _ (coords f u i) ∧ FiniteRank _ (coords f v i)
  unfold FiniteRank; omega

theorem inner_rank (f : Formula) (i : Fin 3) (l : first f i ≤ k) (h : k ≤ last f i) :
    FiniteRank (format f) k := by
  have t := end_rank f i
  unfold FiniteRank at *; omega

theorem inside_amount (h : FiniteRank (format f) k) :
    Unified.Inside (Fmt f) (amount f k) := by
  apply ((round_some_iff _ _ k).mp _).1
  rw [round_iff (K:=Rat),amount_eq,Fmt,unit_shift,shifted_rounds]
  have := pos Rat f
  have m := RealAxis.around this (format f) k
  refine ⟨h,?_,?_⟩ <;> left <;> grind

theorem legal_lower (f : Formula) (i : Fin 3) : Unified.Inside (Fmt f) ((instance3 f).lo i) := by
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · change Unified.Inside (Fmt f) (amount f (anchorRank f (pinK f))-1)
    apply ((round_some_iff _ _ (anchorRank f (edgeK f-2))).mp _).1
    rw [round_iff (K:=Rat),embed_sub,amount_eq,Fmt,unit_shift,shifted_rounds]
    exact ⟨halo_finite (halo_start f).1,first_wall f⟩
  · exact inside_amount (inner_rank f 1 (Int.le_of_lt (left_inside f).1) (Int.le_of_lt (left_inside f).2))
  exact inside_amount (end_rank f 2).1



theorem probe_safe (f : Formula) (b : Bool) :
    SafeMargin (instance3 f).Region (1:K) (embedPointD (fixed f b)) := by
  rw [semantics_eq,fixed_eq]
  exact (attachment f b).ends.1

theorem probe_room_one (f : Formula) (b : Bool) (i : Fin 3) :
    (instance3 f).lo i+1 ≤ fixed f b i ∧ fixed f b i+1 ≤ (instance3 f).hi i := by
  have s := probe_safe (K:=Rat) f b
  have l := (s (fun j => embedPointD (fixed f b) j-1) (fun _ => by grind)).1 i
  have h := (s (fun j => embedPointD (fixed f b) j+1) (fun _ => by grind)).1 i
  unfold embedPointD at l h
  constructor <;> rw [← rationalLineD.order (K:=Rat),← rationalLineD.add,rat_oneD] <;> grind

theorem legal_star (f : Formula) : StarBox (instance3 f) (fixed f false) (fixed f true) := by
  refine ⟨Fmt f,fun _ => rfl,star_rows f,?_⟩
  intro i
  have a := probe_room_one f false i
  have d := probe_room_one f true i
  exact ⟨legal_lower f i,inside_amount (end_rank f i).2,by grind,by grind,by grind,by grind⟩

theorem format_parameters (f : Formula) :
    (Fmt f).p = prec f+1 ∧ (Fmt f).lo = -9 ∧
    (Fmt f).hi = (exponent f.n:Int)+(prec f:Int)+4 := by
  simp only [Fmt,shiftBy,shifted,Frame.format,baseExp,true_and]
  omega

theorem number_words (f : Formula) :
    (instance3 f).words.length = (words f false 0).length + 3 ∧
    (instance3 f).words.length ≤ 92*f.n+80*f.m+227 := by
  simp only [instance3,program,List.length_map,extra_words,true_and]
  have := words_length f false 0; omega

end Endpoint
end Rails
end Unified
