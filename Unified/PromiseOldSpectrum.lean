import Unified.PromiseClassify

/-! A separate reduction to recognizing the promise. Here the old
empty-spectrum construction is appropriate. It is deliberately not
used to prove hardness of the promised endpoint question. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Classify
open Wiring Bits Upper
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {I : Instance} {s : Stream} {a b : VecD Rat 3} {i j d : Nat}

open Wiring.Frame

def old (f : Formula) : Instance :=
  ⟨program f (shiftBy f) (words f false 0),
    probe f (shiftBy f) (start f),probe f (shiftBy f) (stop f)⟩

def oldPos (f : Formula) : Positions :=
  ((pointData (old f).body.lo,pointData (old f).body.hi),
    (pointData (old f).source,pointData (old f).target))

def oldBits (f : Formula) := fieldCode.put
  (formatData (Fmt f),oldPos f,(words f false 0).map (rowData f))

theorem decode_old (f : Formula) : readBits3 (oldBits f) = some (old f) := by
  have v := fieldCode.inverse
    (formatData (Fmt f),oldPos f,(words f false 0).map (rowData f)) []
  rw [List.append_nil] at v
  rw [readBits3,oldBits,v]
  simp [format_inverse,unpack,oldPos,point_inverse,List.map_map]
  rfl

theorem old_order (f : Formula) {i j : Int} (h : i ≤ j) : amount f i ≤ amount f j := by
  rw [← rationalLineD.order (K:=Rat),amount_eq,amount_eq]
  exact (center_le (pos Rat f) (format f) _ _).mpr h

theorem old_legal (f : Formula) : (old f).Legal := by
  refine ⟨Fmt f,fun _ => rfl,?_,?_⟩
  · intro row m
    obtain ⟨w,h,rfl⟩ := List.mem_map.mp m
    have v := old_good f w h
    exact ⟨_,_,rfl,guard_at v.1 _,guard_at v.2 _⟩
  intro i
  have p := probe_strict f (start f) (.inl rfl) i
  have q := probe_strict f (stop f) (.inr rfl) i
  exact ⟨inside_amount (end_rank f i).1,inside_amount (end_rank f i).2,
    old_order f (Int.le_of_lt p.1),old_order f (Int.le_of_lt p.2),
    old_order f (Int.le_of_lt q.1),old_order f (Int.le_of_lt q.2)⟩

theorem old_radii (complete : CompleteD K) (f : Formula) (r : K) :
    (old f).R r ↔ 0 ≤ r ∧ Truth f ∧ r ≤ 1 := by
  simp only [Instance.R,Spectrum,old,semantics,lift_probe]
  apply and_congr_right
  intro h
  rw [exact_closed complete h,unit_length]

theorem old_sup (complete : CompleteD K) (f : Formula) :
    SupOne ((old f).R (K:=K)) ↔ Truth f := by
  refine ⟨fun u => ((old_radii complete f 0).mp (below_one u (by grind) (by grind))).2.1,?_⟩
  intro t
  exact ⟨fun r z => ((old_radii complete f r).mp z).2.2,
    fun z h => h 1 ((old_radii complete f _).mpr ⟨by grind,t,by grind⟩)⟩

theorem old_size (f : Formula) : (oldBits f).length ≤ bitBound f.n f.m := by
  have pin (p : Site) (a : p=start f ∨ p=stop f) (i : Fin 3) :
      Short f (probe f (shiftBy f) p i) := by
    obtain ⟨l,h⟩ := probe_strict f p a i
    exact short_in_range f i (Int.le_of_lt l) (Int.le_of_lt h)
  have pl : (positionsCode.put (oldPos f)).length ≤ 24*width f+60 := by
    rw [oldPos,positionsCode,pair_size,pair_size,pair_size]
    have a := point_size (v:=(old f).body.lo) (fun i =>
      short_in_range f i (Int.le_refl _) (Int.le_of_lt (strict_ranges f i)))
    have b := point_size (v:=(old f).body.hi) (fun i => (short_box f i).2)
    have c := point_size (v:=(old f).source) (pin _ (.inl rfl))
    have d := point_size (v:=(old f).target) (pin _ (.inr rfl))
    omega
  have size := Writer.block_size f (words f false 0) (fun w h => by simp [table,h])
  have b : (oldBits f).length ≤ 25*width f+77+(words f false 0).length*(8*width f+9) := by
    rw [oldBits,fieldCode,pair_size,pair_size,Writer.rows_code,List.length_append,
      List.length_cons,List.length_nil]
    have := header_size f
    omega
  have := words_length f false 0
  have := unary_bounds f
  unfold bitBound
  exact Nat.le_trans b (Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega)))

def promiseReduction (s : Stream) := oldBits (Q.toFormula s)

theorem recognize_hard (complete : CompleteD K) (s : Stream) :
    (promiseReduction s).length ≤ Q.bound s.length ∧
      (recognized (promiseReduction s) = true ↔ Q.AcceptTree s) := by
  rw [promiseReduction,recognized_iff complete,decode_old,← Q.program_truth]
  have m := Q.program_cost s
  refine ⟨Nat.le_trans (old_size _) ?_,?_⟩
  · unfold Q.bound bitBound
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega))
  simp [old_legal,old_sup complete]

end Classify


end Endpoint
end Rails
end Unified
