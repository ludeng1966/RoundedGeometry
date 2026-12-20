import ShiftFormat

/-!
Correctness of the geometric reduction for every normalized closed input.
Theorem statements concern word lists, real input positions, erosion of
the union, paths, counts and format size. No time-complexity class or
Turing-machine semantics is postulated in this file.
-/
open Lean.Grind Std RN Margin
namespace Wiring.Frame
open Pillar
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {f : Formula} {δ e : K} {p q : Site} {x y : VecD K 3}
variable {A : Site → Prop} {ws : List Word} {σ : Bool}

def Result (f : Formula) (t : Nat) (e : K) :=
  let original := ShiftedPhysical f K t (words f false 0)
  let filled := ShiftedPhysical f K t (words f true 0)
  let pair := ShiftedPhysical f K t (parallelCopy f)
  ∃ c b : Nat, ((Truth f ∧ c = b) ∨ (¬ Truth f ∧ c = b+1)) ∧
    ∀ σ : Bool,
      (ArcD (Erode original σ e) (ShiftedProbe f K t (start f))
        (ShiftedProbe f K t (stop f)) ↔ Truth f) ∧
      Components (Erode original σ e) c ∧
      Components (Erode filled σ e) b ∧
      Components (Erode pair σ e) (c+b) ∧
      (∀ n, Components (Erode pair σ e) n → (Truth f ↔ n%2 = 0) ∧ (¬ Truth f ↔ n%2 = 1))

theorem reduction (complete : CompleteD K) (he : 0 ≤ e) (f : Formula) (t : Nat)
    (h : 2*e < delta K f t) : Result f t e := by
  have d := delta_pos K f t
  obtain ⟨c,b,v,s⟩ := physical_counts complete d f
  simp only [Result,shift_physical,shift_probe]
  exact ⟨c,b,v,fun σ => ⟨physical_truth complete d he h f σ,
    (s σ e he h).1,(s σ e he h).2.1,(s σ e he h).2.2,
    fun _ w => physical_parity complete d he h w⟩⟩

theorem unscaled (complete : CompleteD K) (f : Formula) : Result f 0 (0:K) :=
  reduction complete (by grind) f 0 (by have := delta_pos K f 0; grind)

/-- One additional shift z, chosen solely from the prescribed radius,
works uniformly for every number of variables, every quantifier prefix
and every matrix. The rest of the shift is explicit and linear. -/
theorem fixed_radius (complete : CompleteD K) (he : 0 ≤ e) :
    ∃ z : Nat, ∀ f : Formula,
      denomExp f + z ≤ 70*f.n+32*f.m+359+z ∧ Result f (denomExp f+z) e := by
  obtain ⟨z,hz⟩ := beyond complete e
  refine ⟨z,fun f => ⟨Nat.add_le_add_right (format_size f).2 _,?_⟩⟩
  exact reduction complete he f _ (by rw [clear_units]; exact hz)

theorem encoding_bounds (f : Formula) (t : Nat) :
    (parallelCopy f).length ≤ 184*f.n+160*f.m+448 ∧
    (shifted f t).p ≤ 35*f.n+16*f.m+175 ∧
    (shifted f t).lo.natAbs ≤ 35*f.n+16*f.m+184+t ∧
    (shifted f t).hi.natAbs ≤ 3*f.n+7+t ∧
    Rank.K (shifted f t) < 2^(2*prec f+1) ∧
    ∀ w ∈ parallelCopy f, Word.Good f w := by
  have s := format_size f
  refine ⟨parallel_length f,?_,?_,?_,by rw [shifted_limit]; exact short_ranks f,
    fun _ h => parallel_good h⟩ <;> simp only [shifted,format,baseExp,exponent] <;> omega

end Wiring.Frame
