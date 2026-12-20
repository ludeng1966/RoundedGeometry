import Unified.PromiseEncoding

/-!
An explicit length bound and the logical many-one statement on strings.
These are separate from the external Turing-machine time and space bounds.
-/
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

open Bits

theorem width_pos (f : Formula) : 0 < width f := by rw [width_eq]; omega

theorem header_size (f : Formula) :
    (headerCode.put (formatData (Fmt f))).length ≤ width f+16 := by
  rw [formatData,headerCode,pair_size,pair_size,signed_size,signed_size,
      unary_size,unary_size,unary_size,width_eq]
  have := unary_bounds f; omega

theorem point_size {v : VecD Rat 3} (h : ∀ i, Short f (v i)) :
    (pointCode.put (pointData v)).length ≤ 6*width f+15 := by
  have s (i : Fin 3) := rat_bound (width_pos f) (h i).1 (h i).2
  rw [pointCode,pointData,pair_size,pair_size]
  have := s 0; have := s 1; have := s 2; omega

theorem position_size (f : Formula) : (positionsCode.put (positions f)).length ≤ 24*width f+60 := by
  rw [positions,positionsCode,pair_size,pair_size,pair_size]
  have := point_size (v:=(instance3 f).lo) (fun i => (short_box f i).1)
  have := point_size (v:=(instance3 f).hi) (fun i => (short_box f i).2)
  have := point_size (short_fixed f false)
  have := point_size (short_fixed f true)
  omega

theorem row_size (f : Formula) (w : Word) (a : w ∈ table f) :
    (rowCode.put (rowData f w)).length ≤ 8*width f+8 := by
  have h := table_good f w a
  obtain ⟨_,_,_,l,_,u⟩ := guard_at h.1 1
  obtain ⟨_,_,_,v,_,m⟩ := guard_at h.2 2
  simp only [gate] at l u v m
  have := signed_bound (width_pos f) (short_index l)
  have := signed_bound (width_pos f) (short_index u)
  have := signed_bound (width_pos f) (short_index v)
  have := signed_bound (width_pos f) (short_index m)
  rw [rowCode,rowData,pair_size,pair_size,pair_size]
  unfold numberCode; omega

theorem encoded_size (f : Formula) :
    (emitBits f).length ≤ 25*width f+77+(table f).length*(8*width f+9) := by
  have m : ((sequence rowCode).put ((table f).map (rowData f))).length ≤
      (table f).length*(8*width f+8+1)+1 := by
    have h := rows_bound rowCode (m:=8*width f+8) ((table f).map (rowData f)) (by
      intro x hx
      obtain ⟨w,l,rfl⟩ := List.mem_map.mp hx
      exact row_size f w l)
    rwa [List.length_map] at h
  rw [emitBits,fieldCode,fields,pair_size,pair_size]
  rw [show 8*width f+8+1=8*width f+9 by omega] at m
  have := header_size f; have := position_size f
  omega

def bitBound (n m : Nat) :=
  let w := 105*n + 48*m + 525
  25*w + 77 + (92*n + 80*m + 227)*(8*w+9)

theorem quadratic (f : Formula) : (emitBits f).length ≤ bitBound f.n f.m := by
  apply Nat.le_trans (encoded_size f)
  have w := (unary_bounds f).2
  have m : (table f).length ≤ 92*f.n+80*f.m+227 := by
    rw [extra_words]; have := words_length f false 0; omega
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul m (by omega))

def Instance.Legal (u : Instance) := StarBox u.body u.source u.target

def Instance.R (u : Instance) : K → Prop := Spectrum u.body u.source u.target

def CodeClass (K : Type) [LE K] [LT K] [Field K] (s : Stream) (answer : Bool) :=
  ∃ u, readBits3 s = some u ∧ u.Legal ∧ SupOne (u.R (K:=K)) ∧
    (u.R (1:K) ↔ answer = true)

theorem disjoint (K : Type) [LE K] [LT K] [Field K] {s : Stream} :
    ¬ (CodeClass K s true ∧ CodeClass K s false) := by
  rintro ⟨⟨x,m,_,_,a⟩,⟨y,n,_,_,d⟩⟩
  have e := Option.some.inj (m.symm.trans n)
  subst y
  have bad : false=true := d.mp (a.mpr rfl)
  contradiction

theorem code_iff (complete : CompleteD K) (f : Formula) (v : Bool) :
    CodeClass K (emitBits f) v ↔ (Truth f ↔ v=true) := by
  constructor
  · rintro ⟨u,m,_,_,h⟩
    rw [roundtrip] at m
    have g := Option.some.inj m
    subst u
    exact (endpoint complete f).symm.trans h
  intro q
  exact ⟨instanceOf f,roundtrip f,legal_star f,promised f,(endpoint complete f).trans q⟩

theorem encoded_reduction (complete : CompleteD K) (f : Formula) :
    (emitBits f).length ≤ bitBound f.n f.m ∧
    readBits3 (emitBits f) = some (instanceOf f) ∧
    (instanceOf f).Legal ∧ SupOne (radii (K:=K) f) ∧
    (CodeClass K (emitBits f) true ↔ Truth f) ∧
    (CodeClass K (emitBits f) false ↔ ¬ Truth f) := by
  refine ⟨quadratic f,roundtrip f,legal_star f,promised f,?_,?_⟩ <;>
    simp [code_iff complete]


end Endpoint
end Rails
end Unified
