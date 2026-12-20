import Unified.PromiseCard

/-! Read the actual unary header of an arbitrary successfully decoded
instance. Neither a valid formula nor a special output encoding is
required on this side of the argument. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Upper

open Wiring
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {V : CutsD Rat 3} {a b : VecD Rat 3}

open Bits
variable {s u : Stream}

theorem unary_prefix {n : Nat} (h : unary.get s = some (n,u)) : s = unary.put n ++ u := by
  change unaryGet s = _ at h
  induction s generalizing n with
  | nil => simp [unaryGet] at h
  | cons v s ih =>
    cases v with
    | false =>
      simp [unaryGet] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    | true =>
      rw [unaryGet] at h
      cases e : unaryGet s with
      | none => simp [e] at h
      | some q =>
        obtain ⟨k,t⟩ := q
        simp [e] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [ih e]
        simp [unary,List.replicate_succ]

theorem signed_prefix {i : Int} (h : (signed unary).get s = some (i,u)) :
    i.natAbs + u.length ≤ s.length := by
  cases s with
  | nil => contradiction
  | cons b s =>
    cases m : unary.get s with
    | none =>
      change unaryGet s = none at m
      simp [signed,repack,pair,flag,unary,m] at h
    | some q =>
      obtain ⟨n,t⟩ := q
      have e := unary_prefix m
      have l := congrArg List.length e
      rw [List.length_append,unary_size] at l
      change unaryGet s = _ at m
      simp [signed,repack,pair,flag,unary,m] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [List.length_cons]
      split <;> omega

theorem pair_split {α β : Type} {A : Codec α} {B : Codec β} {x : α} {y : β}
    (h : (pair A B).get s = some ((x,y),u)) :
    ∃ v, A.get s = some (x,v) ∧ B.get v = some (y,u) := by
  obtain ⟨⟨a,t⟩,m,r⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨b,z⟩,w,l⟩ := Option.bind_eq_some_iff.mp r
  change some ((a,b),z) = some ((x,y),u) at l
  simp at l
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := l
  exact ⟨_,m,w⟩

theorem header_charge {z : Header} (h : headerCode.get s = some (z,u)) :
    z.1 + z.2.1.natAbs + z.2.2.natAbs ≤ s.length := by
  obtain ⟨t,a,b⟩ := pair_split h
  obtain ⟨r,c,d⟩ := pair_split b
  have l := signed_prefix c
  have m := signed_prefix d
  rw [unary_prefix a,List.length_append,unary_size]
  change z.2.1.natAbs+r.length ≤ t.length at l
  change z.2.2.natAbs+u.length ≤ r.length at m
  omega

theorem format_output {z : Header} {F : Rank.Format} (h : readFormat z = some F) :
    formatData F = z := by
  unfold readFormat at h
  split at h
  · split at h
    · cases Option.some.inj h; rfl
    contradiction
  contradiction

theorem read_charge {I : Instance} (h : readBits3 s = some I) (i : Fin 3) :
    formatCharge (I.body.input i) ≤ s.length := by
  obtain ⟨⟨⟨u,v,ws⟩,t⟩,m,n⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,base,_⟩ := pair_split m
  have size := header_charge base
  cases t with
  | cons => contradiction
  | nil =>
    obtain ⟨F,ok,a⟩ := Option.bind_eq_some_iff.mp n
    change some (unpack F v ws) = _ at a
    have eq : formatData F = u := format_output ok
    subst u
    cases Option.some.inj a
    exact size


theorem linear_depth (n : Nat) : depthBound n = 6*n + 26 := by unfold depthBound; omega

/-- This is a decision predicate on the decoded graph, not a statement
that evaluating the library's explicit reference solver uses small space. -/
def Test (s : Stream) :=
  ∃ I, readBits3 s = some I ∧
    Sq (allowed I) (edge I) (depthBound s.length) I.source I.target

theorem bounded_grid (complete : CompleteD K) {I : Instance} (h : readBits3 s = some I) :
    (vertices I).length ≤ 2^(6*s.length+26) ∧
    (∀ a, (samplePointsD (windowD I.body.diagram.cuts a 1)).length ≤ 2^(6*s.length+24)) ∧
    (Sq (allowed I) (edge I) (6*s.length+26) I.source I.target ↔ I.R (1:K)) := by
  have g := graph_count I (read_charge h)
  rw [linear_depth] at g
  refine ⟨g,fun a => ?_,sq_iff complete I g⟩
  rw [show 6*s.length+24=6*(s.length+4) by omega]
  exact cube_count I.body a (read_charge h)

theorem test_iff (complete : CompleteD K) {I : Instance} (h : readBits3 s = some I) :
    Test s ↔ I.R (1:K) := by
  rw [Test,← sq_iff complete I (graph_count I (read_charge h))]
  constructor
  · rintro ⟨J,g,p⟩
    cases Option.some.inj (h.symm.trans g)
    exact p
  exact fun k => ⟨_,h,k⟩

theorem separates (complete : CompleteD K) {b : Bool} (h : CodeClass K s b) : Test s ↔ b=true := by
  obtain ⟨_,r,_,_,e⟩ := h
  exact (test_iff complete r).trans e

end Upper

end Endpoint
end Rails
end Unified
