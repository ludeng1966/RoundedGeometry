import PhaseCompiler
import SerialDecode

/-! The legality checker also runs on malformed decoded inputs.
All four guard fields are small before any range test is made. -/
open Unified
namespace Wiring.Phase.Guards.Front.Cost
open Unified.Rails.Endpoint Unified.Rails.Endpoint.Upper
open Wiring.Phase.Slices
variable {I : Instance} {s : Bits.Stream} {n : Nat} {σ : Bool} {F : Rank.Format}
open Bits
variable {t : Stream} {L : List Record4}

def Short (n : Nat) (u : Record4) :=
  u.1.natAbs < 2^n ∧ u.2.1.natAbs < 2^n ∧
  u.2.2.1.natAbs < 2^n ∧ u.2.2.2.natAbs < 2^n

theorem short_record (n : Nat) : Bounds rowCode n (Short n) :=
  Bounds.pair (integer_bound n)
    (Bounds.pair (integer_bound n) (Bounds.pair (integer_bound n) (integer_bound n)))

theorem rows_short (k : Nat) (h : rowsGet rowCode k s = some (L,t)) (l : s.length ≤ n) :
    ∀ u ∈ L, Short n u := by
  induction k generalizing s L with
  | zero => contradiction
  | succ k ih =>
    cases s with
    | nil => contradiction
    | cons b s =>
      cases b
      · change some ([],s) = some (L,t) at h
        cases Option.some.inj h
        simp
      rw [rowsGet] at h
      obtain ⟨⟨v,q⟩,x,y⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨us,r⟩,a,b⟩ := Option.bind_eq_some_iff.mp y
      change some (v::us,r) = some (L,t) at b
      cases Option.some.inj b
      rw [List.length_cons] at l
      obtain ⟨e,u⟩ := short_record n (by omega) x
      intro z g
      rcases List.mem_cons.mp g with rfl|m
      · exact u
      exact ih a (by omega) z m

theorem decoded_form (h : readBits3 s = some I) :
    (∀ i, I.body.input i = fmt I) ∧
    ∀ w ∈ I.body.words, ∃ u, w=readRow (fmt I) u ∧ Short s.length u := by
  obtain ⟨⟨⟨u,v,ws⟩,r⟩,m,e⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a,p,b⟩ := pair_split m
  obtain ⟨q,y,t⟩ := pair_split b
  have i := (Bounds.pair (unary_bound s.length) (Bounds.pair (exp_bound _) (exp_bound _))
    (Nat.le_refl _) p).1
  have j := (Bounds.pair (Bounds.pair (point_bound _) (point_bound _))
    (Bounds.pair (point_bound _) (point_bound _)) i y).1
  have w := rows_short q.length (s:=q) (L:=ws) (t:=r) t (Nat.le_trans j i)
  cases r with
  | cons => contradiction
  | nil =>
    obtain ⟨F,_,g⟩ := Option.bind_eq_some_iff.mp e
    change some (unpack F v ws) = _ at g
    cases Option.some.inj g
    refine ⟨fun _ => rfl,?_⟩
    intro z l
    obtain ⟨o,a,rfl⟩ := List.mem_map.mp l
    exact ⟨o,rfl,w o a⟩

end Wiring.Phase.Guards.Front.Cost
