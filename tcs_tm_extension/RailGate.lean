import RailAnswers
import ReturnGate

/-! A uniform syntactic guard can reject excessive depths on every
word. The guard runs in the program and needs no depth certificate. -/
namespace Uniform
open Counting Unified.Rails.Endpoint RN Wiring.Phase Wiring.Phase.Guards Wiring.Phase.Guards.Front
namespace Rail
namespace Engine
open Return
variable {X : Type} {s : Book} {d k : Nat} {t : Nat → Nat} {w : Word}

def meets (d : Nat) (w : Word) := valid w && decide (Cost.depth (read w) ≤ d)
def limited (d : Nat) (w : Word) := if meets d w then both w else failure

theorem meets_iff (d : Nat) (w : Word) : meets d w=true ↔
    ∃ I, readBits3 w=some I ∧ I.Legal ∧ Cost.depth I ≤ d := by
  rw [meets,Bool.and_eq_true_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨read w,(valid_read a).1,(valid_read a).2,b⟩
  rintro ⟨I,a,b,c⟩
  obtain ⟨h,r⟩ := accepts_book ⟨w,I,a,b⟩
  exact ⟨h,by change read w=I at r;rwa [r]⟩

theorem valid_fast {E : Env X} {v : X → Word} (b : Calc E v) :
    Bit E (fun x => valid (v x)) :=
  (Reader.accepts_fast b).and (Reader.payload_fast b).legal

theorem thresholds_fast {d : Word → Nat} (q : Fast id (fun w => unary (d w))) :
    Fast id (fun w => [meets (d w) w]) := by
  intro X E v b
  change Calc E v at b
  have y : Num E (fun x => d (v x)) := q (x:=v) b
  apply Bit.cases (b:=fun x => meets (d (v x)) (v x)) (valid_fast b)
  · let e := E.restrict (fun x => valid (v x)=true)
    have z (x : {x // valid (v x)=true}) := valid_read x.property
    have p := of_word (b.lift e) (fun x => (z x).1) (fun x => (z x).2)
    apply ((p.depth (p.runs (b.lift e) (fun x => (z x).1))).le (y.lift e)).eq
    intro x;simp [meets,x.property]
  apply (Bit.const false).eq
  intro x;simp [meets,x.property]

theorem meets_fast (d : Nat) : Fast id (fun w => [meets d w]) :=
  thresholds_fast (d:=fun _ => d) (by intro X E v _;exact .const _)

theorem charge_small {f u : X → Nat} (r : Small u f) (g : X → Nat)
    (h : Small u (fun x => 70 ^ g x)) :
    Small u (fun x => Cost.fixedMax (f x) (g x)) := by
  have a := (Small.const 2).mul (((Small.const 2).mul (r.add (.const 1))).add (.const 281))
  exact (Small.const 1).add ((runMaxSmall r).mul ((a.mul h).add (.const 4)))

theorem gated {ok : Word → Bool} (test : Fast id (fun w => [ok w]))
    {bound : Word → Nat} (a : Small List.length bound)
    (h : ∀ w, ok w=true → work w ≤ bound w) :
    PolynomialTime id (fun w => if ok w then both w else failure) := by
  have p := Quick.restricted (R:=Duo.together (control false) (control true))
    (Duo.together_quick (control_quick false) (control_quick true)) (accept:=ok)
    (u:=id) test failure roomPair_small both_eval
  apply p.polynomial
  apply (((Small.const 50).mul a).add (.const 2)).le
  intro w
  change (if ok w then effort w + effort w + 3 else 1) + 1 ≤ 50*bound w+2
  split
  · have := h w (by assumption)
    have := effort_bound w
    omega
  omega

theorem thresholds_time {d : Word → Nat} (q : Fast id (fun w => unary (d w)))
    (r : Small List.length (fun w => 70 ^ d w)) :
    PolynomialTime id (fun w => limited (d w) w) := by
  apply gated (ok:=fun w => meets (d w) w) (thresholds_fast (d:=d) q)
    (charge_small (Small.base List.length) d r)
  intro w v
  obtain ⟨I,a,b,c⟩ := (meets_iff (d w) w).mp v
  let s : Book := ⟨w,I,a,b⟩
  change work s.word ≤ Cost.fixedMax s.word.length (d s.word)
  rw [work_ok,nodes_eq s.decoded s.ok]
  exact Cost.fixed_depth s.decoded s.ok c

theorem limited_time (d : Nat) : PolynomialTime id (limited d) :=
  thresholds_time (d:=fun _ => d) (by intro X E v _;exact .const _) (.const (70^d))

theorem limited_reject (d : Nat) (w : Word) :
    limited d w=failure ↔ ¬∃I,readBits3 w=some I ∧ I.Legal ∧ Cost.depth I ≤ d := by
  rw [← meets_iff,limited]
  split
  · rename_i h
    obtain ⟨I,a,b,_⟩ := (meets_iff d w).mp h
    exact iff_of_false (fun r => (both_reject w).mp r ⟨I,a,b⟩) (fun r => r h)
  simp [*]

end Engine
end Rail
end Uniform
