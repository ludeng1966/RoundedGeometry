import RailBudget

/-! Output interface. The first field is the original-set track, the
second the interior track. Each field is a success bit, a reachability
bit and a little-endian binary component count, or one rejection bit. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Unified.Rails.Endpoint RN Wiring.Phase Wiring.Phase.Guards Wiring.Phase.Guards.Front
namespace Rail
variable {I : X → Instance} {J : Instance} {σ : Bool} {φ : X → Rank.Format}
variable {ax ay : Fin 3} {z t : X → Int} {d : X → Rat} {U : X → Unified.Gate 3}
variable {L : X → Rule} {r₁ r₂ : (x : X) → Row (I x)}
open Input
variable {S T : X → List Nat} {U₁ U₂ : X → List Run} {l : X → Run}
variable {label : X → Nat → Nat} {k₁ k₂ : X → Nat} {τ : X → Run × List Run}
open Return
namespace Engine
open DAG
variable {s : Book} {w₀ : Word} {out : Output}

def decode : Word → Option Output
  | true :: r :: l => some (val l,r)
  | _ => none

def unpack (w : Word) : Word × Word :=
  let n := front w
  let v := w.drop (n+1)
  (v.take n,v.drop n)

def observe (w : Word) (σ : Bool) := decode (if σ then (unpack w).2 else (unpack w).1)
def failure := TM.wrap [false] [false]

theorem decode_answer (o : Output) : decode (Border.output o)=some o := by
  simp [decode,Border.output]

theorem unpack_wrap (a b : Word) : unpack (TM.wrap a b)=(a,b) := by
  unfold unpack TM.wrap
  rw [front_read]
  dsimp only
  rw [show a.length+1=(header a.length).length from (header_length _).symm,
    List.drop_left,List.take_left,List.drop_left]

theorem decode_reply (σ : Bool) (w : Word) : decode (reply σ w)=(Cost.runBits σ w).1 := by
  rw [Cost.run_exact,cachedBits_eq,reply]
  cases solveBits σ w with
  | none => rfl
  | some o => exact decode_answer o

theorem observe_both (w : Word) (σ : Bool) : observe (both w) σ=(Cost.runBits σ w).1 := by
  cases σ <;> simp [observe,both,unpack_wrap,decode_reply]

theorem both_ok (s : Book) :
    both s.word = TM.wrap (Border.output (solve s.ok false)) (Border.output (solve s.ok true)) := by
  rw [both,reply_ok,reply_ok]

theorem no_book (w : Word) : valid w=false ↔ ¬∃I,readBits3 w=some I ∧ I.Legal := by
  refine ⟨rejected,fun h => ?_⟩
  cases e : valid w with
  | false => rfl
  | true => exact False.elim (h ⟨read w,valid_read e⟩)

theorem both_reject (w : Word) : both w=failure ↔ ¬∃I,readBits3 w=some I ∧ I.Legal := by
  constructor
  · intro e
    apply (reject_iff false w).mp
    rw [← observe_both,e]
    simp [observe,failure,unpack_wrap,decode]
  intro h
  rw [both,reply,reply,(no_answer w false).mpr h,(no_answer w true).mpr h]
  rfl

@[simp] theorem observe_failure (σ : Bool) : observe failure σ=none := by
  simp [observe,failure,unpack_wrap,decode]

theorem both_length (w : Word) : (both w).length ≤ 6*w.length + 19 := by
  have := reply_length false w
  have := reply_length true w
  simp only [both,TM.wrap,List.length_append,header_length]
  omega

end Engine
end Rail
end Uniform
