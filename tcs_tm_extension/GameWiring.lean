import GameCompletion

/-! Conversion to the paper's inside-out variable indices. Duplicate
the last clause until the row count is twice the input row count.
One unused outer existential meets the normal form unconditionally. -/
namespace Uniform.Game
open Counting
variable {A B C X Y Z : Type} {s : A → Word} {t : B → Word} {G : Env X} {H : Env Y}
variable {p p₁ p₂ : A → Bool} {f g : A → Nat}
variable {u v w : Word} {m n i j k : Nat} {a b : Bool}
variable {q q₁ q₂ : A → Word} {V V₁ V₂ : A → Word → Bool}

open Wiring.Rows

def fill (e : Bits) (n : Nat) (w : Word) : Bits :=
  fun i => if i<n then expand w (n-1-i) else e i

theorem fill_cons (e : Bits) (n : Nat) (b : Bool) (w : Word) :
    fill (Wiring.bindBit e n b) n w=fill e (n+1) (b::w) := by
  funext i
  unfold fill Wiring.bindBit expand
  by_cases h : i<n
  · rw [ite_eq_left h,ite_eq_left (show i<n+1 by omega),
      show n+1-1-i=n-1-i+1 by omega,List.getElem?_cons_succ]
  by_cases g : i=n
  · subst i;simp
  simp [h,g,show ¬ i<n+1 by omega]

theorem prefix_play (f : Wiring.Formula) (q : Word) (e : Bits) (n : Nat) (l : q.length=n)
    (a : ∀ j, j<n → f.universal j=expand q (n-1-j)) :
    Wiring.runPrefix f n e = play q (fun w => Wiring.testMatrix f (fill e n w)) := by
  induction q generalizing n e with
  | nil =>
    simp at l;subst n
    have : fill e 0 []=e := by funext;simp [fill]
    rw [Wiring.runPrefix,play,this]
  | cons c q ih =>
    cases n with
    | zero => simp at l
    | succ n =>
      simp at l
      have g : ∀ j, j<n → f.universal j=expand q (n-1-j) := by
        intro j h;rw [a j (by omega),show n+1-1-j=n-1-j+1 by omega]
        rfl
      have z : f.universal n=c := by simpa [expand] using a n (by omega)
      simp only [Wiring.runPrefix,z,ih _ n l g,play,fill_cons,join]
      cases c <;> simp [Bool.and_comm,Bool.or_comm]

def padded (q : Word) (A : CNF) := q ++ List.replicate (A.r-q.length) false

def index (A : CNF) (c : Nat) := min c (A.m-1)

theorem index_ok (A : CNF) (c : Nat) : index A c < A.m := by
  have := A.nonempty;unfold index;omega

def convert (q : Word) (A : CNF) : Wiring.Formula where
  n := A.r+1
  m := 2*A.m
  depth := Nat.zero_lt_succ _
  pairs := by have := A.nonempty;omega
  even := by omega
  universal j := if j<A.r then expand (padded q A) (A.r-1-j) else false
  outer := by simp
  variableAt c i := A.r-1-(A.lit (index A c) i).bit
  positive c i := (A.lit (index A c) i).prime
  scope := by intro c h i g;omega

theorem test_convert (q : Word) (A : CNF) (e : Bits) (w : Word) :
    Wiring.testMatrix (convert q A) (fill e A.r w)=A.sat (expand w) := by
  have key (c i : Nat) (l : i<3) :
      fill e A.r w (A.r-1-(A.lit (index A c) i).bit)=expand w (A.lit (index A c) i).bit := by
    have := A.bound _ (index_ok A c) i l
    rw [fill,ite_eq_left (by omega : A.r-1-(A.lit (index A c) i).bit<A.r)]
    congr 1;omega
  apply Bool.eq_iff_iff.mpr
  simp only [Wiring.testMatrix,convert,CNF.sat,CNF.clause,CNF.holds,List.all_eq_true,
    List.any_eq_true,List.mem_range]
  constructor
  · intro h c g
    obtain ⟨i,l,t⟩ := h c (by omega)
    rw [key c i l,show index A c=c by unfold index;omega] at t
    exact ⟨i,l,t⟩
  intro h c _
  obtain ⟨i,l,t⟩ := h _ (index_ok A c)
  exact ⟨i,l,by rw [key c i l];exact t⟩

theorem convert_eval (q : Word) (A : CNF) (h : q.length≤A.r) :
    Wiring.evaluate (convert q A)=play q (doneCNF A) := by
  have l : (padded q A).length=A.r := by simp [padded];omega
  have t (e : Bits) : Wiring.runPrefix (convert q A) A.r e=play q (doneCNF A) := by
    rw [prefix_play _ _ _ _ l (by intro i g;simp [convert,g])]
    simp only [test_convert,padded,append]
    exact play_ext (fun u z => by simp [doneCNF,z])
  unfold Wiring.evaluate
  change Wiring.runPrefix (convert q A) (A.r+1) _=_
  rw [Wiring.runPrefix,t,t]
  simp

end Uniform.Game
