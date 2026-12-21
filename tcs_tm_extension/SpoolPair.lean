import SpoolTime
import ReturnPair

/-! Run an ordinary computation, retain its short result, then run a
streaming computation on the same input. Delimit the result with Wrap. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Return
namespace Spool
variable {q y d z l v₀ v₁ v₂ v₃ : Word} {R P : Return.Rule} {α : X → Action}
variable {c h₀ : Code} {t t₀ : Nat → Nat} {B : Nat}
open Duo
variable {N C : Nat} {A S : Return.Rule} {tag : Word}

theorem promote (e : Trace R P d B q y v₀ v₁ n)
    (p : ∀ u a, R d u a → S d (tag++u) (forward tag a))
    (s : ∀ u a, P d u a → A d (tag++u) a) (b : tag.length+B≤N) :
    Trace S A d N (tag++q) y v₀ v₁ n := by
  induction e with
  | leaf h r a => exact .leaf (by rw [List.length_append];omega) (p _ _ r) (s _ _ a)
  | call h r a _ _ j k =>
    rw [← List.append_assoc] at k
    exact .call (by rw [List.length_append];omega) (p _ _ r) (s _ _ a) j k
  | more _ h ih => exact .more ih h

def delayed (P : Return.Rule) := start nilRule (table [nilRule,P,nilRule,nilRule])

theorem delayed_quick (p : Quick P) : Quick (delayed P) :=
  Quick.start nil_quick (Quick.pair nil_quick (Quick.pair p
    (Quick.pair nil_quick (Quick.pair nil_quick impossible_quick))))

theorem paired (l : Eval S d B [] y n) (r : Trace R P d C [] [] [] v₁ m)
    (h : 5+B+C+2*y.length ≤ N) :
    Trace (together S R) (delayed P) d N [] (TM.wrap y []) [] v₁ (n+m+3) := by
  have a : together S R d [] (invoke (header 0) (header 2)) := ⟨d,rfl,rfl,rfl⟩
  have u := promote (S:=together S R) (A:=delayed P) (tag:=header 0) (quiet l [])
    (fun q a b => ⟨⟨d,q,a,b⟩,rfl,rfl,rfl⟩) (fun _ _ h => h) (N:=N) (by rw [header_length];omega)
  have v := promote (S:=together S R) (A:=delayed P) (tag:=header 1) r
    (fun q a b => ⟨⟨d,q,a,b⟩,rfl,rfl,rfl⟩) (fun _ _ h => h) (N:=N) (by rw [header_length];omega)
  rw [List.append_nil] at u v
  have b : together S R d (header 2++y) (Duo.next y) := ⟨(d,y),rfl,rfl,rfl⟩
  have c : together S R d (header 3++TM.wrap y []++[]) (done (TM.wrap y [])) := by
    rw [List.append_nil]
    exact ⟨(d,TM.wrap y []),rfl,rfl,rfl⟩
  have w : Trace (together S R) (delayed P) d N (header 3++TM.wrap y []++[]) (TM.wrap y []) v₁ v₁ 1 :=
    by simpa only [List.append_nil] using
      Trace.leaf (B:=N) (v:=v₁) (by simp [TM.wrap];omega) c
        (show delayed P d (header 3++TM.wrap y []++[]) (done []) from rfl)
  have z := Trace.call (B:=N) (by simp;omega) b
    (show delayed P d (header 2++y) (done []) from rfl) (v:=[]) v w
  exact (Trace.call (B:=N) (P:=delayed P) (v:=[]) (Nat.zero_le _) a (z:=[]) rfl u z).more (by omega)

end Spool
end Uniform
