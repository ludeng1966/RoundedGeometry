import GamePad

/-! Polynomially generated games with deterministic polynomial-time
matrices. A game is over actual input codes, including promises
when the index type is restricted. -/
namespace Uniform.Game
open Counting
variable {A B C X Y Z : Type} {s : A → Word} {t : B → Word} {G : Env X} {H : Env Y}
variable {p p₁ p₂ : A → Bool} {f g : A → Nat}
variable {u v w : Word} {m n i j k : Nat} {a b : Bool}
variable {q q₁ q₂ : A → Word} {V V₁ V₂ : A → Word → Bool}

def Matrix (s q : A → Word) (V : A → Word → Bool) :=
  ∀ {X : Type} {E : Env X} {a : X → A} {w : X → Word},
    Calc E (fun x => s (a x)) → Calc E w →
    (∀ x, (w x).length=(q (a x)).length) → Bit E (fun x => V (a x) (w x))

def Q (s : A → Word) (b : A → Bool) :=
  ∃ q V, Fast s q ∧ Matrix s q V ∧ ∀ a, play (q a) (V a) = b a

def Simple (s : A → Word) (b : A → Bool) :=
  ∀ {X : Type} {E : Env X} {a : X → A}, Calc E (fun x => s (a x)) → Bit E (fun x => b (a x))

theorem Q.eq (h : Q s p) (e : ∀ a, p a=p₁ a) : Q s p₁ := funext e ▸ h

theorem Q.base (h : Simple s p) : Q s p := by
  refine ⟨fun _ => [],fun a _ => p a,fun _ => .nil _,?_,fun _ => rfl⟩
  intro X E a w g _ _;exact h (a:=a) g

theorem Q.const (b : Bool) : Q s (fun _ => b) := Q.base (fun _ => .const _)

theorem Q.pre {e : B → A} (h : Q s p) (r : Fast t (fun x => s (e x))) :
    Q t (fun x => p (e x)) := by
  obtain ⟨q,V,g,k,c⟩ := h
  refine ⟨fun x => q (e x),fun x => V (e x),Fast.comp (g:=e) @g @r,?_,fun x => c (e x)⟩
  intro X E a w y z b
  exact k (a:=fun x => e (a x)) (r (x:=a) y) z b

theorem Q.pair (h : Q s p₁) (k : Q s p₂) (b : Bool) :
    Q s (fun x => join b (p₁ x) (p₂ x)) := by
  obtain ⟨q,V,a,c,r⟩ := h
  obtain ⟨t,U,d,e,g⟩ := k
  refine ⟨fun x => q x++t x,
    fun x w => join b (V x (w.take (q x).length)) (U x (w.drop (q x).length)),?_,?_,?_⟩
  · intro X E y p;exact (a (x:=y) p).append (d (x:=y) p)
  · intro X E y w f z l
    have n := (a (x:=y) f).length
    have m := c (a:=y) f (z.take n) (by intro x; simp [l])
    have v := e (a:=y) f (z.drop n) (by intro x; simp [l])
    cases b
    · exact m.or v
    exact m.and v
  intro x;rw [combine,r,g]

theorem Q.and (h : Q s p₁) (k : Q s p₂) : Q s (fun x => p₁ x && p₂ x) := h.pair k true

theorem Q.or (h : Q s p₁) (k : Q s p₂) : Q s (fun x => p₁ x || p₂ x) := h.pair k false

theorem flip_fast {w : X → Word} (q : Calc G w) : Calc G (fun x => (w x).map (!·)) := by
  apply Calc.ext (q.length.eq (by simp))
  intro Y H r j e h a
  apply ((q.lift e).get a false).not.eq
  intro y
  have l : j y < (w (r y)).length := by simpa using h y
  simp [List.getElem?_eq_getElem l]

theorem Q.not (h : Q s p) : Q s (fun x => !p x) := by
  obtain ⟨q,V,g,k,c⟩ := h
  refine ⟨fun x => (q x).map (!·),fun x w => !V x w,?_,?_,fun x => by rw [dual,c]⟩
  · intro X E y h;exact flip_fast (g (x:=y) h)
  intro X E y w h u l
  exact (k (a:=y) h u (by simpa using l)).not

theorem Q.ite (h : Q s p) (q : Q s p₁) (r : Q s p₂) :
    Q s (fun x => if p x then p₁ x else p₂ x) :=
  ((h.and q).or (h.not.and r)).eq (by intro x;cases p x <;> simp)

theorem Q.normalize (h : Q s p) :
    ∃ (n : Nat → Nat) (V : A → Word → Bool), Poly n ∧
      Matrix s (fun x => alt (n (s x).length)) V ∧
      ∀ x, play (alt (n (s x).length)) (V x) = p x := by
  obtain ⟨q,V,d,k,v⟩ := h
  obtain ⟨n,b,l⟩ := Fast.small d
  refine ⟨n,fun x w => V x (project (q x) w),b,?_,?_⟩
  · intro X E a w f g _
    exact k (a:=a) f (calc_project (d (x:=a) f) g) (by intro x;simp)
  intro x; rw [play_alt (l x),v]

end Uniform.Game
