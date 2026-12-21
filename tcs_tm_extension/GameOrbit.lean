import GameSquare
import Unified.PromiseClock

/-! Finite padded configurations and deterministic reachability.
The transition and output calculations need to be correct only along
actual trajectories. Their total machine extensions are still fast. -/
namespace Uniform
open Counting

theorem Fast.extend {A : Type} {s u : A → Word} (p : Fast s u) :
    ∃ f : Word → Word, Fast id f ∧ ∀ a, f (s a)=u a := by
  obtain ⟨g,t,h,r⟩ := TM.computes_of (Fast.machine p)
  exact ⟨fun w => TM.answer g (t w.length) w [],
    TM.computes_iff.mp ⟨g,t,h,fun _ => rfl⟩,r⟩

theorem Calc.equal {X : Type} {G : Env X} {u v : X → Word}
    (p : Calc G u) (q : Calc G v) : Bit G (fun x => decide (u x=v x)) := by
  apply ((p.length.same q.length).and (p.val.same q.val)).eq
  intro x;apply Bool.eq_iff_iff.mpr;simp
  exact ⟨fun h => digits_unique h.1 h.2,fun h => by simp [h]⟩

end Uniform

namespace Uniform.Game
open Counting
variable {A B C X Y Z : Type} {s : A → Word} {t : B → Word} {G : Env X} {H : Env Y}
variable {p p₁ p₂ : A → Bool} {f g : A → Nat}
variable {u v w : Word} {m n i j k : Nat} {a b : Bool}
variable {q q₁ q₂ : A → Word} {V V₁ V₂ : A → Word → Bool}

open Unified.Rails.Endpoint.Upper

theorem orbit_reach {F : Word → Word} {z : Nat → Word}
    (l : ∀ i, (z i).length=m) (e : ∀ i, F (z i)=z (i+1)) (i d : Nat) (v : Word) :
    reach m d (fun u v => decide (F u=v)) (z i) v=true ↔ z (i+2^d)=v := by
  induction d generalizing i v with
  | zero => simp [reach_zero,e]
  | succ d ih =>
    rw [reach_succ,Nat.pow_succ,Nat.mul_two,← Nat.add_assoc]
    constructor
    · rintro ⟨u,_,a,b⟩
      rw [← (ih i u).mp a] at b
      exact (ih _ _).mp b
    intro a
    exact ⟨_,l _,(ih _ _).mpr rfl,(ih _ _).mpr a⟩

theorem Q.orbit {z : A → Nat → Word} {F : Word → Word} {b : Word → Bool}
    (size : Unary s f) (init : Fast s (fun a => z a 0))
    (step : Fast id F) (bit : Simple id b)
    (len : ∀ a n, (z a n).length=f a) (run : ∀ a n, F (z a n)=z a (n+1))
    (halt : ∀ a, ∃ k, (∀ j, k ≤ j → z a j=z a k) ∧ b (z a k)=p a) :
    Q s p := by
  let edge := fun u v => decide (F u=v)
  let R := fun a w => b w && Game.reach (f a) (f a+1) edge (z a 0) w
  apply Q.witness (R:=R) size
  · intro a
    obtain ⟨k,g,h⟩ := halt a
    have eq : z a (2^(f a+1))=z a k := by
      apply cutoff _ (tapes (f a)) _ (z a) _ _ ⟨k,g⟩
      · rw [← tape_count];omega
      · exact fun j => tape_mem (Nat.le_of_eq (len a j))
      intro i j e;rw [← run,← run,e]
    have r (w : Word) : R a w=true ↔ b w=true ∧ z a k=w := by
      simp only [R,Bool.and_eq_true,edge,orbit_reach (len a) (run a),Nat.zero_add,eq]
    constructor
    · intro x;exact ⟨_,len a k,(r _).mpr ⟨h.trans x,rfl⟩⟩
    rintro ⟨w,_,x⟩
    have t := (r w).mp x
    rw [← h,t.2,t.1]
  intro B t r w g u _
  apply Q.and
  · apply Q.base; intro X E x h;exact bit (a:=fun y => w (x y)) (u (x:=x) h)
  apply Q.reach (f:=fun a => f (r a)) (g:=fun a => f (r a)+1) (u:=fun a => z (r a) 0)
    (v:=w) (edge:=fun _ => edge)
  · intro X E x h;exact size.bind (a:=fun y => r (x y)) (g (x:=x) h)
  · intro X E x h;exact (size.bind (a:=fun y => r (x y)) (g (x:=x) h)).succ
  · exact Fast.comp (g:=r) @init @g
  · exact @u
  intro C o e x y _ a c
  apply Q.base
  intro X E i h
  exact (step (x:=fun j => x (i j)) (a (x:=i) h)).equal (c (x:=i) h)

end Uniform.Game
