import Unified.PromiseRationals

/-! Every position parsed from an arbitrary input has a small
representation, even if a nonminimal binary length was supplied. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Upper

open Wiring
attribute [local instance] Semiring.natCast Ring.intCast
variable {n m : Nat} {q r : Rat} {a b : Int}

open Bits

variable {s u : Stream} {α β : Type} {A : Codec α} {B : Codec β}

def Bounds (D : Codec α) (n : Nat) (P : α → Prop) :=
  ∀ {s t : Stream} {x}, s.length ≤ n → D.get s = some (x,t) → t.length ≤ s.length ∧ P x

theorem Bounds.pair {P : α → Prop} {Q : β → Prop}
    (a : Bounds A n P) (b : Bounds B n Q) :
    Bounds (Bits.pair A B) n (fun v => P v.1 ∧ Q v.2) := by
  intro s t x l h
  obtain ⟨v,m,w⟩ := pair_split h
  obtain ⟨p,u⟩ := a l m
  obtain ⟨q,y⟩ := b (Nat.le_trans p l) w
  exact ⟨Nat.le_trans q p,u,y⟩

theorem Bounds.transform {P : α → Prop} {Q : β → Prop}
    (a : Bounds A n P) {write : β → α} {read : α → Option β}
    {ok : ∀ x, read (write x) = some x}
    (g : ∀ x y, P x → read x = some y → Q y) :
    Bounds (repack A write read ok) n Q := by
  intro s t y l h
  obtain ⟨⟨v,u⟩,m,r⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨z,x,c⟩ := Option.bind_eq_some_iff.mp r
  change some (z,u) = some (y,t) at c
  cases Option.some.inj c
  exact ⟨(a l m).1,g _ _ (a l m).2 x⟩

theorem decoded_bits {i : Nat} (h : readBits m s = some (i,u)) :
    u.length + m = s.length ∧ i < 2^m := by
  induction m generalizing s i with
  | zero =>
    simp only [readBits,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h; simp
  | succ m ih =>
    cases s with
    | nil => contradiction
    | cons b s =>
      rw [readBits] at h
      obtain ⟨⟨j,t⟩,e,v⟩ := Option.bind_eq_some_iff.mp h
      change some (2*j+(if b then 1 else 0),t) = some (i,u) at v
      cases Option.some.inj v
      have := ih e
      rw [Nat.pow_succ,List.length_cons]; split <;> omega

theorem binary_bound (n : Nat) : Bounds binary n (fun a => a < 2^n) := by
  intro s t i l h
  obtain ⟨⟨w,v⟩,a,b⟩ := Option.bind_eq_some_iff.mp h
  have m := decoded_bits (m:=w) (s:=v) b
  have g := congrArg List.length (unary_prefix a)
  rw [List.length_append,unary_size] at g
  exact ⟨by omega,Nat.lt_of_lt_of_le m.2 (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem flag_bound (n : Nat) : Bounds flag n (fun _ => True) := by
  intro s t v _ e
  cases s with
  | nil => contradiction
  | cons a s =>
    change some (a,s) = some (v,t) at e
    cases Option.some.inj e
    simp

theorem integer_bound (n : Nat) : Bounds (signed binary) n (fun x => x.natAbs < 2^n) := by
  unfold signed
  apply Bounds.transform (Bounds.pair (flag_bound n) (binary_bound n))
  rintro ⟨b,x⟩ y ⟨_,h⟩ m
  cases b <;> simp at m <;> subst y <;> simpa using h

theorem rational_bound (n : Nat) : Bounds rational n (Small n) := by
  unfold rational
  apply Bounds.transform (Bounds.pair (integer_bound n) (binary_bound n))
  rintro ⟨i,d⟩ x ⟨u,v⟩ e
  change (if d=0 then none else some (Rat.divInt i d)) = some x at e
  split at e
  · contradiction
  cases Option.some.inj e
  exact Small.fraction (by omega) (by omega) (by omega)


theorem point_bound (n : Nat) :
    Bounds pointCode n (fun p => ∀ i, Small n (unpackPoint p i)) := by
  intro s t p l h
  obtain ⟨a,b,c,d⟩ := Bounds.pair (rational_bound n)
    (Bounds.pair (rational_bound n) (rational_bound n)) l h
  exact ⟨a,Frame.each (P:=fun i => Small n (unpackPoint p i)) b c d⟩

theorem unary_bound (n : Nat) : Bounds unary n (fun _ => True) := by
  intro s t x _ h
  rw [unary_prefix h,List.length_append]; exact ⟨by omega,trivial⟩

theorem exp_bound (n : Nat) : Bounds (signed unary) n (fun _ => True) := by
  intro s t x _ h
  have := signed_prefix h
  exact ⟨by omega,trivial⟩

def Inputs (I : Instance) (n : Nat) :=
  ∀ i, Small n (I.body.lo i) ∧ Small n (I.body.hi i) ∧ Small n (I.source i) ∧ Small n (I.target i)

theorem input_bound {I : Instance} (h : readBits3 s = some I) : Inputs I s.length := by
  obtain ⟨⟨⟨u,v,ws⟩,t⟩,m,e⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r,base,rest⟩ := pair_split m
  obtain ⟨_,body,_⟩ := pair_split rest
  have top : r.length ≤ s.length :=
    (Bounds.pair (unary_bound s.length) (Bounds.pair (exp_bound _) (exp_bound _))
      (Nat.le_refl _) base).1
  obtain ⟨⟨a,b⟩,c,d⟩ := (Bounds.pair (Bounds.pair (point_bound _) (point_bound _))
    (Bounds.pair (point_bound _) (point_bound _)) top body).2
  cases t with
  | cons => contradiction
  | nil =>
    obtain ⟨F,_,g⟩ := Option.bind_eq_some_iff.mp e
    change some (unpack F v ws) = _ at g
    cases Option.some.inj g
    exact fun i => ⟨a i,b i,c i,d i⟩

end Upper

end Endpoint
end Rails
end Unified
