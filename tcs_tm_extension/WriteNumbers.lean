import StarMembership

/-! Bit-computable arithmetic for the two geometric output maps.
The number of quantifiers and clauses is unary, but scales are binary. -/
namespace Uniform.Game.Access
open Wiring Wiring.Frame Pillar Unified.Rails.Endpoint
variable {X Y : Type} {E : Env X} {G : Env Y} {r : Y → X}
variable {F : X → Wiring.Formula} {j c i : X → Nat} {k x z : X → Int}
variable {u v : X → Word} {a b : X → Bool} {L : X → Interval}

theorem ceiling (p : Access E F) : Signed E (fun x => H (F x)) :=
  (Signed.const 16).mul (p.depth.binary.cast.add (.const 2))

theorem floor (p : Access E F) : Signed E (fun x => bottom (F x)) :=
  ((Signed.const (-8)).mul p.rows.binary.cast).sub (.const 6)

theorem level (p : Access E F) (n : Num E j) : Signed E (fun x => t (F x) (j x)) :=
  (Signed.const 8).mul ((p.depth.binary.cast.add (.const 2)).sub n.binary.cast)

theorem offset (n : Num E c) : Signed E (fun x => row (c x)) :=
  (Signed.const (-8)).sub ((Signed.const 8).mul n.binary.cast)

theorem power (n : Num E j) : Num E (fun x => exponent (j x)) :=
  (Num.const 4).add ((Num.const 3).mul n)

theorem scale_fast (n : Num E j) : Signed E (fun x => scale (j x)) := by
  apply ((Signed.const 16).mul (((Num.const 3).mul n).powInt)).eq
  intro x;rw [Int.pow_mul];rfl

theorem precision (p : Access E F) : Num E (fun x => prec (F x)) := by
  have s := (p.ceiling.add ((Signed.const 8).mul p.rows.binary.cast)).add (.const 40)
  have t := (((Signed.const 2).mul s).add (.const 8)).add (.const 1)
  exact ((power p.depth).add t.toNat.log.succ).add (.const 16)

theorem tick (p : Access E F) : Signed E (fun x => ticks (F x)) := p.precision.powInt

theorem base (p : Access E F) : Num E (fun x => baseExp (F x)) :=
  p.precision.add (.const 10)

theorem block_fast (p : Access E F) (n : Num E j) :
    Signed E (fun x => block (F x) (j x)) := n.binary.cast.mul p.tick

theorem mult_fast (p : Access E F) (n : Num E j) :
    Signed E (fun x => mult (F x) (j x)) := (p.precision.sub n).powInt

theorem rank_fast (p : Access E F) (c : Signed E k) :
    Signed E (fun x => rank (F x) (k x)) := c.sub (p.block_fast p.base)

theorem anchor (p : Access E F) (c : Signed E k) :
    Signed E (fun x => anchorRank (F x) (k x)) :=
  ((p.block_fast p.base).add p.tick).add c

theorem header (p : Access E F) : Floating E (fun x => Fmt (F x)) := by
  have u := p.precision.succ
  have h := (power p.depth).add (.const 3)
  have v := (h.add u).binary.cast
  refine ⟨u,p.base.binary.cast.neg.add u.binary.cast,v.eq ?_,(Num.const 9).eq ?_,(h.add u).eq ?_⟩
  all_goals simp only [Fmt,shifted,format,shiftBy,baseExp,Int.natCast_add] <;> intro <;> omega

theorem width_fast (p : Access E F) : Num E (fun x => width (F x)) :=
  (Num.const 3).mul p.header.prec

theorem stationBase (p : Access E F) : Signed E (fun x => stationM (F x)) :=
  (((Signed.const 3).mul p.tick).div (.const 2)).sub (.const 1)

theorem station (p : Access E F) (n : Num E j) :
    Signed E (fun x => stationOut (F x) (j x)) :=
  (p.block_fast (power n)).neg.sub p.stationBase

theorem far (p : Access E F) : Signed E (fun x => farL (F x)) :=
  (p.block_fast (power p.depth)).neg.sub ((Signed.const 2).mul p.tick)

theorem farEnd_fast (p : Access E F) : Signed E (fun x => farEnd (F x)) :=
  (p.block_fast (power p.depth)).neg.sub (((Signed.const 7).mul p.tick).div (.const 4))

theorem near (p : Access E F) : Signed E (fun x => nearEnd (F x)) :=
  (p.block_fast (.const 4)).neg.sub (((Signed.const 5).mul p.tick).div (.const 4))

theorem retLo (p : Access E F) : Signed E (fun x => retBegin (F x)) :=
  (p.block_fast (.const 3)).neg.sub p.tick

theorem retHi (p : Access E F) : Signed E (fun x => retEnd (F x)) :=
  (p.block_fast (.const 2)).neg.sub (((Signed.const 7).mul p.tick).div (.const 4))

theorem xmax (p : Access E F) : Signed E (fun x => xHi (F x)) :=
  (p.block_fast (.const 2)).neg.sub (((Signed.const 3).mul p.tick).div (.const 2))

theorem zIn (p : Access E F) (s : Signed E z) : Signed E (fun x => zInput (F x) (z x)) :=
  (p.block_fast (.const 2)).neg.sub ((((Signed.const 9).mul p.tick).div (.const 8)).sub s)

theorem zBand (p : Access E F) (s : Signed E z) : Signed E (fun x => zOut (F x) (z x)) :=
  (p.block_fast (.const 1)).neg.sub
    (((((Signed.const 7).mul p.tick).div (.const 4)).sub ((Signed.const 2).mul s)).sub (.const 1))

end Uniform.Game.Access
