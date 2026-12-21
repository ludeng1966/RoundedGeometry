import WriteCodec

/-! Old and bypass box data. Every rank used for the preamble is
proved finite before its exact rational value is calculated. -/
namespace Uniform.Game.Access
open Wiring Wiring.Frame Pillar Unified.Rails.Endpoint
variable {X Y : Type} {E : Env X} {G : Env Y} {r : Y → X}
variable {F : X → Wiring.Formula} {j c i : X → Nat} {k x z : X → Int}
variable {u v : X → Word} {a b : X → Bool} {L : X → Interval}
open Unified.Rails

theorem amount_fast (p : Access E F) (a : Signed E k)
    (h : ∀ x, FiniteRank (format (F x)) (k x)) :
    Ratio E (fun x => amount (F x) (k x)) := by
  apply p.header.value a
  intro x;rw [Fmt,shifted_limit]
  have z := h x;unfold FiniteRank at z;omega

theorem positionsAt {s : X → Site} (p : Access E F) (a : Signed E (fun x => (s x).k))
    (b : Signed E (fun x => (s x).x)) (c : Signed E (fun x => (s x).z)) :
    ∀ i, Signed E (fun x => coords (F x) (s x) i) :=
  each (P:=fun i => Signed E (fun x => coords (F x) (s x) i))
    (p.anchor a) (p.rank_fast b) (p.rank_fast (p.zIn c))

theorem lowerBox (p : Access E F) :
    Reader.Coord E (fun x => (Classify.old (F x)).body.lo) := by
  intro i
  apply p.amount_fast _ (fun x => (end_rank (F x) i).1)
  exact p.positionsAt (s:=fun x => ⟨scale (F x).n/2,farL (F x),-ticks (F x)/16⟩)
    ((scale_fast p.depth).div (.const 2)) p.far (p.tick.neg.div (.const 16)) i

theorem upperBox (p : Access E F) :
    Reader.Coord E (fun x => (Classify.old (F x)).body.hi) := by
  intro i
  apply p.amount_fast _ (fun x => (end_rank (F x) i).2)
  exact p.positionsAt (s:=fun x => ⟨3*scale (F x).n/2-1,xHi (F x),ticks (F x)/16⟩)
    ((((Signed.const 3).mul (scale_fast p.depth)).div (.const 2)).sub (.const 1))
    p.xmax (p.tick.div (.const 16)) i

theorem oldCoord (p : Access E F) (b : Bool) :
    Reader.Coord E (fun x => probe (F x) (shiftBy (F x)) (tip (F x) b)) := by
  have a := ((scale_fast p.depth).div (.const 2)).add (.const 2)
  have r := (p.block_fast (power p.depth)).neg.sub
    ((p.stationBase.add (p.mult_fast (power p.depth))).add (.const 1))
  have y := (a.sub (.const 2)).div (.const 4)
  intro i
  apply p.amount_fast (k:=fun x => coords (F x) (tip (F x) b) i)
  · apply p.positionsAt (s:=fun x => tip (F x) b)
    · cases b <;> exact a
    · cases b <;> exact r
    cases b
    · exact (Signed.const 3).sub y
    exact (p.ceiling.sub (.const 3)).sub y
  intro x
  have m := probe_strict (F x) (tip (F x) b) (by cases b <;> simp [tip]) i
  exact inner_rank _ i (Int.le_of_lt m.1) (Int.le_of_lt m.2)

theorem pin (p : Access E F) :
    Ratio E (fun x => amount (F x) (anchorRank (F x) (pinK (F x)))) :=
  p.amount_fast (p.anchor (((scale_fast p.depth).div (.const 2)).sub (.const 1)))
    (fun _ => halo_finite (halo_start _).2)

theorem clip (p : Access E F) : Reader.Coord E (fun x => (instance3 (F x)).lo) := by
  have y := p.amount_fast (p.rank_fast (p.far.add (.const 1)))
    (fun x => inner_rank (F x) 1 (Int.le_of_lt (left_inside _).1) (Int.le_of_lt (left_inside _).2))
  exact each (P:=fun i => Ratio E (fun x => (instance3 (F x)).lo i))
    (p.pin.sub (.const 1)) y (p.lowerBox 2)

theorem fixedPoint (p : Access E F) (b : Bool) :
    Reader.Coord E (fun x => fixed (F x) b) := by
  apply each (P:=fun i => Ratio E (fun x => fixed (F x) b i)) p.pin
  · cases b
    · exact p.oldCoord false 1
    exact p.oldCoord true 1
  exact p.oldCoord b 2

theorem oldData (p : Access E F) :
    Calc E (fun x => positionsCode.put (Classify.oldPos (F x))) :=
  ((putPoint p.lowerBox).append (putPoint p.upperBox)).append
    ((putPoint (p.oldCoord false)).append (putPoint (p.oldCoord true)))

theorem newData (p : Access E F) :
    Calc E (fun x => positionsCode.put (positions (F x))) :=
  ((putPoint p.clip).append (putPoint p.upperBox)).append
    ((putPoint (p.fixedPoint false)).append (putPoint (p.fixedPoint true)))

end Uniform.Game.Access
