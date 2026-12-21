import WritePositions

/-! Guard intervals after deleting the one or two marked ranks.
Outputs have variable length and preserve the original order. -/
namespace Uniform.Game.Access
open Wiring Wiring.Frame Pillar Unified.Rails.Endpoint
variable {X Y : Type} {E : Env X} {G : Env Y} {r : Y → X}
variable {F : X → Wiring.Formula} {j c i : X → Nat} {k x z : X → Int}
variable {u v : X → Word} {a b : X → Bool} {L : X → Interval}
variable {M : X → Interval} {ys : X → List Int}

def pieces (f : Wiring.Formula) (L M : Interval) (ys : List Int) :=
  Writer.blockBits f ((splitAtMarks L ys).map fun J => ⟨J,M⟩)

theorem pieces_cons (f : Wiring.Formula) (L M : Interval) (y : Int) (ys : List Int) :
    pieces f L M (y::ys) =
      if y<L.lo ∨ L.hi<y then pieces f L M ys else
      (if L.lo<y then pieces f ⟨L.lo,y-1⟩ M ys else []) ++
      (if y<L.hi then pieces f ⟨y+1,L.hi⟩ M ys else []) := by
  by_cases a : y<L.lo ∨ L.hi<y
  · simp [pieces,splitAtMarks,cut,a]
  by_cases b : L.lo<y <;> by_cases c : y<L.hi <;>
    simp [pieces,splitAtMarks,cut,a,b,c,Writer.blockBits]

theorem more_pieces (h : Segment E L) (m : Signed E k)
    (t : ∀ {U : X → Interval}, Segment E U →
      Calc E (fun x => pieces (F x) (U x) (M x) (ys x))) :
    Calc E (fun x => pieces (F x) (L x) (M x) (k x::ys x)) := by
  let U := fun x => Interval.mk (L x).lo (k x-1)
  let V := fun x => Interval.mk (k x+1) (L x).hi
  have a := t (U:=U) ⟨h.1,m.sub (.const 1)⟩
  have b := t (U:=V) ⟨m.add (.const 1),h.2⟩
  apply (((m.lt h.1).or (h.2.lt m)).ite (t h)
    (((h.1.lt m).ite a (.nil _)).append ((m.lt h.2).ite b (.nil _)))).eq
  intro x;rw [pieces_cons];simp [U,V]

theorem piece_zero (p : Access E F) (h : Segment E L) (s : Segment E M) :
    Calc E (fun x => pieces (F x) (L x) (M x) []) := p.single h s

theorem piece_one (p : Access E F) (h : Segment E L) (s : Segment E M) (v : Signed E k) :
    Calc E (fun x => pieces (F x) (L x) (M x) [k x]) :=
  more_pieces (ys:=fun _ => []) h v (fun u => p.piece_zero u s)

theorem piece_two (p : Access E F) (h : Segment E L) (s : Segment E M)
    (a : Signed E k) (b : Signed E z) :
    Calc E (fun x => pieces (F x) (L x) (M x) [k x,z x]) :=
  more_pieces (ys:=fun x => [z x]) h a (fun u => p.piece_one u s b)

theorem mark_fast {t : X → Wiring.Test} (p : Access E F)
    (n : Num E (fun x => periodExp (t x))) (a : Bit E (fun x => sense (t x))) :
    Signed E (fun x => mark (F x) (t x)) :=
  (p.block_fast n.pred).neg.sub
    ((((Signed.const 2).mul p.tick).sub (p.mult_fast n)).sub
      (a.signed (.const 1) (.const 0)))

theorem varMark (p : Access E F) (n : Num E j) (g : Bit E a) :
    Signed E (fun x => mark (F x) (.variableBit (j x) (a x))) :=
  p.mark_fast (t:=fun x => .variableBit (j x) (a x)) (power n.succ) g

theorem filterMark (p : Access E F) (n : Num E j) (b : Bool) :
    Signed E (fun x => mark (F x) (.filterBit (j x) b)) :=
  p.mark_fast (t:=fun x => .filterBit (j x) b) (power n).succ (.const b)

end Uniform.Game.Access
