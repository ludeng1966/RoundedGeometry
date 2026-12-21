import WriteLevels

/-! Boundary links and local padding. Clause post rules include
the original seam parity and first-clause exception. -/
namespace Uniform.Game.Access
open Wiring Wiring.Frame Pillar Unified.Rails.Endpoint
variable {X Y : Type} {E : Env X} {G : Env Y} {r : Y → X}
variable {F : X → Wiring.Formula} {j c i : X → Nat} {k x z : X → Int}
variable {u v : X → Word} {a b : X → Bool} {L : X → Interval}

theorem seam_fast (p : Access E F) (n : Num E c) (b : Bool) :
    Bit E (fun x => seam (F x) (c x) b) :=
  (n.succ.lt p.rows).and ((Bit.const b).beq ((n.mod (.const 2) (by intro;decide)).same (.const 0)))

theorem post (p : Access E F) (n : Num E c) (b : Bool) (v : Signed E k) :
    Calc E (fun x => Writer.ruleBits (F x) (.pad (.clause (c x) b) (k x))) := by
  apply enabled (R:=fun x => .pad (.clause (c x) b) (k x)) (F:=F)
  · let y := offset n
    have d := ((n.zeroTest.and (.const (!b))).and ((Signed.const (-7)).le v)).and (v.le (.const 0))
    have e := (v.same (y.sub (.const 7))).and (p.seam_fast n b)
    apply ((n.lt p.rows).and ((v.same (y.sub (.const 1))).or
      ((v.same (y.sub (.const 3))).or ((v.same (y.sub (.const 5))).or (e.or d))))).iff
    intro x;simp [Issued,Pad,and_assoc]
  apply p.single (L:=fun x => postX (F x) (.clause (c x) b)) _ (p.band v v)
  cases b
  · exact ⟨p.station (.const 0),p.near⟩
  exact ⟨p.far,p.farEnd_fast⟩

theorem back (p : Access E F) (v : Signed E k) :
    Calc E (fun x => Writer.ruleBits (F x) (.pad .back (k x))) := by
  apply enabled (R:=fun x => .pad .back (k x)) (F:=F)
  · exact ((p.floor.lt v).and (v.lt p.ceiling)).iff (by intro;simp [Issued,Pad])
  exact p.single (L:=fun x => postX (F x) .back) ⟨p.retLo,p.retHi⟩ (p.band v v)

theorem upper (p : Access E F) :
    Calc E (fun x => Writer.ruleBits (F x) (.edge .top)) := by
  apply enabled (R:=fun _ => .edge .top) (F:=F)
  · exact (Bit.const true).iff (by intro;simp [Issued,ValidBridge])
  exact p.piece_zero (L:=fun x => edgeX (F x) .top) ⟨p.station (.const 0),p.retHi⟩
    (p.band p.ceiling p.ceiling)

theorem lower (p : Access E F) :
    Calc E (fun x => Writer.ruleBits (F x) (.edge .bottom)) := by
  apply enabled (R:=fun _ => .edge .bottom) (F:=F)
  · exact (Bit.const true).iff (by intro;simp [Issued,ValidBridge])
  exact p.piece_zero (L:=fun x => edgeX (F x) .bottom) ⟨p.station (.const 0),p.retHi⟩
    (p.band p.floor p.floor)

theorem fill (_p : Access E F) :
    Calc E (fun x => Writer.ruleBits (F x) .fill) := by
  exact (Calc.nil _).eq (by intro;simp [Writer.ruleBits,Issued])

theorem gateOut (p : Access E F) : Signed E (fun x => gateX (F x)) :=
  (p.block_fast (power p.depth)).neg.sub
    ((((Signed.const 2).mul p.tick).sub (.const 1)).sub (p.mult_fast (power p.depth)))

theorem lead_fast (p : Access E F) (b : Bool) :
    Calc E (fun x => true::rowCode.put (rowData (F x) (lead (F x) b))) :=
  p.record (w:=fun x => lead (F x) b) ⟨p.gateOut,p.station p.depth⟩
    (p.band (p.portLo p.depth (port b)) (p.portHi p.depth (port b)))

theorem shaft_fast (p : Access E F) :
    Calc E (fun x => true::rowCode.put (rowData (F x) (shaft (F x)))) :=
  p.record (w:=fun x => shaft (F x)) ⟨p.gateOut,p.gateOut⟩
    (p.band (.const 0) p.ceiling)

theorem preamble (p : Access E F) :
    Calc E (fun x => Writer.preamble (F x)) := by
  apply (((putHeader p.header).append p.newData).append
    ((p.lead_fast false).append ((p.lead_fast true).append p.shaft_fast))).eq
  intro x;simp [Writer.preamble,Writer.blockBits]

end Uniform.Game.Access
