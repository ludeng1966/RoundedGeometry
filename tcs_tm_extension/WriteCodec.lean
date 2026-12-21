import WriteNumbers

/-! These writers target the released binary codec itself. No change
of stream representation or external encoder is used. -/
namespace Uniform.Game.Access
open Wiring Wiring.Frame Pillar Unified.Rails.Endpoint
variable {X Y : Type} {E : Env X} {G : Env Y} {r : Y → X}
variable {F : X → Wiring.Formula} {j c i : X → Nat} {k x z : X → Int}
variable {u v : X → Word} {a b : X → Bool} {L : X → Interval}
variable {φ : X → Rank.Format} {d : X → Rat} {t : X → RN.VecD Rat 3}

theorem low_bits (k n : Nat) : Bits.lowBits k n=digits k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [Bits.lowBits,digits,ih]

theorem putNat (n : Binary E j) : Calc E (fun x => Bits.binary.put (j x)) := by
  apply (n.log.succ.header.append n.write).eq
  intro x;simp only [Bits.binary,Bits.unary,low_bits];rfl

theorem putInt (h : Signed E k) : Calc E (fun x => numberCode.put (k x)) :=
  (h.lt (.const 0)).cons (putNat h.abs)

theorem putExp (h : Signed E k) (n : Num E (fun x => (k x).natAbs)) :
    Calc E (fun x => (Bits.signed Bits.unary).put (k x)) :=
  (h.lt (.const 0)).cons n.header

theorem putRat (r : Ratio E d) : Calc E (fun x => Bits.rational.put (d x)) :=
  (putInt r.1).append (putNat r.2)

theorem putPoint (p : Reader.Coord E t) :
    Calc E (fun x => pointCode.put (pointData (t x))) :=
  (putRat (p 0)).append ((putRat (p 1)).append (putRat (p 2)))

theorem putHeader (h : Floating E φ) :
    Calc E (fun x => headerCode.put (formatData (φ x))) :=
  h.prec.header.append ((putExp h.lo h.lower).append (putExp h.hi h.upper))

theorem putRow {y q : X → Int} (a : Signed E k) (b : Signed E x) (c : Signed E y)
    (d : Signed E q) :
    Calc E (fun i => rowCode.put (k i,x i,y i,q i)) :=
  (putInt a).append ((putInt b).append ((putInt c).append (putInt d)))

def Segment (E : Env X) (L : X → Interval) :=
  Signed E (fun x => (L x).lo) ∧ Signed E (fun x => (L x).hi)

theorem Segment.lift (p : Segment E L) (e : Ext E G r) : Segment G (fun y => L (r y)) :=
  ⟨p.1.lift e,p.2.lift e⟩

theorem band (p : Access E F) (u : Signed E k) (v : Signed E z) :
    Segment E (fun x => bandZ (F x) 0 (k x) (z x)) :=
  ⟨p.zBand (u.add (.const 0)),p.zBand (v.add (.const 0))⟩

theorem record {w : X → Wiring.Frame.Word} (p : Access E F)
    (a : Segment E (fun x => (w x).horiz)) (b : Segment E (fun x => (w x).vert)) :
    Calc E (fun x => true :: rowCode.put (rowData (F x) (w x))) :=
  (putRow (p.rank_fast a.1) (p.rank_fast a.2) (p.rank_fast b.1) (p.rank_fast b.2)).push true

theorem single {L' : X → Interval} (p : Access E F) (a : Segment E L) (b : Segment E L') :
    Calc E (fun x => Writer.blockBits (F x) [⟨L x,L' x⟩]) :=
  (p.record (w:=fun x => ⟨L x,L' x⟩) a b).eq (by intro;simp [Writer.blockBits])

end Uniform.Game.Access
