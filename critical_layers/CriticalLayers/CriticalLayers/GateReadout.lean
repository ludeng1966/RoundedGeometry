import CriticalLayers.Translation

/-! An output witness vector for all non-anchor gates at once.
An interior control has two physical test words. Only the word
matching its input phase can pass. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
variable {V J : Type} {n m : Nat} [DecidableEq V] [DecidableEq J]
variable {L : Layout V J n m} {G : Net V J} {i j k : V} {e : J}
variable {x y z : VecD K (n+m+1)} {r t u : K}

def freePort (inside : Bool) := if inside then freeX else freeY
def testPort (inside bit : Bool) :=
  if inside then (if bit then evenW else oddW) else (if bit then plusY else minusY)

def AuxRead (inside phase : Bool) (y : K) (j : Int) :=
  (freePort inside).Has j ∧ ∀ bit, (testPort inside bit).Has j ↔
    (inside = true → phase = bit) ∧ Window inside bit 0 y

theorem port_read {b q : Bool} {z : K} (l : baseLo K b ≤ z) (h : z ≤ baseHi K b) :
    ∃ i j, R32 (originY K b q + z) i ∧ Sum32 K i j ∧ AuxRead b q z j := by
  cases b with
  | false =>
    obtain ⟨i,j,a,v,f,p,m⟩ := vertical l h
    refine ⟨i,j,a,v,f,?_⟩
    intro bit
    change 0 ≤ z at l
    cases bit <;> simp only [testPort,Window,gateLo,gateHi,ite_true,Bool.false_eq_true,ite_false]
      <;> grind
  | true =>
    change -8 ≤ z at l
    change z ≤ 8 at h
    cases q with
    | true =>
      obtain ⟨i,j,a,v,f,_,_,p,m⟩ := horizontal l (by grind : z ≤ 28)
      refine ⟨i,j,a,v,f,?_⟩
      intro bit
      cases bit <;> simp only [testPort,Window,gateLo,gateHi,ite_true,Bool.false_eq_true,ite_false]
        <;> grind
    | false =>
      obtain ⟨i,j,a,v,f,_,_,p,m⟩ := horizontal (by grind : -8 ≤ z+20) (by grind)
      rw [show 50331648+(z+20) = originY K true false + z by
        simp only [originY,ite_true,Bool.false_eq_true,ite_false]; grind] at a
      refine ⟨i,j,a,v,f,?_⟩
      intro bit
      cases bit <;> simp only [testPort,Window,gateLo,gateHi,ite_true,Bool.false_eq_true,ite_false]
        <;> grind

structure Readout (L : Layout V J n m) (G : Net V J) (x : VecD K (n+m+1))
    (v o : VecD Int (n+m+1)) : Prop where
  inputs : ∀ k, R32 (absolute L G x k) (v k)
  anchor : v 0 = anchorRank
  xs : ∀ i, Sum32 K (v (L.X i)) (o (L.X i)) ∧ XResult (x (L.X i)) (o (L.X i))
  ys : ∀ j, Sum32 K (v (L.Y j)) (o (L.Y j)) ∧
    AuxRead G.inside (G.phase j) (x (L.Y j)) (o (L.Y j))

theorem readout_exists (box : InBox L G.inside 0 x) :
    ∃ v o, Readout L G x v o := by
  have ax (i : V) := horizontal (by have := box.2.1 i; grind : -8 ≤ x (L.X i)) (by
    have := box.2.1 i; grind)
  have ay (e : J) := port_read (q:=G.phase e)
    (by have := box.2.2 e; grind : baseLo K G.inside ≤ x (L.Y e)) (by have := box.2.2 e; grind)
  let vx := fun i => Classical.choose (ax i)
  let vy := fun e => Classical.choose (ay e)
  let ox := fun i => Classical.choose (Classical.choose_spec (ax i))
  let oy := fun e => Classical.choose (Classical.choose_spec (ay e))
  have hx (i) := Classical.choose_spec (Classical.choose_spec (ax i))
  have hy (e) := Classical.choose_spec (Classical.choose_spec (ay e))
  refine ⟨L.pack anchorRank vx vy,L.pack 0 ox oy,?_,rfl,?_,?_⟩
  · refine L.coords ?_ ?_ ?_
    · simp only [absolute,origin,Layout.at_anchor]
      exact anchor_rounds (by have := box.1; grind) (by have := box.1; grind)
    · intro i
      simp only [absolute,origin,Layout.at_x]
      exact (hx i).1
    intro e
    simp only [absolute,origin,Layout.at_y]
    exact (hy e).1
  · intro i; simp only [Layout.at_x]; exact (hx i).2
  intro e; simp only [Layout.at_y]; exact (hy e).2

def mkGate {s : Nat} (k : Fin (s+1)) (I : Band) : Gate (s+1) :=
  ⟨0,k,binary32,I.lo,I.hi⟩

def centres (K : Type) [Field K] {s : Nat} (v : VecD Int s) :=
  Gate.centres K (fun _ => binary32) v

theorem pass_iff {v : VecD Int (n+m+1)} {k : Fin (n+m+1)} {j : Int}
    (a : v 0 = anchorRank) (s : Sum32 K (v k) j) (I : Band) :
    (mkGate k I).Pass (centres K v) ↔ I.Has j := by
  change (∃ w, R32 (centre32 K (v 0) + centre32 K (v k)) w ∧ I.Has w) ↔ _
  rw [a]
  constructor
  · rintro ⟨w,h,u⟩
    rwa [← round_unique h s]
  exact fun m => ⟨j,s,m⟩

end Station
end CriticalLayers
