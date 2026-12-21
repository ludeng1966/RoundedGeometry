import ReviewProofs

/-! Independently executable examples for the return-stack compiler,
the actual cutoff and output interfaces, and the structural labels. -/
namespace RailChecks
open Uniform Uniform.Return Uniform.Rail Uniform.Rail.Engine
open Unified.Rails.Endpoint Wiring.Phase.Guards Wiring.Phase.Guards.Front

def words (n : Nat) := (List.range n).flatMap (fun k => (List.range (2^k)).map (digits k))

def agrees (c : Code) (s v : Bank) (n : Nat) :=
  let p := c.machine
  let P := TM.compile p
  let a := TM.table 8 [] (Uniform.step p) n (TM.lay 8 (0,s))
  let t := TM.table 8 (TM.Tape.start []) (TM.step P) (2*n)
    (TM.lay 8 (0,fun i => TM.Tape.start (s i)))
  let goal := (List.range 8).map v
  a.1 == p.length && t.1 == P.length && a.2 == goal && t.2.map TM.Tape.output == goal

def returned := (words 5).all fun f => (words 4).all fun l =>
  let w := f++l
  let q := l.reverse
  let u := f.reverse
  let a := invoke u f
  let b := done u
  agrees dispatch (ready w q l a) (fresh w u (bury f l)) (price q a) &&
    agrees dispatch (ready w q (bury f l) b) (fresh w (f++u) l) (price q b+5*f.length) &&
    agrees dispatch (ready w q [] b) (ended w u) (price q b)

-- This tiny recursive program accumulates the complemented input
-- bits on the physical stack. A leading false marks continuation data.
def descendOne : Code :=
  .cond (high 5) (push 4 false) (push 4 true) ;;
    push 4 false ;; pop 5 ;; push 5 true ;; push 6 true
def invert : Code := runCode
  (.cond (more 2)
    (.cond (high 2)
      (copy 2 5 7 ;; pop 5 ;; .cond (more 5) descendOne (push 6 false))
      (copy 2 5 7 ;; pop 5 ;; push 6 false))
    (copy 0 5 7 ;; push 5 true ;; push 4 false ;; push 6 true))
def recursiveRuns := (words 6).all fun w =>
  agrees invert (inputs w []) (ended w (w.map (!·))) (60*(w.length+2)^2)

def formats := (words 6).all fun x => (words 6).all fun y =>
  unpack (TM.wrap x y) == (x,y) &&
    decode (Border.output (val x,y.headD false)) == some (val x,y.headD false)

def partitionTests := (List.range 20).all fun n => (List.range 12).all fun k =>
  (List.range 8).all fun a =>
    let label := fun i : Nat => i/(a+1) + i/19
    let view := fun r : Input.Run => (r.start,r.seams,r.next)
    (walk label (cursor a n) k).2.map view == (Input.partitionBy label k a n).map view

def origin : Point := (0,0,0)
def hi : Point := (1/16,5/16,5/16)
def point := fieldCode.put ((3,0,3),((origin,origin),(origin,origin)),[(0,0,0,0)])
def empty := fieldCode.put ((3,0,3),((origin,hi),(origin,origin)),[])
def corner := fieldCode.put ((3,0,3),(((-1/16,-1/16,-1/16),hi),
  (origin,(0,1/4,1/4))),[(0,0,0,0),(1,1,1,1)])
def bad := fieldCode.put ((3,0,3),((origin,origin),(origin,origin)),[(1,0,0,0)])

def active (p : Nat) (n : Rat) :=
  let b := (2:Int)^(p-1)
  let a := 4*b+b/2
  let c := 6*b+b/2
  let x : Point := (0,8,32)
  let y : Point := (n,15,60)
  fieldCode.put ((p,0,12),((x,y),(x,y)),[(a,a,c,c)])

def replies (w : Word) :=
  let r := both w
  (observe r false,observe r true)

def geometry :=
  let small := [point,empty,corner,[],bad].map replies
  small == [(some (1,true),some (0,false)),(some (0,false),some (0,false)),
    (some (1,true),some (2,false)),(none,none),(none,none)] &&
    limited 0 point == both point && limited 0 bad == failure && limited 0 [] == failure

def cutoff :=
  let x := active 32 1
  let g := read x
  valid x && H g == 2^31 && Cost.spans g == 3 && Cost.depth g == 2 &&
  Cost.volume g == 470400 && decide (work x ≤ 571 * Cost.volume g) &&
    !(meets 1 x) && meets 2 x && !(enough (fun _ => 470399) x) &&
    enough (fun _ => 470400) x && limited 1 x == failure &&
    affordable (fun _ => 470399) x == failure &&
    !(meets 0 (active 5 1)) && meets 1 (active 5 1)

def starts :=
  let u := active 32 1
  (boot []).call == false && (boot bad).target == [false] &&
    (boot point).target == callOn Engine.scan 0 1 &&
    (boot corner).target == callOn Engine.scan 0 1 &&
    (boot u).target == group segment ((extract (read u)).runs (H (read u)))

def large :=
  let u := active 32 1
  let v := read u
  (H v,Cost.spans v,Cost.depth v,Cost.volume v,work u)

#eval (returned,recursiveRuns,formats,partitionTests,geometry,cutoff,starts)
#eval large
#print axioms Uniform.TM.theorem_3_2
#print axioms Uniform.TM.phase_fixed
#print axioms Uniform.Rail.Engine.log_time
#print axioms Uniform.Rail.Engine.affordable_time
#print axioms Uniform.Rail.Engine.both_nodes
end RailChecks
