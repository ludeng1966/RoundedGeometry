import ReviewProofs

/-! Run the finite-table simulator on a recursive machine that emits
its command tape at every visit. Separately, run the proved command
interpreter on guarded words and compare the full output bit for bit. -/
namespace WriterChecks
open Uniform Uniform.Return Uniform.Rail Uniform.Rail.Engine
open Wiring.Phase.Guards Wiring.Phase.Guards.Front Wiring.Phase.Slices
open Unified.Rails.Endpoint

def words (n : Nat) := (List.range n).flatMap (fun k => (List.range (2^k)).map (digits k))

def agrees (c : Code) (v : Bank) (w : Word) (n : Nat) :=
  let p := c.machine
  let P := TM.compile p
  let a := TM.table 9 [] (Uniform.step p) n (TM.lay 9 (0,inputs w []))
  let t := TM.table 9 (TM.Tape.start []) (TM.step P) (2*n) (TM.lay 9 (TM.initial w []))
  let goal := (List.range 9).map v
  a.1 == p.length && t.1 == P.length && a.2 == goal && t.2.map TM.Tape.output == goal

def descendOne : Code :=
  .cond (high 5) (push 4 false) (push 4 true) ;;
    push 4 false ;; pop 5 ;; push 5 true ;; push 6 true

def control : Code :=
  .cond (more 2)
    (.cond (high 2)
      (copy 2 5 7 ;; pop 5 ;; .cond (more 5) descendOne (push 6 false))
      (copy 2 5 7 ;; pop 5 ;; push 6 false))
    (copy 0 5 7 ;; push 5 true ;; push 4 false ;; push 6 true)

def printer := Spool.printer 8 control (copy 2 5 7 ;; push 6 false)

def log (w : Word) :=
  let x := w.map (!·)
  let down := (List.range (w.length+1)).flatMap (fun i => true :: w.drop i)
  let up := (List.range w.length).flatMap (fun i => false :: x.drop (w.length-(i+1)))
  x ++ down ++ up ++ (false :: x)

def transitions := (words 5).all fun w =>
  agrees printer (ended w (log w)) w (100*(w.length+2)^2)

def powers := (List.range 9).all fun l =>
  (List.range (2^l)).all fun m =>
    let c := Wiring.Phase.DAG.binary l m
    let t := #[Graph.Node.load 1,Graph.Node.load 2]
    let r := Graph.powers t 1 c
    Graph.write 8 r.code == Graph.write 8 t ++ Writer.pushes 8 t.size 1 c &&
      r.addr == Writer.tip t.size (Wiring.Phase.DAG.rounds c)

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

def bridge (p : Nat) : Bits.Stream :=
  let b := (2:Int)^(p-1)
  let a := 4*b + b/2
  let c := 6*b + b/2
  let x : Point := (0,8,32)
  let y : Point := (1,15,60)
  let i : Point := (1/4,47/4,191/4)
  let j : Point := (3/4,45/4,189/4)
  fieldCode.put ((p,0,12),((x,y),(i,j)),[(a,a,c,c)])


def tiny (w : Word) :=
  let v := Writer.Interpreter.produce w
  Writer.Interpreter.graph w == circuitStream w && v == Writer.answer w &&
    (unpack v).1 == both w && (unpack v).2 == Writer.stream w &&
    (v == Writer.failure) == !valid w

def recovered (w : Word) :=
  let v := Writer.Interpreter.produce w
  let p := unpack v
  let t := Graph.read (w.length+2) p.2
  let ok := some p.2 == circuitStream w && t == circuit (Engine.read w) &&
    t.code.size == work w && p.2.length == (2*w.length+5)*t.code.size
  (ok,H (Engine.read w),t.code.size,p.2.length,v.length,observe p.1 false,observe p.1 true)

def small := [[],bad,empty,point,corner,point++[true],point.dropLast,active 5 1].all tiny
def reject := (words 9).all fun w => Writer.Interpreter.produce w == Writer.failure
def boundaries :=
  let h := (unpack (Writer.Interpreter.produce point)).2
  let r := Graph.read (point.length+2) h
  r.code == #[Graph.Node.load 0] && r.addr == 1 &&
    Writer.Interpreter.execute point 0 [] [] [] == none &&
    Writer.Interpreter.execute point 1 [] [] [] == some ([],h)

def flip (v : Word) (i : Nat) := v.take i ++ [!(v[i]?.getD false)] ++ v.drop (i+1)

def tests :=
  let v := Writer.Interpreter.produce point
  let accept := Writer.Interpreter.judge point
  accept v && !(accept []) && !(accept v.dropLast) &&
    !(accept (v++[false])) && !(accept (v++[true])) &&
    (List.range v.length).all (fun i => !(accept (flip v i))) &&
    !(Writer.Interpreter.judge bad v) && !(Writer.Interpreter.judge [] Writer.failure) &&
    !(Writer.Interpreter.judge (active 32 1) [])

#eval (transitions,powers,small,reject,boundaries,tests)
#eval recovered point
#eval recovered (active 32 1)
#eval recovered (bridge 32)
#print axioms Uniform.TM.phase_writer
#print axioms Uniform.TM.phase_writer_fixed
#print axioms Uniform.Writer.Interpreter.produce_ok
#print axioms Uniform.Writer.Interpreter.graph_ok
#print axioms Uniform.Writer.pure_stream
#print axioms Uniform.TM.phase_verify
end WriterChecks
