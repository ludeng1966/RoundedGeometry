import ReviewProofs

/-! Small executable checks, kept separate from all proof modules. -/
namespace SpaceChecks
open Uniform Unified.Rails.Endpoint

def words (n : Nat) := (List.range (n+1)).flatMap (fun k => (List.range (2^k)).map (digits k))

def prefixes := (words 9).all fun w =>
  (Reader.unary w).option == Bits.unary.get w &&
  (Reader.binary w).option == Bits.binary.get w &&
  (Reader.rational w).option == Bits.rational.get w &&
  (Reader.rows w.length w).option == (Bits.sequence rowCode).get w

def pt : Point := (0,0,0)
def sample (p : Nat) := fieldCode.put ((p,0,3),((pt,pt),(pt,pt)),[(0,0,0,0)])
def noncanonical (den : Bool) :=
  let b := true::Bits.unary.put 0 ++ Bits.unary.put 2 ++ [den,false]
  headerCode.put (3,0,3) ++ (List.replicate 12 b).flatten ++ [false]

def summary (i : Instance) :=
  (formatData (i.body.input 0),pointData i.body.lo,pointData i.body.hi,pointData i.source,
    pointData i.target,i.body.words.map (fun w => w.map (fun a => (a.lo,a.hi))),Classify.legal i)

def parsing := ([(noncanonical true),(noncanonical false),sample 1,sample 3++[true],[]] ++
    (List.range ((sample 3).length+1)).map (fun n => (sample 3).take n)).all fun w =>
  (readBits3 w).map summary ==
    (if Reader.accepts w then some (summary (Reader.payload w).prog) else none)

def parsingCases :=
  Reader.accepts (noncanonical true) && !Reader.accepts (noncanonical false) &&
  Reader.accepts (sample 3) && !Reader.accepts (sample 1) && !Reader.accepts (sample 3++[true])

def follow (q : Word) (f : Word → Bool) : Nat → Game.Cursor → Game.Cursor
  | 0,c => c
  | n+1,c => if c.live then follow q f n (Game.advance q f c) else c

def traverse := (words 5).all fun q => (List.range 9).all fun i =>
  let f := fun w => decide ((val w+i)%7<3)
  let r := follow q f (4*2^q.length-2) (Game.enter [] [])
  r.code == [false, Game.play q f]

def edge (u v : Word) := decide ((val u+1)%4=val v)
def reach := (List.range 4).all fun i => (List.range 4).all fun j =>
  (List.range 4).all fun d =>
    Game.reach 2 d edge (digits 2 i) (digits 2 j) == decide ((i+2^d)%4=j)

def checkNet : Wiring.Rows.CNF where
  r := 2
  m := 1
  lit _ i := ⟨i%2,true⟩
  vars := by decide
  nonempty := by decide
  bound := by intros; exact Nat.mod_lt _ (by decide)

def prefixGame := (words 2).all fun q =>
  Wiring.evaluate (Game.convert q checkNet) == Game.play q (Game.doneCNF checkNet)

def wr (q : Word) :=
  let f := Game.convert q checkNet
  let body := Game.Access.batch f (Wiring.Frame.draft f) ++ [false]
  let new := Writer.preamble f ++ body
  let old := headerCode.put (formatData (Fmt f)) ++ positionsCode.put (Classify.oldPos f) ++ body
  new == emitBits f && old == Classify.oldBits f &&
    ((readBits3 new).map Classify.legal == some true) && ((readBits3 old).map Classify.legal == some true)

def emptyPops := (List.range 41).all fun n =>
  let p : Machine := [.move (.pop 2) 0]
  let t := (TM.steps (TM.Fixed.compile p) n (TM.initial [] [])).2 2
  t.area ≤ 1 && t.output.isEmpty

def checks := (prefixes,parsing,parsingCases,traverse,reach,prefixGame,(words 2).all wr,emptyPops)
#eval checks
#print axioms Uniform.TM.space_iff
#print axioms Uniform.TM.half_complete
#print axioms Uniform.TM.sup_complete
#print axioms Uniform.TM.total_pspace
end SpaceChecks
