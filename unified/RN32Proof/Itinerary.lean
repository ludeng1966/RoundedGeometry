import RN32Proof.Chunk
import RN32Proof.Segment
namespace RN.Route

def fields (text : String) :=
  (text.splitToList fun ch => ch == ' ' || ch == '\n' || ch == '\r' || ch == '\t').filter (· != "")

def number (token : String) : Except String {val : Nat // toString val = token} := do
  let some val := token.toNat? | throw "index"
  if ok : toString val = token then return ⟨val,ok⟩ else throw "canonical index"

structure Record where
  first : Nat
  last : Nat
  word : Nat
  run : Bool
  single : run = false → first = last

def Record.tokens (rec : Record) : List String :=
  if rec.run then ["run",toString rec.first,toString rec.last,toString rec.word]
  else [toString rec.first,toString rec.word]

def Record.distance (rec : Record) := max rec.first rec.last - min rec.first rec.last
def Record.offset (rec : Record) (idx : Nat) :=
  if rec.first ≤ rec.last then rec.first+idx else rec.first-idx

theorem run_endpointsD (rec : Record) : rec.offset 0 = rec.first ∧ rec.offset rec.distance = rec.last := by
  unfold Record.offset Record.distance; split <;> omega

theorem run_stepD (rec : Record) (idx : Nat) (within : idx < rec.distance) :
    if rec.first ≤ rec.last then rec.offset (idx+1) = rec.offset idx + 1
    else rec.offset (idx+1) + 1 = rec.offset idx := by
  unfold Record.offset; unfold Record.distance at within; split <;> omega

def collect (all : List String) (acc : List Record) (rest : List String)
    (bound : acc.reverse.flatMap Record.tokens ++ rest = all) :
    Except String {records : List Record // records.flatMap Record.tokens = all} := do
  match input : rest with
  | [] => return ⟨acc.reverse,by simpa [input] using bound⟩
  | tag::arg::tail =>
    if flag : tag = "run" then
      match extra : tail with
      | stop::word::more =>
        let first ← number arg
        let last ← number stop
        let key ← number word
        let item : Record := ⟨first.val,last.val,key.val,true,by simp⟩
        collect all (item::acc) more (by
          simpa [input,extra,item,Record.tokens,first.property,last.property,key.property,flag] using bound)
      | _ => throw "short run"
    else
      let index ← number tag
      let key ← number arg
      let item : Record := ⟨index.val,index.val,key.val,false,fun _ => rfl⟩
      collect all (item::acc) tail (by
        simpa [input,item,Record.tokens,index.property,key.property] using bound)
  | _ => throw "short record"

def parseRecords (text : String) := collect (fields text) [] (fields text) rfl

structure Trail (s : Stmt) (mode : Bool) where
  last : Nat
  active : ActiveD s mode last
  valid : ∃ first, fullGraph s mode first 0 ∧ Walk (Plain (fullGraph s mode)) first last

variable {s : Stmt} {mode : Bool}
instance activeDec (s : Stmt) (mode : Bool) (idx : Nat) : Decidable (ActiveD s mode idx) := by
  unfold ActiveD Here liveND Seg.live; infer_instance
instance markedDec (s : Stmt) (mode : Bool) (idx pin : Nat) : Decidable (marked s mode idx pin) := by
  unfold marked; infer_instance

def visit (s : Stmt) (mode : Bool) (prev : Option (Trail s mode)) (idx : Nat) : Except String (Trail s mode) := do
  if active : ActiveD s mode idx then
    match prev with
    | none =>
      if start : marked s mode idx 0 then
        return ⟨idx,active,idx,(active_markerD _ _ (by decide) _).mpr ⟨active,start⟩,.refl _⟩
      else throw "start"
    | some old =>
      if edge : 0 < s.axes.size ∧ touch mode (block s mode old.last) (block s mode idx) then
        return ⟨idx,active,by
          obtain ⟨first,mark,path⟩ := old.valid
          refine ⟨first,mark,path.trans (.edge ?_)⟩
          rw [active_plainD _ _ edge.1]; exact ⟨old.active,active,edge.2⟩⟩
      else throw "contact"
  else throw "dead"

theorem trail_queryD (trail : Trail s mode) (stop : marked s mode trail.last 1) : Query (fullGraph s mode) := by
  obtain ⟨first,mark,path⟩ := trail.valid
  exact ⟨first,trail.last,mark,(active_markerD _ _ (by decide) _).mpr ⟨trail.active,stop⟩,path⟩
end RN.Route
