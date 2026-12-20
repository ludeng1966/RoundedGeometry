import RN32Proof.Markers
import RN32Proof.Digest
namespace RN
def translation (s : Stmt) (o : Bool) (l h : Int) : Parse Unit := do
  for d in [1:s.axes.size] do
    for w in [:s.words.size] do
      let x := cut s o d w l
      let y := cut s o d w h
      expect ((x.a-y.a)/2) "shift low"
      expect ((x.b-y.b)/2) "shift high"

def legal (s : Stmt) (o : Bool) (l h : Int) :=
  (spanY s o).has l && (spanY s o).has h && l ≤ h
def leafPart (s : Stmt) (o : Bool) (l h : Int) :=
  let n := 2*s.words.size+2
  summarize n (Array.range n) (leafEdges s o (s.pts.map (admissible s o)) l h) 0
inductive Derives (s : Stmt) (o : Bool) : Int → Int → Summary → Prop where
  | leaf {l h} : legal s o l h → h-l = (if (spanY s o).a = (spanY s o).b then 0 else 1) →
      Derives s o l h (leafPart s o l h)
  | join {l k h a b} : l < k → k < h → Derives s o l k a → Derives s o k h b →
      Derives s o l h (joinSummary s.words.size a b)
  | copy {l k h a} : l < k → k-l = h-k → Derives s o l k a → CopyOK s o l h →
      Derives s o l h (joinSummary s.words.size a a)

def slots (m : Nat) (l h : Int) :=
  (List.range m).map (code m l) ++ (List.range m).map (code m h) ++ [0,1]
def canonical (m : Nat) (l h : Int) (f : Frame) :=
  let out := slots m l h
  (out.map (label f.es out)).toArray

structure Node (s : Stmt) (o : Bool) where
  id : Int
  l : Int
  h : Int
  part : Summary
  proof : Derives s o l h part
  frame : Frame
  valid : Exact (World s o l h) (Port s.words.size l h) frame
  eqPorts : part.ports = canonical s.words.size l h frame
  eqClosed : part.closed = frame.closed

def ensure (p : Prop) [Decidable p] (msg : String) : Parse (PLift p) :=
  if h : p then pure ⟨h⟩ else throw msg

def checkedNode {s : Stmt} {o : Bool} (id l h : Int) (p : Summary) (t : Derives s o l h p)
    (f : Frame) (v : Exact (World s o l h) (Port s.words.size l h) f) : Parse (Node s o) := do
  let ⟨a⟩ ← ensure (p.ports = canonical s.words.size l h f) "graph ports"
  let ⟨b⟩ ← ensure (p.closed = f.closed) "graph closed"
  return ⟨id,l,h,p,t,f,v,a,b⟩

def answer (m : Nat) (p : Summary) : Nat × Bool :=
  let n := (Array.range (2*m+2)).filter fun (i : Nat) => p.ports[i]! == (i : Int)
  (p.closed+n.size,p.ports[2*m]! ≥ 0 && p.ports[2*m]! == p.ports[2*m+1]!)

def Certified (s : Stmt) (o : Bool) (r : Nat × Bool) : Prop :=
  (emptyBox s o = true ∧ r = (0,false)) ∨
  (emptyBox s o = false ∧ ∃ p, Derives s o (spanY s o).a (spanY s o).b p ∧ r = answer s.words.size p)

def verifyPorts (p : Summary) (c : Int) : Parse Unit := do
  for v in p.ports do expect v "port"
  requireP (c == p.closed) "closed"

def next (s : Stmt) (o : Bool) (id : Nat) (stack : List (Node s o)) : Parse (List (Node s o)) := do
  let y := spanY s o
  let off ← num
  let len ← num
  let a ← num
  let b ← num
  let c ← num
  let l := s.axes[0]!.full.a+off
  let h := l+len
  requireP (off ≥ 0 && off ≤ y.b-y.a+1) "span"
  let ⟨good⟩ ← ensure (legal s o l h = true) "span"
  if a == -1 then
    requireP (b == -1) "leaf"
    let ⟨short⟩ ← ensure (h-l = (if y.a = y.b then 0 else 1)) "leaf"
    let es := leafEdges s o (s.pts.map (admissible s o)) l h
    let part := leafPart s o l h
    verifyPorts part c
    expect (l%2) "parity"
    expect es.size "edge count"
    for (i,j) in es do
      expect i "edge source"
      expect j "edge target"
    have one : h-l ≤ 1 := by split at short <;> omega
    return (← checkedNode id l h part (.leaf good short) (startFrame s o l h) (start_exact s o one)) :: stack
  let B::rest := stack | throw "stack"
  requireP (B.id == b) "right"
  if a == b then
    let ⟨shape⟩ ← ensure (l = B.l ∧ l < B.h ∧ B.h-l = h-B.h) "join"
    let part := joinSummary s.words.size B.part B.part
    verifyPorts part c
    translation s o l h
    let ⟨ok⟩ ← ensure (CopyOK s o l h) "period"
    expect 0 "edge count"
    have t : Derives s o l B.h B.part := shape.1.symm ▸ B.proof
    have left : Exact (World s o l B.h) (Port s.words.size l B.h) B.frame := by
      rw [shape.1]; exact B.valid
    let right := renameFrame (move s.words.size ((h-l)/2)) B.frame
    have upper : B.h < h := by omega
    return (← checkedNode id l h part (.copy shape.2.1 shape.2.2 t ok)
      (combine B.frame right (sites s.words.size l h))
      (join_exact shape.2.1 upper left (copy_exact shape.2.1 shape.2.2 ok left))) :: rest
  let A::tail := rest | throw "stack"
  requireP (A.id == a) "left"
  let ⟨shape⟩ ← ensure (l = A.l ∧ A.h = B.l ∧ h = B.h ∧ l < A.h ∧ A.h < h) "join"
  let part := joinSummary s.words.size A.part B.part
  verifyPorts part c
  expect 0 "edge count"
  have t : Derives s o l A.h A.part := shape.1.symm ▸ A.proof
  have u : Derives s o A.h h B.part := by rw [shape.2.1,shape.2.2.1]; exact B.proof
  have left : Exact (World s o l A.h) (Port s.words.size l A.h) A.frame := by
    rw [shape.1]; exact A.valid
  have right : Exact (World s o A.h h) (Port s.words.size A.h h) B.frame := by
    rw [shape.2.1,shape.2.2.1]; exact B.valid
  return (← checkedNode id l h part (.join shape.2.2.2.1 shape.2.2.2.2 t u)
    (combine A.frame B.frame (sites s.words.size l h))
    (join_exact shape.2.2.2.1 shape.2.2.2.2 left right)) :: tail

def Ready (s : Stmt) (o : Bool) (r : Nat × Bool) :=
  Certified s o r ∧ Correct (fullGraph s o) r

def rail (s : Stmt) (o : Bool) : Parse {r // Ready s o r} := do
  expect s.words.size "width"
  let root ← num
  let n ← num
  requireP (n ≥ 0 && n ≤ 10000000 && root == n-1) "header"
  if n == 0 then
    let ⟨e⟩ ← ensure (emptyBox s o = true) "header"
    expect 0 "count"
    expect 0 "same"
    return ⟨(0,false),.inl ⟨e,rfl⟩,empty_correct s o e⟩
  let ⟨e⟩ ← ensure (emptyBox s o = false) "header"
  let mut stack := []
  for id in [:n.toNat] do stack ← next s o id stack
  let [r] := stack | throw "root"
  let ⟨cover⟩ ← ensure (r.l = (spanY s o).a ∧ r.h = (spanY s o).b) "coverage"
  let result := answer s.words.size r.part
  expect result.1 "count"
  expect (if result.2 then 1 else 0) "same"
  have t : Derives s o (spanY s o).a (spanY s o).b r.part := by
    rw [← cover.1,← cover.2]; exact r.proof
  let ⟨agrees⟩ ← ensure (result = finish r.frame) "graph mismatch"
  have v : Exact (World s o (spanY s o).a (spanY s o).b)
      (Port s.words.size (spanY s o).a (spanY s o).b) r.frame := by
    rw [← cover.1,← cover.2]; exact r.valid
  return ⟨result,.inr ⟨e,r.part,t,rfl⟩,agrees.symm ▸ root_correct s o e r.frame v⟩
structure Result where
  totalComponents : Nat
  openComponents : Nat
  sameTotal : Bool
  sameOpen : Bool
  deriving Repr, BEq

def parseAll {α : Type} (p : Parse α) (s : String) : Except String α := do
  let (v,rest) ← p.run ((s.splitToList Char.isWhitespace).filter (· != ""))
  unless rest.isEmpty do throw "trailing"
  return v
def Accepted (s : Stmt) (r : Result) :=
  Ready s false (r.totalComponents,r.sameTotal) ∧ Ready s true (r.openComponents,r.sameOpen)
def both (s : Stmt) : Parse {r // Accepted s r} := do
  let a ← rail s false
  let b ← rail s true
  return ⟨⟨a.val.1,b.val.1,a.val.2,b.val.2⟩,a.property,b.property⟩

def Judgement (stmt : String) (r : Result) :=
  ∃ s, parseAll statement stmt = .ok s ∧ Accepted s r

def verify (stmt dag : String) : Except String {r // Judgement stmt r} := do
  unless stmt.utf8ByteSize < 65536 do throw "length"
  let fields := (stmt.splitToList Char.isWhitespace).filter (· != "")
  unless String.intercalate " " fields ++ "\n" == stmt do throw "canonical statement"
  let pre := digest stmt ++ "\n" ++ stmt
  unless dag.startsWith pre do throw "binding"
  match e : parseAll statement stmt with
  | .error msg => throw msg
  | .ok s =>
    let r ← parseAll (both s) (dag.drop pre.length).toString
    return ⟨r.val,s,e,r.property⟩

def checkGraphPure (stmt dag : String) : Except String Result :=
  (verify stmt dag).map Subtype.val

theorem checker_derivation {stmt dag : String} {r : Result}
    (ok : checkGraphPure stmt dag = .ok r) : Judgement stmt r := by
  unfold checkGraphPure at ok
  cases e : verify stmt dag with
  | error msg => rw [e] at ok; contradiction
  | ok v => rw [e] at ok; cases ok; exact v.property
theorem marked_soundness {stmt dag : String} {r : Result}
    (ok : checkGraphPure stmt dag = .ok r) :
    ∃ s, parseAll statement stmt = .ok s ∧
      Count (fullGraph s false) r.totalComponents ∧
      Count (fullGraph s true) r.openComponents ∧
      (r.sameTotal = true ↔ Same (fullGraph s false)) ∧
      (r.sameOpen = true ↔ Same (fullGraph s true)) := by
  obtain ⟨s,p,a,b⟩ := checker_derivation ok
  exact ⟨s,p,a.2.1,b.2.1,a.2.2,b.2.2⟩

theorem graph_checker_soundness {stmt dag : String} {r : Result}
    (ok : checkGraphPure stmt dag = .ok r) :
    ∃ s, parseAll statement stmt = .ok s ∧
      Count (Plain (fullGraph s false)) r.totalComponents ∧
      Count (Plain (fullGraph s true)) r.openComponents ∧
      (r.sameTotal = true ↔ Query (fullGraph s false)) ∧
      (r.sameOpen = true ↔ Query (fullGraph s true)) := by
  obtain ⟨s,p,a,b,c,d⟩ := marked_soundness ok
  have u := world_markers s false
  have v := world_markers s true
  exact ⟨s,p,markers_count u a,markers_count v b,c.trans (markers_same u),d.trans (markers_same v)⟩

theorem result_unique {stmt dag₁ dag₂ : String} {u v : Result}
    (a : checkGraphPure stmt dag₁ = .ok u) (b : checkGraphPure stmt dag₂ = .ok v) : u = v := by
  obtain ⟨s,p,x,y⟩ := checker_derivation a
  obtain ⟨t,q,z,w⟩ := checker_derivation b
  rw [p] at q; cases q
  have h := correct_unique x.2 z.2
  have k := correct_unique y.2 w.2
  cases u; cases v; simp_all
theorem slots_spec (m : Nat) (l h : Int) (i : Nat) :
    i ∈ slots m l h ↔ Port m l h i := by
  rw [← sites_spec]
  simp only [slots,sites,List.mem_append]; grind

theorem node_closed {s : Stmt} {o : Bool} (n : Node s o) :
    ∃ xs, Basis (World s o n.l n.h) (hidden (World s o n.l n.h) (Port s.words.size n.l n.h)) xs ∧
      xs.length = n.part.closed := by
  rw [n.eqClosed]; exact n.valid.2

theorem node_slots {s : Stmt} {o : Bool} (n : Node s o) (i : Nat)
    (hi : i < (slots s.words.size n.l n.h).length) :
    let out := slots s.words.size n.l n.h
    let G := World s o n.l n.h
    let v := out[i]
    (¬ incident G v → n.part.ports[i]? = some (-1)) ∧
    (incident G v → ∃ k, ∃ hk : k < out.length, n.part.ports[i]? = some (Int.ofNat k) ∧
      Walk G v out[k] ∧ ∀ j, ∀ hj : j < out.length, Walk G v out[j] → k ≤ j) := by
  intro out G v
  have h (j) (hj : j < out.length) := (slots_spec _ _ _ _).mp (List.getElem_mem hj)
  have e : n.part.ports[i]? = some (label n.frame.es out v) := by
    rw [n.eqPorts]
    simp [canonical,List.getElem?_eq_getElem hi,out,v]
  rw [e]
  have m : v ∈ vertices n.frame.es ↔ incident G v := by
    rw [vertex_iff,n.valid.1.1]; exact ⟨And.left,fun a => ⟨a,h i hi⟩⟩
  constructor
  · intro a; simp [label_eq,mt m.mp a]
  · intro a
    obtain ⟨k,hk,t,w,u⟩ := minimal_port n.frame.es out v (m.mpr a) (List.getElem_mem hi)
    exact ⟨k,hk,congrArg some t,(n.valid.1.2 _ _ (h i hi) (h k hk)).mp w,
      fun j hj z => u j hj ((n.valid.1.2 _ _ (h i hi) (h j hj)).mpr z)⟩
end RN
