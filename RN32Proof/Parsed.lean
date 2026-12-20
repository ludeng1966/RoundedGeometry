import RN32Proof.Active
namespace RN
def Occurs {α : Type} (p : Parse α) (x : α) :=
  ∃ a b, p.run a = .ok (x,b)
theorem bind_occurs {α β : Type} {p : Parse α} {f : α → Parse β} {x}
    (h : Occurs (p >>= f) x) : ∃ y, Occurs p y ∧ Occurs (f y) x := by
  obtain ⟨a,b,t⟩ := h
  rw [StateT.run_bind] at t
  cases e : p.run a with
  | error msg => rw [e] at t; contradiction
  | ok u => obtain ⟨y,c⟩ := u; rw [e] at t; exact ⟨y,⟨a,c,e⟩,⟨c,b,t⟩⟩
theorem pure_occurs {α : Type} {x y : α} (h : Occurs (pure x) y) : y = x := by
  obtain ⟨a,b,t⟩ := h
  change Except.ok (ε:=String) (x,a) = .ok (y,b) at t; cases t; rfl
theorem req_occurs {x : Bool} {msg u} (h : Occurs (requireP x msg) u) : x = true := by
  obtain ⟨a,b,t⟩ := h
  cases x
  · change Except.error msg = Except.ok (u,b) at t; contradiction
  · rfl

def CollectD {α β : Type} (p : α → Parse β) (xs : List α) (init : Array β) : Parse (Array β) :=
  forIn xs init fun x a => do return .yield (a.push (← p x))
theorem collect_specD {α β : Type} [Inhabited α] [Inhabited β] (p : α → Parse β)
    (xs : List α) (init out : Array β) (h : Occurs (CollectD p xs init) out) :
    out.size = init.size + xs.length ∧
    (∀ i, i < init.size → out[i]! = init[i]!) ∧
    ∀ i, i < xs.length → Occurs (p xs[i]!) out[init.size+i]! := by
  induction xs generalizing init with
  | nil =>
    have e := pure_occurs (x:=init) h
    simp [e]
  | cons x xs ih =>
    unfold CollectD at h; rw [List.forIn_cons] at h
    obtain ⟨u,a,b⟩ := bind_occurs h
    obtain ⟨y,c,g⟩ := bind_occurs a
    rw [pure_occurs g] at b
    obtain ⟨l,t,v⟩ := ih (init.push y) b
    simp only [Array.size_push] at l t v
    refine ⟨by simp; omega,?_,?_⟩
    · intro i hi
      rw [t i (by omega),getElem!_pos (init.push y) i (by simp;omega),
        Array.getElem_push,dite_eq_left hi,getElem!_pos init i hi]
    · intro i hi
      cases i with
      | zero =>
        rw [Nat.add_zero,t _ (by omega),getElem!_pos (init.push y) _ (by simp),Array.getElem_push]
        simpa using c
      | succ i =>
        have k : i < xs.length := by simpa using hi
        rw [show init.size+i.succ = init.size+1+i by omega,
          getElem!_pos (x::xs) _ hi,List.getElem_cons_succ,← getElem!_pos xs i k]
        exact v i k

theorem collect_rangeD {β : Type} [Inhabited β] (p : Parse β)
    (r : Std.Legacy.Range) (out : Array β)
    (h : Occurs (forIn r (#[] : Array β) fun _ a => do return .yield (a.push (← p))) out) :
    out.size = r.size ∧ ∀ i, i < out.size → Occurs p out[i]! := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  obtain ⟨a,_,c⟩ := collect_specD (fun _ : Nat => p) (List.range' r.start r.size r.step) #[] out h
  simp only [Array.size_empty,Nat.zero_add,List.length_range'] at a c
  exact ⟨a,by rw [a]; exact c⟩

def GoodAxisD (a : Axis) :=
  -wall top < a.lo ∧ a.hi < wall top ∧ a.lo ≤ a.hi ∧ a.full.a = key a.lo ∧ a.full.b = key a.hi ∧
  a.core = if a.lo == a.hi then ⟨1,0⟩ else
    ⟨a.full.a + (if a.full.a < a.full.b && a.lo == wall a.full.a then 1 else 0),
     a.full.b - (if a.full.a < a.full.b && a.hi == wall (a.full.b-1) then 1 else 0)⟩
theorem parsed64 {x} (h : Occurs f64 x) : -wall top < x ∧ x < wall top := by
  unfold f64 at h
  obtain ⟨u,_,v⟩ := bind_occurs h
  obtain ⟨_,a,b⟩ := bind_occurs v
  have t := of_decide_eq_true (req_occurs a)
  rw [pure_occurs b]
  have pos (n : Nat) : 0 ≤ Int.ofNat n := Int.natCast_nonneg _
  generalize hn : Int.ofNat _ = m at t ⊢
  have : 0 ≤ m := hn ▸ pos _
  split <;> omega

theorem parsed32 {x} (h : Occurs f32 x) : Valid x := by
  unfold f32 at h
  obtain ⟨u,_,v⟩ := bind_occurs h
  obtain ⟨_,a,b⟩ := bind_occurs v
  have t := of_decide_eq_true (req_occurs a)
  rw [pure_occurs b]; unfold Valid; split <;> omega
theorem parsed_axisD {a} (h : Occurs axis a) : GoodAxisD a := by
  unfold axis at h
  obtain ⟨l,u,v⟩ := bind_occurs h
  obtain ⟨r,x,y⟩ := bind_occurs v
  obtain ⟨_,b,c⟩ := bind_occurs y
  rw [pure_occurs c]
  exact ⟨(parsed64 u).1,(parsed64 x).2,of_decide_eq_true (req_occurs b),rfl,rfl,rfl⟩
theorem parsed_segD {a} (h : Occurs interval a) : Valid a.a ∧ Valid a.b := by
  unfold interval at h
  obtain ⟨l,u,v⟩ := bind_occurs h
  obtain ⟨r,x,y⟩ := bind_occurs v
  obtain ⟨_,_,c⟩ := bind_occurs y
  rw [pure_occurs c]; exact ⟨parsed32 u,parsed32 x⟩

structure GoodD (s : Stmt) : Prop where
  dim : 0 < s.axes.size
  axes : ∀ i, i < s.axes.size → GoodAxisD s.axes[i]!
  valid : ValidWordsD s
  pins : s.pins = s.pts.map (·.map key)
  points : ∀ j, j < s.pts.size → s.pts[j]!.size = s.axes.size ∧
    ∀ i, i < s.axes.size → s.axes[i]!.lo ≤ s.pts[j]![i]! ∧ s.pts[j]![i]! ≤ s.axes[i]!.hi

theorem statement_goodD {s} (h : Occurs statement s) : GoodD s := by
  unfold statement at h
  obtain ⟨_,_,h⟩ := bind_occurs h
  obtain ⟨_,_,h⟩ := bind_occurs h
  obtain ⟨d,_,h⟩ := bind_occurs h
  obtain ⟨_,dOk,h⟩ := bind_occurs h
  obtain ⟨m,_,h⟩ := bind_occurs h
  obtain ⟨n,_,h⟩ := bind_occurs h
  obtain ⟨_,_,h⟩ := bind_occurs h
  obtain ⟨ax,ha,h⟩ := bind_occurs h
  obtain ⟨ws,hw,h⟩ := bind_occurs h
  obtain ⟨pts,hp,h⟩ := bind_occurs h
  rw [pure_occurs h]
  obtain ⟨sz,g⟩ := collect_rangeD axis [:d.toNat] ax ha
  have pos := req_occurs dOk
  simp only [Bool.and_eq_true,decide_eq_true_eq] at pos
  simp [Std.Legacy.Range.size] at sz
  have word := collect_rangeD (do
      let mut row := #[]
      for _ in [1:d.toNat] do row := row.push (← interval)
      return row) [:m.toNat] ws
  have point := collect_rangeD (do
      let mut row := #[]
      for a in ax do
        let x ← f64
        requireP (a.lo ≤ x && x ≤ a.hi) "point"
        row := row.push x
      return row) [:n.toNat] pts
  refine ⟨by dsimp;omega,fun i t => parsed_axisD (g i t),?_,rfl,?_⟩
  · intro i hi j hj
    have a := (word (by simpa only [bind_assoc,pure_bind] using hw)).2 i hi
    obtain ⟨row,r,v⟩ := bind_occurs a
    have eq := pure_occurs v
    obtain ⟨l,u⟩ := collect_rangeD interval [1:d.toNat] row r
    simp [Std.Legacy.Range.size] at l
    change Valid ws[i]![j.val-1]!.a ∧ Valid ws[i]![j.val-1]!.b
    rw [eq]; apply parsed_segD; apply u
    have : j.val < ax.size := j.isLt; omega
  · intro j hj
    have a := (point (by simpa only [bind_assoc,pure_bind] using hp)).2 j hj
    obtain ⟨row,r,v⟩ := bind_occurs a
    have eq := pure_occurs v
    rw [← Array.forIn_toList] at r
    let readOne := fun a : Axis => do
      let x ← f64
      requireP (a.lo ≤ x && x ≤ a.hi) "point"
      pure x
    have out := collect_specD readOne ax.toList #[] row
    obtain ⟨l,_,u⟩ := out (by simpa only [CollectD,readOne,bind_assoc,pure_bind] using r)
    simp only [Array.size_empty,Nat.zero_add,Array.length_toList] at l u
    dsimp only; rw [eq]
    refine ⟨l,?_⟩
    intro i hi
    have k := u i hi
    obtain ⟨x,_,t⟩ := bind_occurs k
    obtain ⟨_,c,b⟩ := bind_occurs t
    have z := req_occurs c
    rw [pure_occurs b]
    simpa [getElem!_pos ax i hi,getElem!_pos ax.toList i (by simpa using hi)] using z
end RN