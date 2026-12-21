import TapeProgram

/-! Compilation to a list of finite-control instructions. A missing
instruction is a stationary halt. Stack i can be represented by a tape
with its head on the top cell or the blank at its bottom. -/
namespace Uniform
open Counting

inductive Inst where
  | move (a : Move) (dest : Nat)
  | test (t : Test) (yes no : Nat)

abbrev Machine := List Inst
abbrev Conf := Nat × Bank

def Inst.next (z : Inst) (s : Bank) : Conf :=
  match z with
  | .move a q => (q,a.act s)
  | .test t u v => (if t.on s then u else v,s)

def step (p : Machine) (c : Conf) : Conf :=
  match p[c.1]? with
  | none => c
  | some z => z.next c.2

def steps (p : Machine) : Nat → Conf → Conf
  | 0,c => c
  | n+1,c => step p (steps p n c)

def Goes (p : Machine) (a b : Conf) (n : Nat) := ∃ k, k≤n ∧ steps p k a = b

variable {p : Machine} {a b c : Conf} {i j m n k : Nat}

theorem steps_join (p : Machine) (m n : Nat) (a : Conf) :
    steps p (m+n) a = steps p n (steps p m a) := by
  induction n with
  | zero => rfl
  | succ n ih => change step p (steps p (m+n) a) = _; rw [ih]; rfl

theorem Goes.join (h : Goes p a b m) (t : Goes p b c n) : Goes p a c (m+n) := by
  obtain ⟨r,l,rfl⟩ := h
  obtain ⟨q,w,rfl⟩ := t
  exact ⟨r+q,by omega,steps_join ..⟩

theorem Goes.le (h : Goes p a b m) (t : m ≤ n) : Goes p a b n := by
  obtain ⟨r,l,v⟩ := h
  exact ⟨r,by omega,v⟩

theorem Goes.halted (h : Goes p a b n) (e : p.length ≤ b.1) : steps p n a = b := by
  obtain ⟨r,l,t⟩ := h
  have eq : step p b = b := by simp [step,List.getElem?_eq_none e]
  rw [← Nat.add_sub_of_le l,steps_join,t]
  induction n-r with
  | zero => rfl
  | succ u ih => rw [steps,ih,eq]

theorem execute_here (s : Bank) (l r : Machine) (z : Inst) :
    Goes (l++z::r) (l.length,s) (z.next s) 1 := by
  refine ⟨1,Nat.le_refl _,?_⟩
  simp [steps,step]

def Code.len : Code → Nat
  | .doOne _ => 1
  | .seq u v => u.len+v.len
  | .cond _ u v => 1+u.len+v.len
  | .loop _ u => 1+u.len

def Code.emit : Code → Nat → Nat → Machine
  | .doOne a,_,k => [.move a k]
  | .seq u v,i,k => u.emit i (i+u.len) ++ v.emit (i+u.len) k
  | .cond t u v,i,k => .test t (i+1) (i+1+u.len)::
      (u.emit (i+1) k ++ v.emit (i+1+u.len) k)
  | .loop t u,i,k => .test t (i+1) k :: u.emit (i+1) i

@[simp] theorem Code.emit_length (u : Code) (a k : Nat) : (u.emit a k).length = u.len := by
  induction u generalizing a k <;> simp [emit,len, *] <;> omega

theorem test_true {t : Test} {s : Bank} (h : t.on s = true) (l r : Machine) (u v : Nat) :
    Goes (l++ .test t u v :: r) (l.length,s) (u,s) 1 := by
  simpa only [Inst.next,h,↓reduceIte] using execute_here s l r (.test t u v)

theorem test_false {t : Test} {s : Bank} (h : t.on s = false) (l r : Machine) (u v : Nat) :
    Goes (l++ .test t u v :: r) (l.length,s) (v,s) 1 := by
  simpa only [Inst.next,h,Bool.false_eq_true,↓reduceIte] using execute_here s l r (.test t u v)

theorem Runs.emit_ok {d : Code} {s v : Bank} (h : Runs d s v n) (l r : Machine) (k : Nat) :
    Goes (l++d.emit l.length k++r) (l.length,s) (k,v) n := by
  induction h generalizing l r k with
  | one a s =>
    simpa [Code.emit,Inst.next] using execute_here s l r (.move a k)
  | @seq u w s t y m n _ _ ih jh =>
    have a := ih l (w.emit (l.length+u.len) k++r) (l.length+u.len)
    have b := jh (l++u.emit l.length (l.length+u.len)) r k
    simp only [List.length_append,Code.emit_length,List.append_assoc] at a b
    simpa only [Code.emit,List.append_assoc] using a.join b
  | @choose t u w s v n _ ih =>
    let z := Inst.test t (l.length+1) (l.length+1+u.len)
    cases e : t.on s
    · simp only [e,Bool.false_eq_true,↓reduceIte] at ih
      have v := ih (l++z::u.emit (l.length+1) k) r k
      simp only [List.length_append,List.length_cons,Code.emit_length,
        ← Nat.add_assoc,Nat.add_comm u.len 1,List.append_assoc,List.cons_append] at v
      have a := test_false e l (u.emit (l.length+1) k++(w.emit (l.length+1+u.len) k++r))
        (l.length+1) (l.length+1+u.len)
      simpa only [Code.emit,List.append_assoc,List.cons_append,Nat.add_comm 1 n] using a.join v
    · simp only [e,↓reduceIte] at ih
      have v := ih (l++[z]) (w.emit (l.length+1+u.len) k++r) k
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
        List.append_assoc,List.cons_append,List.nil_append] at v
      have a := test_true e l (u.emit (l.length+1) k++(w.emit (l.length+1+u.len) k++r))
        (l.length+1) (l.length+1+u.len)
      simpa only [Code.emit,List.append_assoc,List.cons_append,Nat.add_comm 1 n] using a.join v
  | @exit t u s e =>
    simpa [Code.emit] using test_false e l (u.emit (l.length+1) l.length++r) (l.length+1) k
  | @again t u s y v m n e _ _ ih jh =>
    let z := Inst.test t (l.length+1) k
    have b := ih (l++[z]) r l.length
    have c := jh l r k
    simp only [Code.emit,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
        List.append_assoc,List.cons_append,List.nil_append] at b c
    have a := test_true e l (u.emit (l.length+1) l.length++r) (l.length+1) k
    simpa only [Code.emit,List.append_assoc,List.cons_append,Nat.add_comm 1 (m+n)] using a.join (b.join c)
  | moreTime _ g ih => exact (ih l r k).le g

def Code.machine (d : Code) := d.emit 0 d.len

theorem Runs.compile {d : Code} {s v : Bank} (h : Runs d s v n) :
    steps d.machine n (0,s) = (d.len,v) := by
  have a := h.emit_ok [] [] d.len
  simp only [List.length_nil,List.nil_append,List.append_nil] at a
  exact a.halted (by simp)

end Uniform
