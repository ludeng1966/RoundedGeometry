import StarData

/-! A bounded forward scan over guard records. Accessing a single
row replays a prefix of this scan, which avoids storing a table of
variable-length records on a single work tape. -/
namespace Uniform.Reader
open Unified Unified.Rails.Endpoint
variable {X Y α β : Type} {E : Env X} {G : Env Y} {r : Y → X} {u v : X → Word}
variable {m n k i : Nat} {s t w : Word}
variable {p : Parser α} {q : Parser β} {a : Bits.Codec α} {b : Bits.Codec β}

def next (w : Word) := (row w.tail).rest
def more (w : Word) := w.headD false && (row w.tail).ok
def stop (w : Word) := !w.isEmpty && !w.headD false

def suffix (w : Word) : Nat → Word
  | 0 => w
  | i+1 => next (suffix w i)

def entries (w : Word) (i : Nat) := (row (suffix w i).tail).val

def flags (w : Word) (n : Nat) := (List.range n).map (fun i => more (suffix w i))
def count (w : Word) (n : Nat) := front (flags w n)
def records (w : Word) (n : Nat) := (List.range (count w n)).map (entries w)

def rows (n : Nat) : Parser (List Record4) := fun w =>
  let k := count w n
  let t := suffix w k
  ⟨decide (k<n) && stop t,records w n,t.tail⟩

theorem suffix_step (w : Word) (i : Nat) : suffix w (i+1)=suffix (next w) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [suffix,ih];rfl

theorem count_step (w : Word) (n : Nat) :
    count w (n+1)=if more w then count (next w) n+1 else 0 := by
  have f : flags w (n+1)=more w::flags (next w) n := by
    simp only [flags,List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,
      suffix_step]
    rfl
  rw [count,f];cases more w <;> simp [front,count]

theorem rows_step (w : Word) (n : Nat) :
    (rows (n+1) w).option =
      if more w then ((rows n (next w)).option.map (fun z => (entries w 0::z.1,z.2)))
      else if stop w then some ([],w.tail) else none := by
  unfold rows Parse.option records
  dsimp only
  rw [count_step]
  by_cases h : more w=true
  · simp [h,List.range_succ_eq_map,List.map_map,Function.comp_def,entries,suffix_step]
    split <;> simp_all [entries]
  simp [h,suffix]

theorem rows_eq (n : Nat) (w : Word) : Bits.rowsGet rowCode n w=(rows n w).option := by
  induction n generalizing w with
  | zero => simp [Bits.rowsGet,rows,Parse.option]
  | succ n ih =>
    rw [rows_step]
    cases w with
    | nil => rfl
    | cons b w =>
      cases b
      · rfl
      rw [Bits.rowsGet,row_ok.eq]
      by_cases h : (row w).ok=true
      · simp [Parse.option,more,h,ih,next,entries,suffix]
        split <;> simp_all
      simp [Parse.option,more,h,stop]

theorem suffix_bound (w : Word) (i : Nat) : (suffix w i).length≤w.length := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    exact Nat.le_trans (row_ok.le (suffix w i).tail) (by rw [List.length_tail];omega)

theorem suffix_fast {f : X → Nat} (p : Calc E u) (n : Num E f) :
    Calc E (fun x => suffix (u x) (f x)) := by
  apply Calc.loop (state:=fun x i => suffix (u x) i) n p p.size
    (fun _ _ _ => suffix_bound ..)
  intro Y G r j _ _ _ v
  exact (row_read v.tail).2.1

theorem count_fast {f : X → Nat} (p : Calc E u) (n : Num E f) :
    Num E (fun x => count (u x) (f x)) := by
  apply Calc.front
  apply n.tabulate (p:=fun x i => more (suffix (u x) i))
  intro Y G r i e _ j
  have t := suffix_fast (p.lift e) j
  exact (t.head false).and (row_read t.tail).1

theorem rows_fast {f : X → Nat} (p : Calc E u) (n : Num E f) :
    Bit E (fun x => (rows (f x) (u x)).ok) ∧ Calc E (fun x => (rows (f x) (u x)).rest) := by
  have k := count_fast p n
  have t := suffix_fast p k
  exact ⟨(k.lt n).and (t.empty.not.and (t.head false).not),t.tail⟩

end Uniform.Reader
