import Init

/-! A concrete prefix code for the explicit input fields. Unary natural
numbers end at the first zero. Binary magnitudes carry a unary bit length,
then low bits first. Signs have one bit. All decoding statements are
prefix statements, so later fields cannot affect a completed one. -/
namespace Unified
namespace Rails
namespace Endpoint
namespace Bits

abbrev Stream := List Bool

structure Codec (α : Type) where
  put : α → Stream
  get : Stream → Option (α × Stream)
  inverse : ∀ a tail, get (put a ++ tail) = some (a,tail)

variable {α β : Type}

def pair (A : Codec α) (B : Codec β) : Codec (α × β) where
  put q := A.put q.1 ++ B.put q.2
  get s := do
    let (a,t) ← A.get s
    let (b,r) ← B.get t
    return ((a,b),r)
  inverse := by
    rintro ⟨a,b⟩ t
    simp [List.append_assoc,A.inverse,B.inverse]

def flag : Codec Bool where
  put b := [b]
  get
    | [] => none
    | b::s => some (b,s)
  inverse := fun _ _ => rfl

def repack (A : Codec α) (write : β → α) (read : α → Option β)
    (ok : ∀ b, read (write b) = some b) : Codec β where
  put b := A.put (write b)
  get s := do
    let (a,t) ← A.get s
    let b ← read a
    return (b,t)
  inverse := by
    intro b t
    simp [A.inverse,ok]

def unaryGet : Stream → Option (Nat × Stream)
  | [] => none
  | false::s => some (0,s)
  | true::s => do
    let (n,t) ← unaryGet s
    return (n+1,t)

def unary : Codec Nat where
  put n := List.replicate n true ++ [false]
  get := unaryGet
  inverse := by
    intro n t
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [List.replicate_succ,List.cons_append]
      rw [unaryGet,ih]
      rfl

def lowBits : Nat → Nat → Stream
  | 0, _ => []
  | w+1, n => decide (n%2=1) :: lowBits w (n/2)

def readBits : Nat → Stream → Option (Nat × Stream)
  | 0, s => some (0,s)
  | _+1, [] => none
  | w+1, b::s => do
    let (n,t) ← readBits w s
    return (2*n + if b then 1 else 0,t)

theorem bits_size (w n : Nat) : (lowBits w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [lowBits,ih]

theorem bits_read (w n : Nat) (h : n < 2^w) (s : Stream) :
    readBits w (lowBits w n ++ s) = some (n,s) := by
  induction w generalizing n with
  | zero =>
    rw [show n=0 by rw [Nat.pow_zero] at h; omega]
    rfl
  | succ w ih =>
    rw [Nat.pow_succ] at h
    rw [lowBits,List.cons_append,readBits,ih (n/2) (by omega)]
    change some ((2*(n/2)+if decide (n%2=1) then 1 else 0),s) = some (n,s)
    simp only [decide_eq_true_eq,Option.some.injEq,Prod.mk.injEq,and_true]
    split <;> omega

def binary : Codec Nat where
  put n := unary.put (n.log2+1) ++ lowBits (n.log2+1) n
  get s := do
    let (w,t) ← unary.get s
    readBits w t
  inverse := by
    intro n t
    rw [List.append_assoc,unary.inverse]
    exact bits_read _ n Nat.lt_log2_self _

def signed (A : Codec Nat) : Codec Int :=
  repack (pair flag A) (fun z => (decide (z<0),z.natAbs))
    (fun (b,n) => some (if b then -(n:Int) else (n:Int))) (by
      intro z
      simp
      split <;> omega)

def rational : Codec Rat :=
  repack (pair (signed binary) binary) (fun q => (q.num,q.den))
    (fun (n,d) => if d=0 then none else some (Rat.divInt n d)) (by
      intro q
      simp [q.den_nz])

def rowsPut (A : Codec α) : List α → Stream
  | [] => [false]
  | x::xs => true :: (A.put x ++ rowsPut A xs)

def rowsGet (A : Codec α) : Nat → Stream → Option (List α × Stream)
  | 0, _ => none
  | _+1, [] => none
  | _+1, false::s => some ([],s)
  | fuel+1, true::s => do
    let (x,t) ← A.get s
    let (xs,u) ← rowsGet A fuel t
    return (x::xs,u)

theorem rows_inverse (A : Codec α) (xs : List α) (s : Stream) (fuel : Nat)
    (h : xs.length < fuel) : rowsGet A fuel (rowsPut A xs ++ s) = some (xs,s) := by
  induction xs generalizing fuel with
  | nil =>
    cases fuel
    · omega
    rfl
  | cons x xs ih =>
    cases fuel with
    | zero => omega
    | succ m =>
      rw [rowsPut,List.cons_append,List.append_assoc,rowsGet,A.inverse]
      simp [ih m (by simp at h; omega)]

theorem rows_min (A : Codec α) (xs : List α) : xs.length < (rowsPut A xs).length := by
  induction xs with
  | nil => simp [rowsPut]
  | cons x xs ih =>
    simp only [rowsPut,List.length_cons,List.length_append]
    omega

def sequence (A : Codec α) : Codec (List α) where
  put := rowsPut A
  get s := rowsGet A s.length s
  inverse := fun xs t => rows_inverse A xs t _ (by rw [List.length_append]; have := rows_min A xs; omega)


theorem pair_size (A : Codec α) (B : Codec β) (a : α) (b : β) :
    ((pair A B).put (a,b)).length = (A.put a).length + (B.put b).length :=
  List.length_append

theorem unary_size (n : Nat) : (unary.put n).length = n+1 := by
  simp [unary]

theorem signed_size (A : Codec Nat) (i : Int) :
    ((signed A).put i).length = (A.put i.natAbs).length+1 := by
  change (_ :: A.put i.natAbs).length = _
  rfl

theorem binary_width (n : Nat) : (binary.put n).length = 2*(n.log2+1)+1 := by
  change (unary.put (n.log2+1) ++ lowBits (n.log2+1) n).length = _
  rw [List.length_append,unary_size,bits_size]; omega

theorem signed_bound {i : Int} {w : Nat} (p : 0 < w) (h : i.natAbs < 2^w) :
    ((signed binary).put i).length ≤ 2*w+2 := by
  rw [signed_size,binary_width]
  by_cases eq : i.natAbs=0
  · rw [eq,show Nat.log2 0=0 by rfl]; omega
  have := (Nat.log2_lt eq).mpr h; omega

theorem rat_bound {q : Rat} {w : Nat} (p : 0 < w) (d : q.den=1) (h : q.num.natAbs < 2^w) :
    (rational.put q).length ≤ 2*w+5 := by
  change ((pair (signed binary) binary).put (q.num,q.den)).length ≤ _
  rw [pair_size,d,binary_width,show Nat.log2 1=0 by rfl]
  have := signed_bound p h; omega

theorem rows_bound (A : Codec α) {m : Nat} (xs : List α)
    (h : ∀ x ∈ xs, (A.put x).length ≤ m) :
    ((sequence A).put xs).length ≤ xs.length*(m+1)+1 := by
  change (rowsPut A xs).length ≤ _
  induction xs with
  | nil => simp [rowsPut]
  | cons x xs ih =>
    have one := h x (by simp)
    have tail := ih (fun a t => h a (List.mem_cons_of_mem _ t))
    rw [rowsPut,List.length_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

end Bits

end Endpoint
end Rails
end Unified
