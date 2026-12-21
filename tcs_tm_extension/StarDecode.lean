import StarRows

/-! Total decoding with an explicit syntactic acceptance bit. A fallback
format is used only when the header is invalid. The original reader
returns a value exactly on the accepting branch. -/
namespace Uniform.Reader
open Unified Unified.Rails.Endpoint
variable {X Y α β : Type} {E : Env X} {G : Env Y} {r : Y → X} {u v : X → Word}
variable {m n k i : Nat} {s t w : Word}
variable {p : Parser α} {q : Parser β} {a : Bits.Codec α} {b : Bits.Codec β}

def valid (h : Header) := decide (2≤h.1) && decide (h.2.1≤h.2.2)

def safe (h : Header) : Rank.Format :=
  if p : 2≤h.1 then
    if v : h.2.1≤h.2.2 then ⟨h.1,h.2.1,h.2.2,p,v⟩ else Unified.binary32
  else Unified.binary32

theorem format_eq (h : Header) :
    readFormat h=if valid h then some (safe h) else none := by
  by_cases p : 2≤h.1 <;> by_cases v : h.2.1≤h.2.2 <;>
    simp [readFormat,safe,valid,p,v]

structure Input where
  fmt : Rank.Format
  box : Positions
  size : Nat
  field : Nat → Record4

def Input.prog (a : Input) : Instance :=
  unpack a.fmt a.box ((List.range a.size).map a.field)

def tail (w : Word) := (data w).rest

def payload (w : Word) : Input :=
  ⟨safe (data w).val.1,(data w).val.2,count (tail w) (tail w).length,entries (tail w)⟩

def accepts (w : Word) :=
  let r := rows (tail w).length (tail w)
  (data w).ok && valid (data w).val.1 && r.ok && r.rest.isEmpty

def bundle (w : Word) := pair data (fun s => rows s.length s) w

theorem field_eq (w : Word) :
    fieldCode.get w = ((bundle w).option.map fun z =>
      ((z.1.1.1,z.1.1.2,z.1.2),z.2)) := by
  let s := (format w).rest
  simp only [fieldCode,Bits.pair,format_ok.eq,Parse.option,bundle,data,pair]
  by_cases x : (format w).ok=true <;> simp [x,positions_ok.eq,Parse.option]
  by_cases y : (positions s).ok=true <;> simp [s] at y <;>
    simp [y,Bits.sequence,rows_eq,Parse.option]
  split <;> simp_all

def finish (z : Option (Fields × Word)) : Option Instance := do
  let (u,[]) ← z | none
  let F ← readFormat u.1
  return unpack F u.2.1 u.2.2

theorem finish_eq (p : Parse (Header × Positions)) (r : Parse (List Record4)) :
    finish ((Parse.mk (p.ok && r.ok) (p.val,r.val) r.rest).option.map fun z =>
      ((z.1.1.1,z.1.1.2,z.1.2),z.2)) =
      if p.ok && valid p.val.1 && r.ok && r.rest.isEmpty then
        some (unpack (safe p.val.1) p.val.2 r.val) else none := by
  by_cases a : p.ok=true <;> by_cases b : r.ok=true <;> simp [a,b,Parse.option,finish]
  cases r.rest with
  | cons => simp
  | nil =>
    by_cases t : valid p.val.1=true <;> simp [format_eq,t]

theorem read_eq (w : Word) : readBits3 w =
    if accepts w then some (payload w).prog else none := by
  change finish (fieldCode.get w) = _
  rw [field_eq]
  have glue (d : Parser (Header × Positions)) (g : Parser (List Record4)) (x : Word) :
      pair d g x=⟨(d x).ok && (g (d x).rest).ok,((d x).val,(g (d x).rest).val),(g (d x).rest).rest⟩ :=
    rfl
  have z (v : Word) (m : Nat) :
      (rows m v).val=(List.range (count v m)).map (entries v) := rfl
  simp only [bundle,glue,finish_eq]
  simp only [accepts,payload,Input.prog,tail,z]
  rfl

end Uniform.Reader
