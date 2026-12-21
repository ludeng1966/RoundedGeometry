import BitFormat

/-! Total implementations of the original prefix readers. Invalid
prefixes retain an explicit failure bit. In particular zero-length
binary magnitudes and leading high zeroes are handled as in the codec. -/
namespace Uniform.Reader
open Unified Unified.Rails.Endpoint
variable {X Y α β : Type} {E : Env X} {G : Env Y} {r : Y → X} {u v : X → Word}
variable {m n k i : Nat} {s t w : Word}

structure Parse (α : Type) where
  ok : Bool
  val : α
  rest : Word

def Parse.option (a : Parse α) : Option (α × Word) :=
  if a.ok then some (a.val,a.rest) else none

abbrev Parser (α : Type) := Word → Parse α

structure Exact (p : Parser α) (a : Bits.Codec α) : Prop where
  eq : ∀ w, a.get w = (p w).option
  le : ∀ w, (p w).rest.length ≤ w.length

def pair (p : Parser α) (q : Parser β) : Parser (α × β) := fun s =>
  let x := p s
  let y := q x.rest
  ⟨x.ok && y.ok,(x.val,y.val),y.rest⟩

variable {p : Parser α} {q : Parser β} {a : Bits.Codec α} {b : Bits.Codec β}

theorem Exact.pair (h : Exact p a) (g : Exact q b) :
    Exact (Reader.pair p q) (Bits.pair a b) := by
  refine ⟨fun w => ?_,fun w => Nat.le_trans (g.le _) (h.le w)⟩
  simp only [Bits.pair,h.eq,Parse.option,Reader.pair]
  by_cases l : (p w).ok=true <;> by_cases m : (q (p w).rest).ok=true <;> simp [l,m,g.eq,Parse.option]

def flag : Parser Bool := fun w => ⟨!w.isEmpty,w.headD false,w.tail⟩

theorem flag_ok : Exact flag Bits.flag := by
  exact ⟨by intro w;cases w <;> rfl,by simp [flag]⟩

def unary : Parser Nat := fun w => ⟨decide (front w<w.length),front w,w.drop (front w+1)⟩

theorem unary_ok : Exact unary Bits.unary := by
  refine ⟨fun w => ?_,by simp [unary]⟩
  change Bits.unaryGet _=_
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rfl
    by_cases h : front w < w.length <;> unfold front at h <;> simp [Bits.unaryGet,ih,unary,Parse.option,front,h]

def low (n : Nat) : Parser Nat := fun w => ⟨decide (n≤w.length),Uniform.val (w.take n),w.drop n⟩

theorem low_eq (n : Nat) (w : Word) : Bits.readBits n w=(low n w).option := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    cases w with
    | nil => simp [Bits.readBits,low,Parse.option]
    | cons b w =>
      simp [Bits.readBits,ih,low,Parse.option]
      split <;> cases b <;> simp [Nat.add_comm]

def binary : Parser Nat := fun w =>
  let x := unary w
  let y := low x.val x.rest
  ⟨x.ok && y.ok,y.val,y.rest⟩

theorem binary_ok : Exact binary Bits.binary := by
  refine ⟨fun w => ?_,?_⟩
  · simp only [Bits.binary,unary_ok.eq,Parse.option,binary]
    by_cases h : (unary w).ok=true <;> simp [h,low_eq,Parse.option]
  intro w;simp [binary,low,unary]

def signed (p : Parser Nat) : Parser Int := fun w =>
  let t := pair flag p w
  ⟨t.ok,if t.val.1 then -(t.val.2:Int) else (t.val.2:Int),t.rest⟩

theorem signed_ok {p : Parser Nat} {a : Bits.Codec Nat} (h : Exact p a) :
    Exact (signed p) (Bits.signed a) := by
  have t := flag_ok.pair h
  refine ⟨fun w => ?_,t.le⟩
  simp only [Bits.signed,Bits.repack,t.eq,Parse.option,signed]
  by_cases h : (pair flag p w).ok=true <;> simp [h]

def rational : Parser Rat := fun w =>
  let t := pair (signed binary) binary w
  ⟨t.ok && !(decide (t.val.2=0)),Rat.divInt t.val.1 t.val.2,t.rest⟩

theorem rational_ok : Exact rational Bits.rational := by
  have t := (signed_ok binary_ok).pair binary_ok
  refine ⟨fun w => ?_,t.le⟩
  simp only [Bits.rational,Bits.repack,t.eq,Parse.option,rational]
  by_cases h : (pair (signed binary) binary w).ok=true <;>
    by_cases e : (pair (signed binary) binary w).val.2=0 <;> simp [h,e]

end Uniform.Reader
