import StarPrefix

/-! Uniform extraction of a header, four triples of rationals,
and a single record, with a computed failure flag and remaining suffix. -/
namespace Uniform.Reader
open Unified Unified.Rails.Endpoint
variable {X Y α β : Type} {E : Env X} {G : Env Y} {r : Y → X} {u v : X → Word}
variable {m n k i : Nat} {s t w : Word}
variable {p : Parser α} {q : Parser β} {a : Bits.Codec α} {b : Bits.Codec β}

abbrev Knows (α : Type) := ∀ {X : Type}, Env X → (X → α) → Prop

def Both (c : Knows α) (d : Knows β) : Knows (α × β) :=
  fun E f => c E (fun x => (f x).1) ∧ d E (fun x => (f x).2)

def Reads (p : Parser α) (c : Knows α) :=
  ∀ {X : Type} {E : Env X} {u : X → Word}, Calc E u →
    Bit E (fun x => (p (u x)).ok) ∧ Calc E (fun x => (p (u x)).rest) ∧
    c E (fun x => (p (u x)).val)

theorem Reads.pair {c : Knows α} {d : Knows β} (h : Reads p c) (g : Reads q d) :
    Reads (Reader.pair p q) (Both c d) := by
  intro X E u t
  obtain ⟨a,b,e⟩ := h t
  obtain ⟨f,i,j⟩ := g b
  exact ⟨a.and f,i,e,j⟩

theorem flag_read : Reads flag (@Bit) := by
  intro X E u t
  exact ⟨t.empty.not,t.tail,t.head false⟩

theorem unary_read : Reads unary (@Num) := by
  intro X E u t
  exact ⟨t.front.lt t.length,t.drop t.front.succ,t.front⟩

theorem binary_read : Reads binary (@Binary) := by
  intro X E u t
  obtain ⟨a,b,l⟩ := unary_read t
  exact ⟨a.and (l.le b.length),b.drop l,(b.take l).val⟩

def Exponent : Knows Int := fun E z => Signed E z ∧ Num E (fun x => (z x).natAbs)

theorem exp_read : Reads (signed unary) Exponent := by
  intro X E u t
  obtain ⟨a,b,h,k⟩ := (Reads.pair flag_read unary_read) t
  refine ⟨a,b,h.signed k.binary.cast.neg k.binary.cast,k.eq ?_⟩
  intro x;simp [signed];split <;> simp

theorem int_read : Reads (signed binary) (@Signed) := by
  intro X E u t
  obtain ⟨a,b,h,k⟩ := (Reads.pair flag_read binary_read) t
  exact ⟨a,b,h.signed k.cast.neg k.cast⟩

theorem rat_read : Reads rational (@Ratio) := by
  intro X E u t
  obtain ⟨a,b,h,k⟩ := (Reads.pair int_read binary_read) t
  exact ⟨a.and (k.same (.const 0)).not,b,h.ratio k.cast⟩

def row := pair (signed binary) (pair (signed binary) (pair (signed binary) (signed binary)))
def point := pair rational (pair rational rational)
def positions := pair (pair point point) (pair point point)
def format := pair unary (pair (signed unary) (signed unary))
def data := pair format positions

def Row : Knows Record4 := Both (@Signed) (Both (@Signed) (Both (@Signed) (@Signed)))
def Triple : Knows Point := Both (@Ratio) (Both (@Ratio) (@Ratio))
def Box : Knows Positions := Both (Both Triple Triple) (Both Triple Triple)
def HeaderView : Knows Header := Both (@Num) (Both Exponent Exponent)

theorem row_read : Reads row Row :=
  int_read.pair (int_read.pair (int_read.pair int_read))

theorem point_read : Reads point Triple := rat_read.pair (rat_read.pair rat_read)

theorem format_read : Reads format HeaderView := unary_read.pair (exp_read.pair exp_read)

theorem data_read : Reads data (Both HeaderView Box) :=
  format_read.pair (Reads.pair (point_read.pair point_read) (point_read.pair point_read))

theorem row_ok : Exact row rowCode :=
  let h := signed_ok binary_ok
  h.pair (h.pair (h.pair h))

theorem point_ok : Exact point pointCode := rational_ok.pair (rational_ok.pair rational_ok)

theorem format_ok : Exact format headerCode :=
  unary_ok.pair ((signed_ok unary_ok).pair (signed_ok unary_ok))

theorem positions_ok : Exact positions positionsCode :=
  (point_ok.pair point_ok).pair (point_ok.pair point_ok)

end Uniform.Reader
