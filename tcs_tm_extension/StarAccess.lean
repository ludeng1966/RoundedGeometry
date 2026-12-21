import StarDecode

/-! Polynomial-time access to the full decoded instance. Each
coordinate and record is available uniformly, even on the rejected
branch of the parser. -/
namespace Uniform.Reader
open Unified Unified.Rails.Endpoint
variable {X Y α β : Type} {E : Env X} {G : Env Y} {r : Y → X} {u v : X → Word}
variable {m n k i : Nat} {s t w : Word}
open RN
variable {I : X → Input} {d l : X → VecD Rat 3} {φ : X → Rank.Format}
variable {P : X → Point} {H : X → Header} {D : X → Record4}

theorem valid_fast (p : HeaderView E H) : Bit E (fun x => valid (H x)) :=
  ((Num.const 2).le p.1).and (p.2.1.1.le p.2.2.1)

theorem safe_data (h : Header) :
    formatData (safe h) = if valid h then h else formatData Unified.binary32 := by
  by_cases p : 2≤h.1 <;> by_cases v : h.2.1≤h.2.2 <;>
    simp [safe,valid,formatData,p,v]

theorem safe_fast (p : HeaderView E H) : Floating E (fun x => safe (H x)) := by
  have g := valid_fast p
  refine ⟨(g.choose p.1 (.const Unified.binary32.p)).eq ?_,
    (g.signed p.2.1.1 (.const Unified.binary32.lo)).eq ?_,
    (g.signed p.2.2.1 (.const Unified.binary32.hi)).eq ?_,
    (g.choose p.2.1.2 (.const Unified.binary32.lo.natAbs)).eq ?_,
    (g.choose p.2.2.2 (.const Unified.binary32.hi.natAbs)).eq ?_⟩
  all_goals
    intro x
    have := safe_data (H x)
    by_cases h : valid (H x)=true <;> simp only [h,ite_eq_left,formatData] at * <;> grind

def Coord (E : Env X) (d : X → VecD Rat 3) :=
  ∀ i, Ratio E (fun x => d x i)

theorem Coord.lift (p : Coord E d) (e : Ext E G r) : Coord G (fun y => d (r y)) :=
  fun i => (p i).lift e

theorem coord (p : Triple E P) : Coord E (fun x => unpackPoint (P x)) :=
  Wiring.Frame.each (P:=fun i => Ratio E (fun x => unpackPoint (P x) i)) p.1 p.2.1 p.2.2

theorem Row.lift (a : Row E D) (e : Ext E G r) : Row G (fun y => D (r y)) :=
  ⟨a.1.lift e,a.2.1.lift e,a.2.2.1.lift e,a.2.2.2.lift e⟩

structure Known (E : Env X) (I : X → Input) : Prop where
  fmt : Floating E (fun x => (I x).fmt)
  lo : Coord E (fun x => (I x).prog.body.lo)
  hi : Coord E (fun x => (I x).prog.body.hi)
  src : Coord E (fun x => (I x).prog.source)
  dst : Coord E (fun x => (I x).prog.target)
  size : Num E (fun x => (I x).size)
  get : ∀ {Y : Type} {G : Env Y} {r : Y → X} {j : Y → Nat}, Ext E G r → Num G j →
    Row G (fun y => (I (r y)).field (j y))

theorem Known.lift (p : Known E I) (e : Ext E G r) : Known G (fun y => I (r y)) :=
  ⟨p.fmt.lift e,p.lo.lift e,p.hi.lift e,p.src.lift e,p.dst.lift e,p.size.lift e,
    fun t => p.get (e.join t)⟩

theorem accepts_fast (t : Calc E u) : Bit E (fun x => accepts (u x)) := by
  simp only [accepts,tail]
  obtain ⟨a,b,g,_⟩ := data_read t
  obtain ⟨r,h⟩ := rows_fast b b.length
  exact ((a.and (valid_fast g)).and r).and h.empty

theorem assemble {v : X → Positions} (b : Calc E u) (g : HeaderView E H) (a : Box E v) :
    Known E (fun x => ⟨safe (H x),v x,count (u x) (u x).length,entries (u x)⟩) := by
  refine ⟨safe_fast g,coord a.1.1,coord a.1.2,coord a.2.1,coord a.2.2,count_fast b b.length,?_⟩
  intro Y G r j e n
  exact (row_read (suffix_fast (b.lift e) n).tail).2.2

theorem payload_fast (t : Calc E u) : Known E (fun x => payload (u x)) := by
  simp only [payload,tail]
  obtain ⟨_,b,g,v⟩ := data_read t
  exact assemble b g v

end Uniform.Reader
