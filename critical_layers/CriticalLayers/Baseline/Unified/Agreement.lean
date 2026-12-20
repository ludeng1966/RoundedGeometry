import Unified.SameQuery

/-!
A successful independent endpoint run and a successful certificate
check on the same text agree, even if their internal multipliers differ.
Quotient counts are counts of actual connected components.
-/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
namespace Legacy
variable {s : Stmt} {D : DenQ} {c : Scene s}
open Margin
variable {o : Option (Rat × Bool)} {file eps cert : String} {n : Int}

def Level (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
    (D : DenQ) (c : Scene s) (o : Option (Rat × Bool)) (e : K)
    (inner : Bool) (count : Nat) (reach : Bool) :=
  Components (Erode (RegionQ D c) inner e) count ∧
    (reach = true ↔ if inner then Beyond o e else reportsD o e)

theorem lift_level (complete : CompleteD K) (g : SceneFiniteD D c)
    (spec : AnswerSpecD (RegionQ (K:=K) D c) (lift D c.p) (lift D c.b) o)
    (ne : 0 ≤ valQ (K:=K) D n) {inner : Bool} {count : Nat} {reach : Bool}
    (ok : levelClaimQ D c n inner count reach K) :
    Level K D c o (valQ D n) inner count reach := by
  have grid := scene_onGridD (K:=K) g
  have eq : erodedQ (K:=K) D c n inner = Erode (RegionQ D c) inner (valQ D n) := by
    cases inner
    · rfl
    exact inside_marginD complete ne
  unfold levelClaimQ at ok
  rw [eq] at ok
  exact ⟨(count_equiv complete (on_grid_erode grid ne inner)).mp ok.1,
    ok.2.trans (both_reports complete grid spec ne inner)⟩

def Agrees (K : Type) [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
    (file eps cert : String) (o : Option (Rat × Bool)) : Prop :=
  (∃ s n, parseAll statement file = .ok s ∧ s.pts.size = 2 ∧ readMargin eps = some n ∧
    0 ≤ n ∧ Meaning o (dyadicD (K:=K) n) readMargin dyadicD (cert.splitOn ";")) ∨
  (∃ a n, parseQ file eps = some a ∧ readQ a.den eps = some n ∧ 0 ≤ n ∧
    Meaning o (valQ (K:=K) a.den n) (readQ a.den) (valQ a.den) (cert.splitOn ";")) ∨
  (∃ a n t, parseQ file eps = some a ∧ readQ a.den eps = some n ∧ 0 ≤ n ∧
    readQuotientQ a.stmt cert = some t ∧
    Level K a.den a.scene o (valQ a.den n) false t.c0 t.t0 ∧
    Level K a.den a.scene o (valQ a.den n) true t.c1 t.t1)

theorem certificate_agreement (complete : CompleteD K) (out : exact file = .ok o)
    (ok : verifyAllMargins file eps cert = .ok ()) : Agrees K file eps cert o := by
  rcases verify_margin_cli_sound complete ok with
    (⟨s,n,p,t,m,v,h⟩ | ⟨a,n,p,m,v,h⟩) | ⟨a,n,t,p,m,v,table,one,two⟩
  · have g := statement_goodD (parse_successD _ _ _ p)
    exact .inl ⟨s,n,p,t,m,v,binary_labels complete g (overlap complete out p) (read_nonneg m) h⟩
  · obtain ⟨_,g,u⟩ := rescale complete out p
    exact .inr (.inl ⟨a,n,p,m,v,rational_labels complete g u (read_rat_nonneg m) h⟩)
  obtain ⟨_,g,u⟩ := rescale complete out p
  exact .inr (.inr ⟨a,n,t,p,m,v,table,lift_level complete g u (read_rat_nonneg m) one,
    lift_level complete g u (read_rat_nonneg m) two⟩)

end Legacy
end Unified
