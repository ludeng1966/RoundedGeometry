import Unified.Reports
import Unified.FrontEnd

/-! Certificate labels as claims *about the independent answer*.
The open label at zero has only the empty-spectrum interpretation.
An ordinary positive open endpoint is a different case. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
variable {d : Nat}
open Margin
variable {S : VecD K d → Prop} {W : CutsD K d} {p q : VecD K d}
variable {o : Option (Rat × Bool)} {e : K} {n : Nat}

def Meaning (o : Option (Rat × Bool)) (e : K) (parse : String → Option Int)
    (scale : Int → K) : List String → Prop
  | ["yes",_] => reportsD o e
  | ["wide",_] | ["wide",_,_] => Beyond o e
  | ["no",_] => ¬ reportsD o e
  | ["upper",_] => ¬ Beyond o e
  | ["max",_,_] => Endpoint o e true
  | ["open",_,_] => (e=0 ∧ o=none) ∨ (0<e ∧ Endpoint o e false)
  | ["bracket",s,_,_] => ∃ i, parse s = some i ∧ scale i < e ∧ reportsD o (scale i) ∧
      ¬ reportsD o e
  | _ => False

theorem cap_report (complete : CompleteD K) (grid : OnGrid W S)
    (spec : AnswerSpecD S p q o) (ne : 0 ≤ e) :
    (∀ r, e < r → ¬ ErodedPathD S p q r) ↔ ¬ Beyond o e := by
  rw [beyond_iff ne]
  constructor
  · rintro no ⟨r,h,u⟩
    exact no _ h ((closed_report complete grid spec (by grind)).mpr u)
  intro no r h u
  exact no ⟨r,h,(closed_report complete grid spec (by grind)).mp u⟩

theorem open_report (complete : CompleteD K) (grid : OnGrid W S)
    (spec : AnswerSpecD S p q o) (ne : 0 ≤ e)
    (no : ¬ ErodedPathD S p q e) (below : ∀ r, r < e → ErodedPathD S p q r) :
    (e=0 ∧ o=none) ∨ (0<e ∧ Endpoint o e false) :=
  excluded spec ne (fun h => no ((closed_report complete grid spec ne).mpr h))
    fun r g h => (closed_report complete grid spec g).mp (below r h)

theorem bracket_report (complete : CompleteD K) (grid : OnGrid W S)
    (spec : AnswerSpecD S p q o) (ne : 0 ≤ e)
    {t : String} {parse : String → Option Int} {scale : Int → K}
    (pos : ∀ i, parse t = some i → 0 ≤ scale i)
    (h : ∃ i, parse t = some i ∧ scale i < e ∧ ErodedPathD S p q (scale i) ∧
      ¬ ErodedPathD S p q e) :
    ∃ i, parse t = some i ∧ scale i < e ∧ reportsD o (scale i) ∧ ¬ reportsD o e := by
  obtain ⟨i,g,l,u,v⟩ := h
  exact ⟨i,g,l,(closed_report complete grid spec (pos i g)).mp u,
    fun a => v ((closed_report complete grid spec ne).mpr a)⟩

namespace Legacy
variable {s : Stmt} {D : DenQ} {c : Scene s} {parts : List String}

theorem read_nonneg {t : String} {i : Int} (h : readMargin t = some i) :
    0 ≤ dyadicD (K:=K) i := by
  rw [← zeroMargin,(emb_leD dyadic_orderD)]
  unfold readMargin at h
  split at h
  · obtain ⟨v,_,m⟩ := Option.bind_eq_some_iff.mp h
    rw [← Option.some.inj m]
    exact Int.mul_nonneg (by omega) (Int.le_of_lt (Int.pow_pos (by decide)))
  · obtain ⟨v,_,m⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w,_,m⟩ := Option.bind_eq_some_iff.mp m
    obtain ⟨_,_,m⟩ := Option.bind_eq_some_iff.mp m
    rw [← Option.some.inj m]
    exact Int.ediv_nonneg (Int.mul_nonneg (by omega) (Int.le_of_lt (Int.pow_pos (by decide))))
      (by omega)
  contradiction

theorem read_rat_nonneg {t : String} {i : Int} (h : readQ D t = some i) :
    0 ≤ valQ (K:=K) D i := by
  obtain ⟨a,b,_,g,eq⟩ := readQ_exact (K:=K) D h
  rw [eq,Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg (OrderedRing.nonneg_intCast_of_nonneg _ (by omega))
    (le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.pos_intCast_of_pos _ (by omega))))

theorem rational_labels (complete : CompleteD K) (ok : SceneFiniteD D c)
    (spec : AnswerSpecD (RegionQ (K:=K) D c) (lift D c.p) (lift D c.b) o)
    (ne : 0 ≤ e) (h : claimQ D c e parts) :
    Meaning o e (readQ D) (valQ D) parts := by
  have g := scene_onGridD (K:=K) ok
  have dec := closed_report complete g spec ne
  have cap := cap_report complete g spec ne
  unfold claimQ at h
  split at h
  · exact dec.mp h
  · obtain ⟨r,m,u⟩ := h
    exact (beyond_iff ne).mpr ⟨r,m,(closed_report complete g spec (by grind)).mp u⟩
  · exact fun v => h (dec.mpr v)
  · exact cap.mp h
  · exact maximum (dec.mp h.1) (cap.mp h.2)
  · exact open_report complete g spec ne h.1 h.2
  · exact bracket_report complete g spec ne (fun _ u => read_rat_nonneg u) h
  contradiction

theorem binary_labels (complete : CompleteD K) (ok : GoodD s)
    (spec : AnswerSpecD (PhysicalD s (dyadicD (K:=K))) (liftMargin (pinMargin s 0))
      (liftMargin (pinMargin s 1)) o)
    (ne : 0 ≤ e) (h : claimMargin s e parts) :
    Meaning o e readMargin dyadicD parts := by
  have g := scene_onGridD (K:=K) (binary_finiteD ok)
  rw [physical_sceneD] at g
  have dec := closed_report complete g spec ne
  have cap := cap_report complete g spec ne
  have wide : WideMargin s e ↔ Beyond o e :=
    (strict_margin_iff_interior complete ne).trans (strict_report complete g spec ne)
  unfold claimMargin at h
  split at h
  · exact dec.mp h
  · exact wide.mp h
  · exact fun v => h.1 (dec.mpr v)
  · exact fun v => h (wide.mpr v)
  · exact open_report complete g spec ne h.1.1 h.2
  · exact maximum (dec.mp h.1) (cap.mp h.2)
  · obtain ⟨i,g0,k,a,b⟩ := h
    exact ⟨i,g0,k,(closed_report complete g spec (read_nonneg g0)).mp a,
      fun v => b.1 (dec.mpr v)⟩
  contradiction

end Legacy
end Unified
