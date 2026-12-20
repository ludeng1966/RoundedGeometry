import CriticalLayers.ProfileReadout

/-! A complete polynomial input test for the general grid problem.
A separate finite realization theorem then supplies the hypotheses of
the executable optimal codec, including all zero-height cases. -/
open Lean.Grind Std RN
namespace CriticalLayers.Profile
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d n : Nat}

open FiltrationCode FiltrationCode.Solver
variable {T : Table n} {o : Answer}
variable {S : VecD K d → Prop} {p q : VecD K d}
variable {H : Matrix K n} {B D : Bits n} {i j k : Fin n}
variable {u v r t a b : K} {x y z : VecD K (n+1)}


def testOrder (o t : Answer) :=
  decide (value o < value t ∨ value o = value t ∧ (hit o = true → hit t = true))

def check (T : Table n) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide (0 ≤ value (T i j)) && (restore (value (T i j)) (hit (T i j)) == T i j) &&
    testOrder (T i j) (T j i) && (List.finRange n).all fun k =>
      testOrder (T i j) (T i k) || testOrder (T j k) (T i k)

theorem order_iff (o t : Answer) :
    testOrder o t = true ↔ below (value o) (hit o) (value t) (hit t) :=
  decide_eq_true_iff

theorem check_iff (T : Table n) : check T = true ↔ Valid T := by
  simp only [check,List.all_eq_true,List.mem_finRange,forall_const,Bool.and_eq_true,Bool.or_eq_true,
    order_iff,decide_eq_true_eq,beq_iff_eq,Valid,sound,Tests,flagsOf,heights]
  constructor
  · intro h
    exact ⟨fun i j => (h i j).1.1,fun i j => (h i j).1.2,fun i j => (h i j).2⟩
  rintro ⟨v,w,g⟩ i j
  exact ⟨⟨v i j,w i j⟩,g i j⟩

theorem check_program (complete : CompleteD K) (dim : 0 < d) (P : Unified.Program d)
    (p : Fin n → VecD Rat d) : check (answers P p) = true :=
  (check_iff _).mpr (valid_of_exact (S:=P.Region) (xs:=fun i => embedPointD (K:=K) (p i))
    (fun _ _ => P.correct complete dim _ _))

theorem realize_checked (complete : CompleteD K) (good : check T = true) :
    ∃ W : CutsD K (n+1), ∃ (S : VecD K (n+1) → Prop) (p : Fin n → VecD K (n+1)),
      (∀ i j, p i = p j → i=j) ∧ BoxBoundD S ∧ OnGrid W S ∧ Exact S p T := by
  obtain ⟨h,z⟩ := (check_iff T).mp good
  obtain ⟨a,s⟩ := scale_exists (actual_nonneg (K:=K) h)
  refine ⟨_,_,_,fun _ _ => distinct s.pos,bounded (actual K T) a (flagsOf T),
    grid _ _ _,table_iff.mpr ⟨h,(realizes_iff complete s).mpr ?_⟩⟩
  exact lift_tests.mpr z

theorem exact_test (complete : CompleteD K) (T : Table n) :
    check T = true ↔ ∃ d, ∃ (S : VecD K d → Prop) (p : Fin n → VecD K d), Exact S p T := by
  refine ⟨?_,fun ⟨_,_,_,w⟩ => (check_iff T).mpr (valid_of_exact w)⟩
  intro good
  obtain ⟨_,_,_,_,_,_,w⟩ := realize_checked complete good
  exact ⟨_,_,_,w⟩

theorem checked_codec (complete : CompleteD K) (good : check T = true) :
    sendOff T < Station.bell n ∧ send T < Station.bell n * 2^n ∧
    (∀ i j, i ≠ j → readOff (heights T) (sendOff T) i j = T i j) ∧
    read (heights T) (send T) = T := by
  obtain ⟨W,S,p,_,box,grid,ok⟩ := realize_checked complete good
  obtain ⟨c,f⟩ := field_exists complete (by omega) box
  let P := message p c S
  have names : (encode T).labels = first P := canonical complete f ok
  have same := roundtrip complete grid box f ok
  refine ⟨?_,Numbering.serial_bound (encode T) P names,?_,?_⟩
  · rw [sendOff,names]; exact Numbering.index_lt_bell P
  · intro i j ne
    have e : Numbering.labels n (sendOff T) = (encode T).labels := by
      rw [sendOff,names,Numbering.labels_index]
    apply Eq.trans _ (congrFun (congrFun same i) j)
    simp only [readOff,packetOff,Solver.decode,bit,ite_eq_right ne,Numbering.lookup_correct,e]
  rw [Solver.read,send,Numbering.packet_serial _ P names,same]

end CriticalLayers.Profile
