import Unified.PromiseGrid

/-!
A bound on the rational sample ranges, including repetitions and both
pins. The same bound works for every local membership test. It yields
linear recursion depth in the unary format length.
-/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Upper

open Wiring
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {V : CutsD Rat 3} {a b : VecD Rat 3}


def formatCharge (F : Rank.Format) := F.p + F.lo.natAbs + F.hi.natAbs

def depthBound (n : Nat) := 6*(n+4)+2

theorem n_plus_one (n : Nat) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

theorem rank_count (F : Rank.Format) : Rank.K F < 2^formatCharge F := by
  have p := F.prec
  have q := n_plus_one (F.lo.natAbs+F.hi.natAbs+1)
  have t : (F.hi-F.lo).toNat + 2 ≤ 2^(F.lo.natAbs+F.hi.natAbs+1) := by omega
  have r := Nat.mul_le_mul_left (2^(F.p-1)) t
  rw [← Nat.pow_add,show F.p-1+(F.lo.natAbs+F.hi.natAbs+1)=formatCharge F by
    unfold formatCharge; omega] at r
  have z : 0 < (2:Nat)^formatCharge F := Nat.pow_pos (by decide)
  unfold Rank.K Rank.B
  omega

theorem wall_count (F : Rank.Format) (l h : Rat) :
    (axisCuts F l h).length ≤ 2*Rank.K F+4 := by
  have a := (extended_spec F l).1
  have b := (extended_spec F h).2.1
  unfold limit at a b
  simp only [axisCuts,eventIndices,List.length_cons,List.length_map,List.length_range,index_eq]
  omega

theorem flat_size {α β : Type} (xs : List α) (f : α → List β) (m : Nat)
    (h : ∀ a, (f a).length = m) :
    (xs.flatMap f).length = xs.length*m := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,ih,h,Nat.succ_mul]; omega

theorem sample_count (l : List Rat) :
    (samplesD l).length ≤ (l.length+2)^2 := by
  have c := flat_size l (fun a => l.map fun b => (a+b)/2) l.length
    (by intro a; simp)
  simp only [samplesD,List.length_cons,List.length_append,List.length_map,c,
    Nat.pow_two,Nat.add_mul,Nat.mul_add]
  omega

theorem tuple_count {d : Nat} (W : CutsD Rat d) {u : Nat} (h : ∀ i, (W i).length ≤ u) :
    (tuplesD W).length ≤ u^d := by
  induction d with
  | zero => simp [tuplesD]
  | succ d ih =>
    rw [tuplesD,flat_size _ _ (tuplesD (n:=d) (fun i => W i.succ)).length
      (by intro a; simp),Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul (ih _ (fun i => h i.succ)) (h 0)

theorem sample_product {n : Nat} (W : CutsD Rat 3) (h : ∀ i, (W i).length+2 ≤ 2^(n+4)) :
    (samplePointsD W).length ≤ 2^(6*(n+4)) := by
  rw [show 6*(n+4)=(n+4)*2*3 by omega,Nat.pow_mul,Nat.pow_mul]
  exact tuple_count (fun i => samplesD (W i)) (fun i =>
    Nat.le_trans (sample_count _) (Nat.pow_le_pow_left (h i) 2))

theorem ranges (g : Program 3) {n : Nat} (h : ∀ i, formatCharge (g.input i) ≤ n)
    (i : Fin 3) :
    (walls g i).length + 2 ≤ 2^(n+4) ∧
    (windowD g.diagram.cuts a 1 i).length + 2 ≤ 2^(n+4) := by
  have r := rank_count (g.input i)
  have w := wall_count (g.input i) (g.lo i) (g.hi i)
  have m := Nat.pow_le_pow_right (n:=2) (by decide) (h i)
  have p : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
  simp only [walls,shiftedD,slideD,List.length_append,List.length_map,
    windowD,List.length_cons,Diagram.cuts,Program.diagram]
  rw [Nat.pow_add,show (2:Nat)^4=16 by decide]
  omega

theorem cube_count (g : Program 3) (a : VecD Rat 3) {n : Nat}
    (h : ∀ i, formatCharge (g.input i) ≤ n) :
    (samplePointsD (windowD g.diagram.cuts a 1)).length ≤ 2^(6*(n+4)) :=
  sample_product _ (fun i => (ranges (a:=a) g h i).2)

theorem graph_count (I : Instance) {n : Nat} (h : ∀ i, formatCharge (I.body.input i) ≤ n) :
    (vertices I).length ≤ 2^depthBound n := by
  have m := sample_product (n:=n) (walls I.body)
    (fun i => (ranges (a:=I.source) I.body h i).1)
  have p : 0 < (2:Nat)^(6*(n+4)) := Nat.pow_pos (by decide)
  rw [vertices,List.length_cons,List.length_cons,depthBound,Nat.pow_add,show (2:Nat)^2=4 by decide]
  omega

end Upper

end Endpoint
end Rails
end Unified
