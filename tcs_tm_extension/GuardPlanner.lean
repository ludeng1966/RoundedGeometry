import GuardBuild

namespace Wiring.Phase.Guards.Input
open Rank DAG
variable {g : Input} {a n d k e t p : Nat} {S : List Nat}

def coarsest (e : Nat) : List Nat → Nat
  | [] => e
  | x::xs => max x (coarsest e xs)

theorem coarsest_ok (e : Nat) (S : List Nat) :
    let t := coarsest e S
    e ≤ t ∧ (∀ x ∈ S, x ≤ t) ∧ (t = e ∨ t ∈ S) := by
  induction S with
  | nil => simp [coarsest]
  | cons x xs ih =>
    obtain ⟨l,b,m⟩ := ih
    simp only [coarsest]
    refine ⟨by omega,?_,?_⟩
    · intro v h
      rcases List.mem_cons.mp h with rfl|u
      · omega
      have := b v u; omega
    by_cases h : coarsest e xs ≤ x
    · exact .inr (by rw [Nat.max_eq_left h]; simp)
    rw [Nat.max_eq_right (by omega)]
    exact m.imp_right (List.mem_cons_of_mem x)

def recurse (g : Input) (k e : Nat) : Nat → List Nat → Nat → Nat → Plan g.Table
  | 0, _, a, n => repeatPlan (g:=g) k 2 g.raw a n
  | d+1, S, a, n =>
    let t := coarsest e S
    let part := if t ≤ e+1 then g.raw
      else g.subdivide (t-1) (g.recurse k e d (S.erase t))
    repeatPlan (g:=g) k (periodSteps e t) part a n

theorem Good.more {b c : Nat} {P : Plan g.Table} (h : g.Good b a n P)
    (w : b ≤ c) : g.Good c a n P := ⟨h.1,Nat.le_trans h.2 w⟩

theorem recurse_ok (clean : g.Clean a n e) (cov : g.Covers a n e S)
    (cap : S.length ≤ d) (w : n < 2^k) :
    g.Good (budget k d) a n (g.recurse k e d S a n) := by
  induction d generalizing a n S with
  | zero =>
    have eq : S=[] := List.eq_nil_of_length_eq_zero (by omega)
    have per := clean.periodic cov (Nat.le_refl e) (by simp [eq])
    rw [show periodSteps e e=2 by simp [periodSteps]] at per
    rw [recurse,budget]
    exact (repeat_ok (cost:=14) w (by decide) per
      (fun i j _ _ small => g.raw_ok _ (by omega))).more (by omega)
  | succ d ih =>
    obtain ⟨l,b,m⟩ := coarsest_ok e S
    have per := clean.periodic cov l b
    rw [recurse,budget]
    apply Good.more (b:=2*(35*(budget k d+4))+2*k+1) _ (by omega)
    apply repeat_ok w (period_pos _ _) per
    intro i j left right short
    have inside := clean.sub left right
    have sub := cov.sub clean left right
    generalize eq : coarsest e S = t at *
    by_cases h : t ≤ e+1
    · rw [ite_eq_left h]
      have le : periodSteps e t ≤ 4 := by
        rcases (show t-e = 0 ∨ t-e = 1 by omega) with z|z <;> simp [periodSteps,z]
      exact (g.raw_ok _ (by omega)).more (by omega)
    rw [ite_eq_right h]
    have present := m.resolve_left (by omega)
    have len : (S.erase t).length ≤ d := by rw [List.length_erase_of_mem present]; omega
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
    apply subdivide_ok
    · rw [inside.diff (by omega) (by omega)]
      exact width l short
    intro x y x0 y1 tie
    have group := inside.sub x0 y1
    apply ih group _ len (by omega)
    exact lose_top group (sub.sub inside x0 y1) (by omega) tie

def segment (g : Input) (k d a n : Nat) :=
  g.recurse k (level g.fmt (g.anchor a)) d (g.levelsAt a n) a n

def build (g : Input) (n : Nat) :=
  let rs := g.runs n
  let k := steps n
  let d := g.height rs
  if 2*n ≤ rs.length*(2*(2*k+281)*70^d+4) then g.raw 0 n
  else g.assemble (g.segment k d) rs

theorem build_ok (g : Input) (n : Nat) :
    (g.build n).trace = g.word 0 n ∧
    (g.build n).cost ≤ min (2*n) ((g.runs n).length*(2*(2*steps n+281)*70^(g.D n)+4)) := by
  have h := g.score_bound n
  obtain ⟨_,eq,rs⟩ := g.partition_ok g.score (fun _ _ l => (g.order l).1)
    (g.runBound n) 0 n (by rw [Nat.zero_add]; omega)
  have parts (r) (m : r ∈ g.runs n) : g.Good (budget (steps n) (g.D n)) r.start r.seams
      (g.segment (steps n) (g.D n) r.start r.seams) := by
    obtain ⟨_,le,ok⟩ := rs r m
    exact recurse_ok (clean_of_equal ok) (active_levels g _ _).2.2
      (((g.height_iff (g.runs n) _).mp (Nat.le_refl _)) _ m)
      (Nat.lt_of_le_of_lt (by omega) (Nat.lt_log2_self (n:=n)))
  obtain ⟨trace,cost⟩ := g.assemble_ok _ _ parts
  have upper := Nat.le_trans cost (Nat.mul_le_mul_left (g.runs n).length
    (Nat.add_le_add_right (budget_bound (steps n) (g.D n)) 4))
  simp only [build,show g.height (g.runs n) = g.D n from rfl]
  split
  · obtain ⟨a,b⟩ := Plan.direct_ok (g.word 0 n)
    rw [word_length] at b
    exact ⟨a,by unfold raw; omega⟩
  exact ⟨trace.trans eq,by omega⟩

theorem run_build {β : Type} (g : Input) (n : Nat) (value : List g.Table → β) (op : β → β → β)
    (append : ∀ s t, value (s++t) = op (value s) (value t)) :
    (g.build n).run (value []) (fun a => value [a]) op = value (g.word 0 n) := by
  rw [Plan.run_ok value op append,(g.build_ok n).1]

end Wiring.Phase.Guards.Input
