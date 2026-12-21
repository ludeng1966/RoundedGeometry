import WriterGrid

/-! The full writer starts from the empty table and reads only
the original word. It uses the same small or compressed branch selected
by the cost comparison on the decoded instance. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Unified.Rails.Endpoint RN Wiring.Phase Wiring.Phase.Guards Wiring.Phase.Guards.Front
open Return Uniform.Rail Uniform.Rail.Engine Wiring.Phase.Slices Input
namespace Writer
variable {K I J L M N A D : X → Nat} {T U : Graph.Table} {addr : Nat}
variable {q y z z₁ z₂ w₀ : Word} {α : X → Action} {B : X → Book} {s : Book}
variable {R : List Run} {pre : Word} {j₀ i₀ a₀ e₀ d₀ t₀ : Nat} {A₀ : List Nat}
variable {r₀ : Run} {σ : Bool} {α₀ : Action}
open DAG
variable {u₀ v₀ v₁ v₂ : Word} {α₁ : Type} {p q₁ : Plan α₁} {c₀ : Schedule}
open Cursor
variable {c l r₁ r₂ : Cursor}
variable {parts : Nat → Nat → Plan (Letter s.obj)} {bill : Nat → Nat → Nat}

theorem recurse_run (s : Book) (e d : Nat) (S : List Nat)
    (v : Admissible s e d S) :
    Program s (recur e d S) ((extract s.obj).recurse (Guards.steps (H s.obj)) e d S)
      ((extract s.obj).jobs e d S) := by
  induction d generalizing S with
  | zero =>
    refine ⟨v.thin,fun a n b => ?_⟩
    have q := dive_ok false s.word e 0 S v.2.2.1 a n
    rw [dive,ite_eq_left rfl] at q
    rw [recurse,jobs]
    exact (direct s).powered (v.thin.fits (Nat.le_trans b (Nat.le_max_right ..))) q b
  | succ d ih =>
    refine ⟨v.thin,fun a n b => ?_⟩
    have q := dive_ok false s.word e (d+1) S v.2.2.1 a n
    rw [dive,ite_eq_right (Nat.succ_ne_zero d),Nat.add_sub_cancel] at q
    have m := v.thin.fits (Nat.le_trans b (Nat.le_max_right ..))
    rw [recurse,jobs]
    dsimp only [nextPre] at q ⊢
    by_cases l : coarsest e S ≤ e+1
    · simp only [ite_eq_left l] at q ⊢
      exact (direct s).powered m q b
    simp only [ite_eq_right l] at q ⊢
    have w := v.next (coarsest e S)
    have c := w.grid (t₀:=coarsest e S-1) (by have := v.top;omega)
    exact ((ih _ w).grid c).powered m q b

theorem segments (s : Book) :
    let g := extract s.obj
    Program s segment (g.segment (Guards.steps (H s.obj)) (Cost.depth s.obj))
      (g.segmentJobs (Cost.depth s.obj)) := by
  refine ⟨segmentThin s,fun a n b => ?_⟩
  have p := recurse_run s _ _ _ (starting s b)
  have z := Draw.relay ((segmentThin s).fits (Nat.le_trans b (Nat.le_max_right ..)))
    (segment_ok false s a n b) (p.2 _ _ b)
  exact z.more (by unfold segmentJobs;omega)

theorem root_draw (s : Book) (h : H s.obj≠0) :
    Draw s (rootJob s.obj) (plan s.obj) (16*(plan s.obj).cost+5) := by
  rw [rootJob,ite_eq_right h,plan,ite_eq_right h]
  let g := extract s.obj
  let n := H s.obj
  have m := g.compiler_fit n
  have p : Draw s (if 2*n≤Cost.goalCost s.obj then callOn Engine.scan 0 n else group segment (g.runs n))
      (g.build n) (4*g.compilerJobs n+1) := by
    have a : 0+n≤H s.obj := by unfold n;omega
    by_cases w : 2*n ≤ Cost.goalCost s.obj
    · rw [ite_eq_left w,build,compilerJobs]
      dsimp only
      erw [ite_eq_left w,ite_eq_left w]
      exact ((direct s).2 0 n a).more (Nat.le_add_right ..)
    rw [ite_eq_right w,build,compilerJobs]
    dsimp only
    erw [ite_eq_right w,ite_eq_right w]
    exact (segments s).grouped (rootFew s)
  exact p.more (by change 4*g.compilerJobs n+1≤16*(g.build n).cost+5;omega)

def stream (w : Word) := (circuitStream w).getD []

theorem stream_ok (s : Book) :
    stream s.word=(Cursor.start.run (plan s.obj)).stream s := by
  rw [stream,circuitStream,(circuit_read s.decoded s.ok).1];rfl

theorem accepted (s : Book) : Trace s [] [] [] (stream s.word) (effort s.word) := by
  by_cases h : H s.obj=0
  · rw [stream_ok,effort_ok,plan,ite_eq_left h,run_leaf,load_stream]
    exact ((start_single s h).leaf (Nat.zero_le _) (Cursor.start.stream s)).more (by omega)
  have a := start_long s h
  have b := Cursor.root s
  have e := (root_draw s h).2 Cursor.start b
  have r := (discard_step s.word _).silent (discard_width b.result)
    ((Cursor.start.run (plan s.obj)).stream s)
  rw [stream_ok,effort_ok]
  exact (a.invokeOnly (Nat.zero_le _) e r).more (by omega)

theorem rejected (h : valid w₀=false) : stream w₀=[] := by
  rw [stream,circuitStream,(circuit_reject w₀).mpr (Engine.rejected h)];rfl

theorem total (w : Word) : Spool.Trace (table false) (table true) w (capacity w)
    [] [] [] (stream w) (effort w) := by
  cases h : valid w with
  | false =>
    have p := start_fail w h
    rw [rejected h,effort,h]
    exact .leaf (z:=[]) (Nat.zero_le _) p.1 p.2
  | true => exact accepted ⟨w,Engine.read w,(valid_read h).1,(valid_read h).2⟩

end Writer
end Uniform
