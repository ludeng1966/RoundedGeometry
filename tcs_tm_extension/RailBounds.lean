import RailTable

/-! Explicit bounds on the current control record. The bound is
polynomial in the length of the original word, independently of the
number of pending frames on the stack. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Unified.Rails.Endpoint RN Wiring.Phase Wiring.Phase.Guards Wiring.Phase.Guards.Front
namespace Rail
variable {I : X → Instance} {J : Instance} {σ : Bool} {φ : X → Rank.Format}
variable {ax ay : Fin 3} {z t : X → Int} {d : X → Rat} {U : X → Unified.Gate 3}
variable {L : X → Rule} {r₁ r₂ : (x : X) → Row (I x)}
open Input
variable {S T : X → List Nat} {U₁ U₂ : X → List Run} {l : X → Run}
variable {label : X → Nat → Nat} {k₁ k₂ : X → Nat} {τ : X → Run × List Run}
open Return
namespace Engine
variable {B : X → Book} {K : Book} {p q : (x : X) → Cell (B x)}
variable {s : Book} {α β : Cell s} {a₀ e₀ d₀ t₀ : Nat} {A : List Nat}
variable {R : List Run} {pre : Word}

def levelsCap (n : Nat) := 4*n * (2*(n+1)+1)
def unitSize (n : Nat) := 100+4*n+Border.cellCap n (2*n+3)+
  listSpace (n+1) (Cost.runMax n+35)+levelsCap n+runSpace (n+1)
def capacity (w : Word) := 100*unitSize w.length

theorem runMaxSmall (u : Small μ f) : Small μ (fun x => Cost.runMax (f x)) :=
  ((((Small.const 2).mul u).add (.const 6)).add
    (u.mul ((Small.const 14).mul (((Small.const 4).mul u).add (.const 14))))).add (.const 12)

theorem capacity_small : Small List.length (fun w : Word => capacity w) := by
  have b := Small.base (fun w : Word => w.length)
  have k := b.add (.const 1)
  have d := (Small.const 4).mul b
  have l := d.mul (((Small.const 2).mul k).add (.const 1))
  have v := Border.cellsSmall b (((Small.const 2).mul b).add (.const 3))
  have r := listSmall k ((runMaxSmall b).add (.const 35))
  exact (Small.const 100).mul ((((((Small.const 100).add d).add v).add r).add l).add (runSmall k))

theorem width_base (s : Book) : 100+4*s.word.length≤unitSize s.word.length := by
  unfold unitSize;omega

theorem cap_increases {a b k : Nat} (h : a≤b) : Border.cellCap a k ≤ Border.cellCap b k := by
  unfold Border.cellCap Border.relationCap
  have t := Nat.mul_le_mul
    (Nat.pow_le_pow_left (show 2*a+2≤2*b+2 by omega) 2)
    (show 2*(3*(a+2)+1)+1≤2*(3*(b+2)+1)+1 by omega)
  omega

theorem data_width (h : Border.Short α) : (data s α).length ≤ unitSize s.word.length := by
  apply Nat.le_trans (Border.cellWidth h (bits s.word))
  apply Nat.le_trans (cap_increases (Nat.le_of_lt (Cost.rows_le s.decoded)))
  unfold bits unitSize;omega

theorem index_width (h : j≤lengthY s.obj) : (binary j).length ≤ unitSize s.word.length := by
  have := binary_bound (Nat.lt_of_le_of_lt h (Cost.y_bound s.decoded s.ok).2)
  have := width_base s
  omega

def Few (s : Book) (R : List Run) :=
  R.length ≤ Cost.runMax s.word.length+35 ∧ Within (H s.obj) R

theorem Few.tail {z : Run} (b : Few s (z::R)) : Few s R :=
  ⟨Nat.le_trans (Nat.le_succ _) b.1,fun i e => b.2 i (List.mem_cons_of_mem _ e)⟩

theorem Few.width (b : Few s R) : (block runWord R).length ≤ unitSize s.word.length := by
  have := list_width b.2 (Cost.y_bound s.decoded s.ok).1 b.1
  unfold unitSize;omega

theorem run_size {z : Run} (b : Inside (H s.obj) z) :
    (runWord z).length ≤ unitSize s.word.length := by
  have v := (Cost.y_bound s.decoded s.ok).1
  have := run_width (t:=z) (k:=s.word.length+1) (by unfold Inside at b;omega)
  unfold unitSize;omega

def Admissible (s : Book) (e d : Nat) (S : List Nat) :=
  e ≤ s.word.length+1 ∧ d≤4*s.word.length ∧ S.Nodup ∧
    S.length≤4*s.word.length ∧ ∀ t ∈ S, t≤s.word.length+1

theorem Admissible.top (a : Admissible s e₀ d₀ A) : coarsest e₀ A ≤ s.word.length+1 := by
  rcases (coarsest_ok e₀ A).2.2 with h|h
  · rw [h];exact a.1
  exact a.2.2.2.2 _ h

theorem Admissible.next (a : Admissible s e₀ (d₀+1) A) (t : Nat) :
    Admissible s e₀ d₀ (A.erase t) :=
  ⟨a.1,Nat.le_trans (Nat.le_succ _) a.2.1,a.2.2.1.erase _,
    Nat.le_trans List.erase_sublist.length_le a.2.2.2.1,
    fun _ m => a.2.2.2.2 _ (List.erase_sublist.subset m)⟩

theorem Admissible.width (a : Admissible s e₀ d₀ A) :
    (block unary A).length ≤ unitSize s.word.length := by
  have b : (block unary A).length ≤ levelsCap s.word.length :=
    Nat.le_trans (Block.bound unary A (n:=s.word.length+1)
      (fun i m => by rw [unary_len];exact a.2.2.2.2 i m)) (Nat.mul_le_mul_right _ a.2.2.2.1)
  unfold unitSize;omega

theorem starting (s : Book) (h : a₀+n≤H s.obj) :
    let g := extract s.obj
    Admissible s (level g.fmt (g.anchor a₀)) (Cost.depth s.obj) (g.levelsAt a₀ n) := by
  have e := Cost.block_limit (F:=fmt s.obj) (Upper.read_charge s.decoded 0)
    (Cost.anchor_width s.ok (j:=a₀) (by unfold lengthY;omega))
  have b := Cost.levels_le (extract s.obj) a₀ n
  rw [(Front.size s.ok).1] at b
  refine ⟨?_,Cost.depth_le s.decoded s.ok,(active_levels ..).1,
    Nat.le_trans b (Nat.mul_le_mul_left _ (Nat.le_of_lt (Cost.rows_le s.decoded))),
      fun _ m => Cost.level_width s.decoded s.ok m⟩
  change (kRank s.obj a₀).natAbs / Rank.B (fmt s.obj) - 1 ≤ _
  omega

end Engine
end Rail
end Uniform
