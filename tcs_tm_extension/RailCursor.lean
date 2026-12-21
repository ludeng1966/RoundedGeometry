import RailLevels

/-! An iterative realization of partitionBy. The pending state is one
run-shaped record, followed by the finite list of completed runs. -/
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

def Inside (n : Nat) (r : Run) := r.start + r.seams + r.next.toNat ≤ n
def Within (n : Nat) (R : List Run) := ∀ r ∈ R, Inside n r

def cursor (a n : Nat) : Run × List Run := (⟨a,n,true⟩,[])

def move (v : Run × List Run) (m : Nat) : Run × List Run :=
  let j := v.1
  let b := decide (m<j.seams)
  if j.next then
    (⟨j.start+m+b.toNat,j.seams-m-b.toNat,b⟩,v.2++[⟨j.start,m,b⟩])
  else v

def advance (p : Nat → Nat) (v : Run × List Run) :=
  move v (seekBy p v.1.start v.1.seams).1

def walk (p : Nat → Nat) (v : Run × List Run) : Nat → Run × List Run
  | 0 => v
  | j+1 => advance p (walk p v j)

theorem walking (p : Nat → Nat) (v : Run × List Run) (j : Nat) :
    walk p v (j+1)=walk p (advance p v) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [walk,ih];rfl

def Rising (p : Nat → Nat) := ∀ i j,i≤j → p i≤p j

theorem finish_walk {p : Nat → Nat} (h : Rising p) (v : Run × List Run) (j : Nat) :
    (walk p v j).2=v.2++(if v.1.next then partitionBy p j v.1.start v.1.seams else []) := by
  induction j generalizing v with
  | zero => simp [walk,partitionBy]
  | succ j ih =>
    rw [walking,ih]
    rcases v with ⟨⟨a,n,b⟩,L⟩
    cases b
    · simp [advance,move]
    have l := (seek_ok p h a n).1
    rcases Nat.lt_or_eq_of_le l with t|t <;> simp [advance,move,partitionBy,t]

theorem walk_read {p : Nat → Nat} (h : Rising p) (a n j : Nat) :
    (walk p (cursor a n) j).2=partitionBy p j a n := by
  simp [finish_walk h,cursor]

theorem walk_bound {p : Nat → Nat} (h : Rising p) (a n j : Nat) :
    let t := walk p (cursor a n) j
    t.1.start+t.1.seams ≤ a+n ∧ t.2.length≤j ∧ Within (a+n) t.2 := by
  induction j with
  | zero => simp [walk,cursor,Within]
  | succ j ih =>
    rw [walk]
    generalize walk p (cursor a n) j = t at ih ⊢
    obtain ⟨u,b,r⟩ := ih
    rcases t with ⟨⟨s,l,v⟩,T⟩
    cases v
    · simp [advance,move,u,Nat.le_trans b (Nat.le_succ _),r]
    let m := (seekBy p s l).1
    have z : m≤l := (seek_ok p h _ _).1
    change s+l≤a+n at u
    change T.length≤j at b
    change Within (a+n) T at r
    have bound : s+m+(decide (m<l)).toNat ≤ a+n := by
      by_cases w : m<l <;> simp [w] <;> omega
    have rel : s+m+(decide (m<l)).toNat+(l-m-(decide (m<l)).toNat) ≤ a+n := by omega
    refine ⟨rel,by simpa [advance,move] using b,?_⟩
    intro q eq
    change q ∈ T++[⟨s,m,decide (m<l)⟩] at eq
    rcases List.mem_append.mp eq with k|k
    · exact r q k
    rw [List.mem_singleton.mp k]
    exact bound

theorem partition_bound {p : Nat → Nat} (h : Rising p) (a n k : Nat) :
    (partitionBy p k a n).length≤k ∧ Within (a+n) (partitionBy p k a n) :=
  walk_read h a n k ▸ (walk_bound h a n k).2

end Rail
end Uniform
