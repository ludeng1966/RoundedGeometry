import Unified.PromiseQBase

/-! Clause construction. Every index belongs to a child block, refers
to the surrounding context or names the activation of this subformula. -/
open Wiring
namespace Unified
namespace Rails
namespace Endpoint
namespace Q
open Source

abbrev Env := Nat → Nat
def slots : Tree → Nat
  | .bit _ | .ref _ => 0
  | .neg t => slots t
  | .join _ l r => slots l + slots r + 2
  | .quant _ t => slots t + 1

def order (s : Bool) : Tree → List Bool
  | .bit _ | .ref _ => []
  | .neg t => order (!s) t
  | .join _ l r => order s l ++ order s r ++ [false,false]
  | .quant u t => order s t ++ [phase s u]

theorem arity (s : Bool) (t : Tree) : (order s t).length = slots t := by
  induction t generalizing s <;> simp only [order,slots,List.length_nil,List.length_cons,List.length_append, *]

def unitRow (p : Lit) : Clause := (p,p,p)
def impliesRow (j : Nat) (l : Lit) : Clause := ((j,false),l,l)

def gate (c : Bool) (p x y : Nat) : List Clause :=
  if c then [impliesRow p (x,true),impliesRow p (y,true)]
  else [((p,false),(x,true),(y,true))]

def rows (i p : Nat) (e : Env) (s : Bool) : Tree → List Clause
  | .bit b => if b=s then [] else [unitRow (p,false)]
  | .ref j => [impliesRow p (e j,s)]
  | .neg t => rows i p e (!s) t
  | .join c l r =>
    let x := i+slots l+slots r
    rows i x e s l ++ rows (i+slots l) (x+1) e s r ++ gate (phase s c) p x (x+1)
  | .quant _ t => rows i p (push (i+slots t) e) s t

theorem cost (t : Tree) (i p : Nat) (e : Env) (s : Bool) :
    slots t ≤ 2*size t ∧ (rows i p e s t).length ≤ 2*size t := by
  induction t generalizing i p e s with
  | bit => simp [slots,rows,size]; split <;> simp
  | ref => simp [slots,rows,size]
  | neg _ ih => rw [size,slots,rows]; have := ih i p e (!s); omega
  | join c l r a b =>
    have := a i (i+slots l+slots r) e s
    have := b (i+slots l) (i+slots l+slots r+1) e s
    simp only [size,slots,rows,List.length_append,gate]
    split <;> simp only [List.length_cons,List.length_nil] <;> omega
  | quant _ t ih =>
    rw [size,slots,rows]
    have := ih i p (push (i+slots t) e) s
    omega

def InRow (P : Nat → Prop) (c : Clause) := P c.1.1 ∧ P c.2.1.1 ∧ P c.2.2.1
def Uses (P : Nat → Prop) (w : List Clause) := ∀ c ∈ w, InRow P c

theorem names {P : Nat → Prop} (t : Tree) {i p : Nat} {e : Env} {s : Bool}
    (u : ∀ j, i ≤ j → j < i+slots t → P j) (g : P p) (v : ∀ j, P (e j)) :
    Uses P (rows i p e s t) := by
  induction t generalizing i p e s with
  | bit b =>
    rw [rows]
    split <;> simp [Uses,InRow,unitRow,g]
  | ref j => simp [rows,Uses,InRow,impliesRow,g,v]
  | neg t ih => rw [rows]; exact ih u g v
  | quant _ t ih =>
    rw [rows]; rw [slots] at u
    apply ih (fun _ a b => u _ a (by omega)) g
    rintro (_|j)
    · exact u _ (by simp [push]) (by simp [push])
    exact v j
  | join c l r a b =>
    rw [slots] at u
    let x := i+slots l+slots r
    have hx : P x := u _ (by unfold x; omega) (by unfold x; omega)
    have hy : P (x+1) := u _ (by unfold x; omega) (by unfold x; omega)
    intro z m
    rw [rows,List.mem_append,List.mem_append] at m
    rcases m with (h|h)|h
    · exact a (i:=i) (s:=s) (fun _ l r => u _ l (by omega)) hx v _ h
    · exact b (i:=i+slots l) (s:=s) (fun _ l r => u _ (by omega) (by omega)) hy v _ h
    change z ∈ gate _ p x (x+1) at h
    unfold gate at h
    split at h <;> simp at h
    · rcases h with rfl|rfl <;> simp [InRow,impliesRow,g,hx,hy]
    rw [h]; exact ⟨g,hx,hy⟩

theorem cnf_fixed {i n : Nat} {w : List Clause} (h : Uses (Out i n) w) :
    Fixed i n (cnf w) := by
  intro j l r a b
  have d (v : Lit) (m : Out i n v.1) : test v (assign a j b) = test v a := by
    have ne : v.1 ≠ j := by unfold Out at m; omega
    simp [test,assign,ne]
  have E (c : Clause) (mem : c ∈ w) : sat c (assign a j b) ↔ sat c a := by
    obtain ⟨x,y,z⟩ := h c mem
    rw [sat,sat,d _ x,d _ y,d _ z]
  exact ⟨fun u c k => (E c k).mp (u c k),fun u c k => (E c k).mpr (u c k)⟩

theorem gate_sat (u : Bool) (p x y : Nat) (a : Assignment) :
    cnf (gate u p x y) a ↔ (a p → op u (a x) (a y)) := by
  cases u <;> simp [cnf,gate,sat,test,sign,impliesRow,op] <;> grind

theorem cnf_append (w z : List Clause) :
    cnf (w++z) = fun a => cnf w a ∧ cnf z a := by
  funext a
  apply propext
  constructor
  · exact fun h => ⟨fun c m => h c (List.mem_append_left _ m),
      fun c m => h c (List.mem_append_right _ m)⟩
  rintro ⟨h,k⟩ c u
  exact (List.mem_append.mp u).elim (h c) (k c)

end Q


end Endpoint
end Rails
end Unified
