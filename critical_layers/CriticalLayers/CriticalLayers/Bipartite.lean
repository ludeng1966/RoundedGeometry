import CriticalLayers.PhysicalStation

/-! A complete bipartite set of potential channels. At threshold every
left vertex chooses one right vertex, including in the padded and
interior variants. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring Margin
namespace Station
variable {P Q J : Type} [DecidableEq P] [DecidableEq Q] [DecidableEq J]
variable {n m d : Nat} {f : P → Q} {G : Net (P ⊕ Q) J} {r : K}

def cross : (P ⊕ Q) → (P ⊕ Q) → Prop
  | .inl _, .inr _ | .inr _, .inl _ => True
  | _, _ => False

def colour (f : P → Q) : P ⊕ Q → Q := Sum.elim f id

def directed (A : Deck P n) (B : Deck Q m) : List ((P ⊕ Q) × (P ⊕ Q)) :=
  pairs (A.all.map Sum.inl) (B.all.map Sum.inr) ++ pairs (B.all.map Sum.inr) (A.all.map Sum.inl)

omit [DecidableEq P] [DecidableEq Q] in
theorem directed_iff (A : Deck P n) (B : Deck Q m) (i j : P ⊕ Q) :
    (i,j) ∈ directed A B ↔ cross i j := by
  cases i <;> cases j <;> simp [directed,mem_pairs,cross,A.full,B.full]

omit [DecidableEq P] [DecidableEq Q] in
theorem directed_once (A : Deck P n) (B : Deck Q m) : (directed A B).Nodup := by
  have l : (A.all.map (Sum.inl : P → P ⊕ Q)).Nodup := nodup_image A.once (by grind)
  have k : (B.all.map (Sum.inr : Q → P ⊕ Q)).Nodup := nodup_image B.once (by grind)
  apply List.nodup_append.mpr
  refine ⟨pairs_once l k,pairs_once k l,?_⟩
  rintro ⟨i,j⟩ h _ b rfl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp (mem_pairs.mp h).1
  have := (mem_pairs.mp b).1
  simp at this

omit [DecidableEq P] [DecidableEq Q] in
theorem directed_size (A : Deck P n) (B : Deck Q m) :
    (directed A B).length = 2*(n*m) := by
  rw [directed,List.length_append,pairs_length,pairs_length,List.length_map,List.length_map,
    B.size,A.size,Nat.mul_comm m n]
  omega

omit [DecidableEq P] [DecidableEq Q] in
theorem cross_ne {i j : P ⊕ Q} (h : cross i j) : i ≠ j := by
  cases i <;> cases j <;> simp [cross] at *

omit [DecidableEq P] [DecidableEq Q] in
theorem cross_rev {i j : P ⊕ Q} (h : cross i j) : cross j i := by
  cases i <;> cases j <;> simp [cross] at *

def floorNet (A : Deck P n) (B : Deck Q m) (f : P → Q) : Net (P ⊕ Q) (Fin 1) where
  arrows := directed A B
  nodup := directed_once A B
  different := fun i j h => cross_ne ((directed_iff A B i j).mp h)
  reverse := fun i j h => (directed_iff A B j i).mpr (cross_rev ((directed_iff A B i j).mp h))
  port := fun _ _ => 0
  symmetric := fun _ _ _ => rfl
  inside := false
  marked := fun i j => decide (colour f i = colour f j)
  shared := by intro i j _; simp [eq_comm]
  phase := fun _ => false

def floorLayout (A : Deck P n) (B : Deck Q m) : Layout (P ⊕ Q) (Fin 1) (n+m) 1 :=
  ⟨A.sum B,Deck.fin 1⟩

def edgePort (p : P) (q : Q) : P ⊕ Q → P ⊕ Q → (P × Q)
  | .inl i, .inr j | .inr j, .inl i => (i,j)
  | _,_ => (p,q)

def phaseNet (A : Deck P n) (B : Deck Q m) (p : P) (q : Q) (f : P → Q) :
    Net (P ⊕ Q) (P × Q) where
  arrows := directed A B
  nodup := directed_once A B
  different := fun i j h => cross_ne ((directed_iff A B i j).mp h)
  reverse := fun i j h => (directed_iff A B j i).mpr (cross_rev ((directed_iff A B i j).mp h))
  port := edgePort p q
  symmetric := by intro i j _; cases i <;> cases j <;> rfl
  inside := true
  marked := fun _ _ => false
  shared := fun _ _ _ => rfl
  phase := fun e => decide (f e.1 = e.2)

def phaseLayout (A : Deck P n) (B : Deck Q m) : Layout (P ⊕ Q) (P × Q) (n+m) (n*m) :=
  ⟨A.sum B,A.prod B⟩

structure Fans (G : Net (P ⊕ Q) J) (f : P → Q) : Prop where
  edges : ∀ i j, (i,j) ∈ G.arrows ↔ cross i j
  live : ∀ i j, cross i j → (G.live i j = true ↔ colour f i = colour f j)

omit [DecidableEq P] in
theorem floor_fans (A : Deck P n) (B : Deck Q m) (f : P → Q) :
    Fans (floorNet A B f) f :=
  ⟨directed_iff A B,fun i j _ => by simp [Net.live,floorNet]⟩

omit [DecidableEq P] in
theorem phase_fans (A : Deck P n) (B : Deck Q m) (p : P) (q : Q) (f : P → Q) :
    Fans (phaseNet A B p q f) f := by
  refine ⟨directed_iff A B,?_⟩
  intro i j h
  cases i <;> cases j <;> simp [cross,Net.live,phaseNet,edgePort,colour,eq_comm] at *

end Station
end CriticalLayers
