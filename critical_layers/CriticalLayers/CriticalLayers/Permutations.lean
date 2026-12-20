import CriticalLayers.Realization

/-! Explicit, invertible, radius-independent coordinate permutations. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
variable {V J : Type} {n m : Nat} [DecidableEq V] [DecidableEq J]
variable {L : Layout V J n m} {G : Net V J} {i j k : V} {e : J}
variable {x y z : VecD K (n+m+1)} {r t u : K}

structure Perm (V : Type) where
  toFun : V → V
  inv : V → V
  left : ∀ x, inv (toFun x) = x
  right : ∀ x, toFun (inv x) = x

namespace Perm
variable {U : Type}
def symm (σ : Perm U) : Perm U := ⟨σ.inv,σ.toFun,σ.right,σ.left⟩
def identity (U : Type) : Perm U := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
def comp (σ τ : Perm U) : Perm U :=
  ⟨σ.toFun ∘ τ.toFun,τ.inv ∘ σ.inv,fun _ => by simp [σ.left,τ.left],
    fun _ => by simp [σ.right,τ.right]⟩

theorem inj (σ : Perm U) {a b : U} (e : σ.toFun a = σ.toFun b) : a=b := by
  simpa only [σ.left] using congrArg σ.inv e

@[simp] theorem inj_iff (σ : Perm U) (a b : U) : σ.toFun a = σ.toFun b ↔ a=b :=
  ⟨σ.inj,congrArg σ.toFun⟩

def onLeft (σ : Perm U) (J : Type) : Perm (U ⊕ J) :=
  ⟨Sum.map σ.toFun id,Sum.map σ.inv id,
    fun x => by cases x <;> simp [σ.left],fun x => by cases x <;> simp [σ.right]⟩

def exchange [DecidableEq U] (a b : U) : Perm U :=
  let f := fun x => if x=a then b else if x=b then a else x
  have e : ∀ x, f (f x) = x := by intro x; unfold f; grind
  ⟨f,f,e,e⟩

theorem exchange_first [DecidableEq U] (a b : U) : (exchange a b).toFun a = b := by
  simp [exchange]

def row (U : Type) {Y : Type} (σ : U → Perm Y) : Perm (U × Y) :=
  ⟨fun x => (x.1,(σ x.1).toFun x.2),fun x => (x.1,(σ x.1).inv x.2),
    fun x => by simp [Perm.left],fun x => by simp [Perm.right]⟩

def act {s : Nat} (σ : Perm (Fin s)) (x : VecD U s) : VecD U s := fun k => x (σ.inv k)

theorem act_apply {s : Nat} (σ : Perm (Fin s)) (x : VecD U s) (k : Fin s) :
    σ.act x (σ.toFun k) = x k := by simp [act,σ.left]

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem isometry {s : Nat} (σ : Perm (Fin s)) :
    Isometry (act (U:=K) σ) (act σ.symm) := by
  refine ⟨fun x => funext (act_apply σ x),fun x => funext (act_apply σ.symm x),?_,?_⟩
  · intro x y r
    exact ⟨fun h i => by simpa only [act_apply] using h (σ.toFun i),fun h i => h _⟩
  intro x y r
  exact ⟨fun h i => by simpa only [act_apply] using h (σ.toFun i),fun h i => h _⟩

end Perm

namespace Layout
variable (L : Layout V J n m) (σ : Perm V)
def shuffle (σ : Perm V) := L.pack 0 (fun i => L.X (σ.toFun i)) L.Y

theorem shuffle_inv (k : Fin (n+m+1)) : L.shuffle σ.symm (L.shuffle σ k) = k := by
  rcases L.split k with rfl|⟨i,rfl⟩|⟨j,rfl⟩ <;> simp [shuffle,Perm.symm,σ.left]

def axesPerm (σ : Perm V) : Perm (Fin (n+m+1)) :=
  ⟨L.shuffle σ,L.shuffle σ.symm,L.shuffle_inv σ,L.shuffle_inv σ.symm⟩

@[simp] theorem anchor_map : (L.axesPerm σ).toFun 0 = 0 := rfl
@[simp] theorem x_map (i : V) : (L.axesPerm σ).toFun (L.X i) = L.X (σ.toFun i) :=
  by simp [axesPerm,shuffle]
@[simp] theorem y_map (j : J) : (L.axesPerm σ).toFun (L.Y j) = L.Y j := by simp [axesPerm,shuffle]

@[simp] theorem anchor_move {U : Type} (x : VecD U (n+m+1)) : (L.axesPerm σ).act x 0 = x 0 := rfl
@[simp] theorem x_move {U : Type} (x : VecD U (n+m+1)) (i : V) :
    (L.axesPerm σ).act x (L.X i) = x (L.X (σ.inv i)) :=
  congrArg x (L.x_map σ.symm i)
@[simp] theorem y_move {U : Type} (x : VecD U (n+m+1)) (j : J) :
    (L.axesPerm σ).act x (L.Y j) = x (L.Y j) :=
  congrArg x (L.y_map σ.symm j)

end Layout
end Station
end CriticalLayers
