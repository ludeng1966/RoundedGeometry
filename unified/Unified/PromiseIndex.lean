import Unified.PromiseHeader

/-! Random access to the existing sample families. Only length and
membership matter. Repetitions are harmless and no array is built. -/
open Lean.Grind Std RN
namespace Unified
namespace Rails
namespace Endpoint
namespace Upper

open Wiring
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {V : CutsD Rat 3} {a b : VecD Rat 3}

variable {α β γ : Type}

structure View (α : Type) where
  size : Nat
  fetch : Nat → α

namespace View

def Gives (v : View α) (l : List α) :=
  v.size = l.length ∧ (∀ a, a ∈ l ↔ ∃ i, i < v.size ∧ v.fetch i = a)

variable {v : View α} {u : View β} {w : View α} {l m : List α} {r : List β}

def cons (a : α) (v : View α) : View α :=
  ⟨v.size+1,fun i => if i=0 then a else v.fetch (i-1)⟩

def cat (v w : View α) : View α :=
  ⟨v.size+w.size,fun i => if i<v.size then v.fetch i else w.fetch (i-v.size)⟩

def map (f : α → β) (v : View α) : View β := ⟨v.size,fun i => f (v.fetch i)⟩

def cross (v : View α) (u : View β) (f : α → β → γ) : View γ :=
  ⟨v.size*u.size,fun k => f (v.fetch (k/u.size)) (u.fetch (k%u.size))⟩

def range (n : Nat) : View Nat := ⟨n,id⟩

theorem range_spec (n : Nat) : (range n).Gives (List.range n) := by
  simp [Gives,range]

theorem Gives.has (g : v.Gives l) {i : Nat} (h : i < v.size) : v.fetch i ∈ l :=
  (g.2 _).mpr ⟨_,h,rfl⟩

theorem Gives.cons (g : v.Gives l) (a : α) : (v.cons a).Gives (a::l) := by
  refine ⟨by simp [View.cons,g.1],?_⟩
  intro b
  rw [List.mem_cons,g.2]
  constructor
  · rintro (rfl|⟨i,h,rfl⟩)
    · exact ⟨0,Nat.zero_lt_succ _,rfl⟩
    exact ⟨i+1,Nat.succ_lt_succ h,rfl⟩
  rintro ⟨i,u,rfl⟩
  cases i with
  | zero => exact .inl rfl
  | succ i => exact .inr ⟨i,Nat.lt_of_succ_lt_succ u,rfl⟩

theorem Gives.cat (g : v.Gives l) (h : w.Gives m) : (v.cat w).Gives (l++m) := by
  refine ⟨by simp [View.cat,g.1,h.1],?_⟩
  intro a
  rw [List.mem_append,g.2,h.2]
  simp only [View.cat]
  constructor
  · rintro (⟨i,u,rfl⟩|⟨j,t,rfl⟩)
    · exact ⟨i,by omega,ite_eq_left u⟩
    exact ⟨v.size+j,by omega,by rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]⟩
  rintro ⟨i,u,rfl⟩
  split
  · exact .inl ⟨i,by assumption,rfl⟩
  exact .inr ⟨i-v.size,by omega,rfl⟩

theorem Gives.map (g : v.Gives l) (f : α → β) : (v.map f).Gives (l.map f) := by
  refine ⟨by simp [View.map,g.1],?_⟩
  intro b
  rw [List.mem_map]
  constructor
  · rintro ⟨a,m,rfl⟩
    obtain ⟨i,h,rfl⟩ := (g.2 _).mp m
    exact ⟨i,h,rfl⟩
  rintro ⟨i,h,rfl⟩
  exact ⟨_,g.has h,rfl⟩

theorem Gives.cross (g : v.Gives l) (h : u.Gives r) (f : α → β → γ) :
    (v.cross u f).Gives (l.flatMap fun a => r.map (f a)) := by
  refine ⟨?_,?_⟩
  · rw [flat_size _ _ r.length (by intro a; simp)]
    simp only [View.cross,g.1,h.1]
  intro c
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨a,la,t⟩
    obtain ⟨b,rb,rfl⟩ := List.mem_map.mp t
    obtain ⟨i,hi,rfl⟩ := (g.2 a).mp la
    obtain ⟨j,hj,rfl⟩ := (h.2 b).mp rb
    have pos : 0 < u.size := by omega
    have quo : (j+u.size*i)/u.size=i := by
      rw [Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hj,Nat.zero_add]
    exact ⟨j+u.size*i,(Nat.div_lt_iff_lt_mul pos).mp (by rwa [quo]),
      by simp [View.cross,quo,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]⟩
  rintro ⟨k,t,rfl⟩
  change k < v.size*u.size at t
  have pos : 0 < u.size := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt t)
  exact ⟨_,g.has ((Nat.div_lt_iff_lt_mul pos).mpr t),
    List.mem_map.mpr ⟨_,h.has (Nat.mod_lt k pos),rfl⟩⟩

end View
def samples (v : View Rat) : View Rat :=
  View.cons 0 (((v.cat (v.map (· - 1))).cat (v.map (· + 1))).cat
    (v.cross v (fun a b => (a+b)/2)))

theorem samples_spec {l : List Rat} {v : View Rat} (h : v.Gives l) :
    (samples v).Gives (samplesD l) :=
  (((h.cat (h.map (· - 1))).cat (h.map (· + 1))).cat
    (h.cross h (fun a b => (a+b)/2))).cons 0

def tupleView : {n : Nat} → (Fin n → View Rat) → View (VecD Rat n)
  | 0, _ => ⟨1,fun _ i => Fin.elim0 i⟩
  | n+1, v => (v 0).cross (tupleView (n:=n) (fun i => v i.succ)) fun a f => Fin.cases a f

theorem tuple_spec {n : Nat} (v : Fin n → View Rat) (w : CutsD Rat n)
    (h : ∀ i, (v i).Gives (w i)) : (tupleView v).Gives (tuplesD w) := by
  induction n with
  | zero =>
    refine ⟨rfl,?_⟩
    intro x
    have e : (fun i : Fin 0 => (Fin.elim0 i : Rat)) = x := by
      funext i; exact Fin.elim0 i
    exact ⟨fun _ => ⟨0,by change 0 < 1; decide,e⟩,fun _ => List.mem_singleton.mpr e.symm⟩
  | succ n ih =>
    rw [tupleView,tuplesD]
    exact (h 0).cross (ih _ _ (fun i => h i.succ)) (fun a f => (Fin.cases a f : VecD Rat (n+1)))

def wallView (F : Rank.Format) (l h : Rat) : View Rat :=
  let a := index F l
  let b := index F h
  let r := (View.range (b-a).toNat).map (fun j : Nat => a+(j:Int))
  View.cons l (View.cons h (r.map (Unified.cut F)))

theorem wall_spec (F : Rank.Format) (l h : Rat) : (wallView F l h).Gives (axisCuts F l h) :=
  ((((View.range_spec (index F h-index F l).toNat).map
    (fun j => index F l+(j:Int))).map (Unified.cut F)).cons h).cons l

def axis (g : Program 3) (i : Fin 3) := wallView (g.input i) (g.lo i) (g.hi i)

def slid (g : Program 3) (i : Fin 3) : View Rat :=
  ((axis g i).map (· - 1)).cat ((axis g i).map (· + 1))

def localWall (g : Program 3) (p : VecD Rat 3) (i : Fin 3) : View Rat :=
  View.cons (p i-1) (View.cons (p i+1) (axis g i))

def cube (g : Program 3) (p : VecD Rat 3) :=
  tupleView (fun i => samples (localWall g p i))

def nodes (I : Instance) :=
  View.cons I.source (View.cons I.target (tupleView (fun i => samples (slid I.body i))))

theorem slid_spec (g : Program 3) (i : Fin 3) : (slid g i).Gives (walls g i) := by
  have m := wall_spec (g.input i) (g.lo i) (g.hi i)
  exact (m.map (· - 1)).cat (m.map (· + 1))

theorem cube_spec (g : Program 3) (p : VecD Rat 3) :
    (cube g p).Gives (samplePointsD (windowD g.diagram.cuts p 1)) :=
  tuple_spec _ _ (fun i => samples_spec
    (((wall_spec (g.input i) (g.lo i) (g.hi i)).cons (p i+1)).cons (p i-1)))

theorem nodes_spec (I : Instance) : (nodes I).Gives (vertices I) :=
  ((tuple_spec _ _ (fun i => samples_spec (slid_spec I.body i))).cons I.target).cons I.source

end Upper

end Endpoint
end Rails
end Unified
