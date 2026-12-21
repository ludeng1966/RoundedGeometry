import RowPairs
import SliceRun

/-! Fixed labels for public ports, joint hubs and row indices. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Phase.Slices
namespace Border
variable {s₁ s₂ : Fin 3} {l t : (x : X) → Port (Fin (f x))}
variable {p q : (x : X) → State (Fin (f x))}
variable {P : (x : X) → List (Hub (Fin (f x)) × Hub (Fin (f x)))} 

def tag {n : Nat} : Port (Fin n) → Word
  | .inl b => [false,b]
  | .inr (t,i) => true::t::unary i.val

def hub {n : Nat} : Hub (Fin n) → Word
  | .inl b => [false,b]
  | .inr (t,i) => true::(header t.val ++ unary i.val)

def pc (f : X → Nat) (x : X) : Port (Fin (f x)) → Word := tag
def hc (f : X → Nat) (x : X) : Hub (Fin (f x)) → Word := hub
def rc (f : X → Nat) (x : X) (i : Fin (f x)) : Word := unary i.val

theorem portFaith (f : X → Nat) : Faithful (pc f) := by
  rintro x (b|⟨u,i⟩) (a|⟨t,j⟩) <;> simp [pc,tag]
  intro h e
  exact ⟨h,Fin.ext (by simpa using congrArg List.length e)⟩

theorem hubFaith (f : X → Nat) : Faithful (hc f) := by
  rintro x (b|⟨u,i⟩) (a|⟨t,j⟩) <;> simp [hc,hub]
  intro h
  have e : u.val=t.val := by simpa only [front_read] using congrArg front h
  rw [e] at h
  exact ⟨Fin.ext e,Fin.ext (by simpa using congrArg List.length (List.append_cancel_left h))⟩

theorem index_list (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.finRange_succ_last,List.range_succ,Function.comp_def,ih]

theorem rowList (h : Num E f) : Roster E (rc f) (fun x => List.finRange (f x)) := by
  have p := h.chunks (d:=fun _ i => TM.wrap (unary i) [])
    (fun _ _ i => TM.wrap_fast i (Calc.nil _))
  exact p.eq (by intro x;rw [← index_list];simp only [block,List.flatMap_map,rc])

theorem portList (h : Num E f) :
    Roster E (pc f) (fun x => ports (List.finRange (f x))) := by
  have a (b : Bool) : Roster E (pc f)
      (fun x => (List.finRange (f x)).map (fun i => Sum.inr (b,i))) := by
    apply (rowList h).map (D:=pc f) (T:=fun _ i => .inr (b,i))
    intro Y G r z e m w
    exact (w.push b).push true
  have v := ((a false).append ((a true).append (Roster.nil E (pc f))))
  exact (v.cons (z:=fun _ => .inl true) (.const _)).cons (z:=fun _ => .inl false) (.const _)

theorem hubList (h : Num E f) : Roster E (hc f) (fun x => hubs (List.finRange (f x))) := by
  have a (b : Fin 3) : Roster E (hc f)
      (fun x => (List.finRange (f x)).map (fun i => Sum.inr (b,i))) := by
    apply (rowList h).map (D:=hc f) (T:=fun _ i => .inr (b,i))
    intro Y G r z e m w
    exact ((Calc.const (header b.val)).append w).push true
  have v := ((a 0).append ((a 1).append ((a 2).append (Roster.nil E (hc f)))))
  exact (v.cons (z:=fun _ => .inl true) (.const _)).cons (z:=fun _ => .inl false) (.const _)

theorem raised (a : Calc E (fun x => tag (l x))) (i j : Fin 3) :
    Calc E (fun x => hub (liftPort i j (l x))) := by
  have d := (a.tail.head false).ite (Calc.const (header j.val)) (Calc.const (header i.val))
  apply ((a.head false).ite ((d.append a.tail.tail).push true) a).eq
  intro x
  rcases l x with b|⟨b,r⟩
  · rfl
  cases b <;> rfl

theorem renamed {L : (x : X) → List (Port (Fin (f x)) × Port (Fin (f x)))}
    (a : Roster E (couples (pc f)) L) (i j : Fin 3) :
    Roster E (couples (hc f)) (fun x => Wiring.Phase.Slices.rename (liftPort i j) (L x)) := by
  apply a.map (T:=fun _ p => (liftPort i j p.1,liftPort i j p.2))
  intro Y G r z _ _ d
  obtain ⟨b,c⟩ := TM.split_wrap (u:=fun y => tag (z y).1) (v:=fun y => tag (z y).2) d
  exact TM.wrap_fast (raised (l:=fun y => (z y).1) b i j) (raised (l:=fun y => (z y).2) c i j)

end Border
end Uniform
