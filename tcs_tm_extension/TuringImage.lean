import TuringView

/-! Self-delimiting configuration image. Each tape half has a unary
length followed by the two-bit symbols; order runs from the head
outward. The size bound uses all visited blank cells. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
namespace TM
variable {p : Program} {t : Tape} {act : Action} {r₀ : Store} {β : Bool} {prog : Machine}
variable {l₁ l₂ : X → List Sym} {τ τ' τ₀ : X → Tape} {z : X → Sym} {c : X → State}

def wrap (w v : Word) := header w.length ++ (w ++ v)

def dump (s : Store) : Nat → Word
  | 0 => []
  | i+1 => wrap (symbols (s i).left) (wrap (symbols (s i).right) (dump s i))

def image (n : Nat) (c : State) := header c.1 ++ dump c.2 n

theorem wrap_fast (p : Calc E u) (q : Calc E v) : Calc E (fun x => wrap (u x) (v x)) :=
  p.length.header.append (p.append q)

theorem split_wrap (p : Calc E (fun x => wrap (u x) (v x))) : Calc E u ∧ Calc E v := by
  obtain ⟨l,d⟩ := read_header (f:=fun x => (u x).length) (u:=fun x => u x++v x) p
  exact ⟨(d.take l).eq (by intro x;rw [List.take_left]),
    (d.drop l).eq (by intro x;rw [List.drop_left])⟩

theorem dump_fast (s : X → Store) :
    Calc E (fun x => dump (s x) n) ↔ ∀ j, j<n → Shown E (fun x => s x j) := by
  induction n with
  | zero =>
    exact ⟨fun _ j e => by omega,fun _ => Calc.nil E⟩
  | succ n ih =>
    constructor
    · intro p j l
      obtain ⟨a,b⟩ := split_wrap (u:=fun x => symbols (s x n).left)
        (v:=fun x => wrap (symbols (s x n).right) (dump (s x) n)) (by simpa [dump] using p)
      obtain ⟨d,t⟩ := split_wrap (u:=fun x => symbols (s x n).right) (v:=fun x => dump (s x) n) b
      by_cases e : j=n
      · subst j; exact ⟨a,d⟩
      exact ih.mp t j (by omega)
    intro h
    have p := h n (by omega)
    simp only [dump]
    exact wrap_fast p.left (wrap_fast p.right (ih.mpr (fun j l => h j (by omega))))

theorem image_fast : Calc E (fun x => image n (c x)) ↔ View E n c := by
  constructor
  · intro h
    obtain ⟨q,p⟩ := read_header (f:=fun x => (c x).1) (u:=fun x => dump (c x).2 n) h
    exact ⟨q,(dump_fast (fun x => (c x).2)).mp p⟩
  intro g
  exact g.pc.header.append ((dump_fast (fun x => (c x).2)).mpr g.state)

theorem dump_bound (s : Store) (h : ∀ i, i<n → (s i).area ≤ m) :
    (dump s n).length ≤ n*(4*m+2) := by
  induction n with
  | zero => simp [dump]
  | succ n ih =>
    have a := ih (fun i b => h i (by omega))
    have q := h n (by omega)
    rw [Nat.succ_mul n]
    simp only [dump,wrap,List.length_append,header_length,symbol_count]
    unfold Tape.area at q;omega

def spaceCost (p : Program) (m : Nat) := limit p+1+tapes p*(4*m+2)

theorem image_space (p : Program) (t : Nat) (x w : Word) (m : Nat)
    (h : ∀ i, i<tapes p → ((steps p t (initial x w)).2 i).area ≤ m) :
    (image (tapes p) (steps p t (initial x w))).length ≤ spaceCost p m := by
  rw [image,List.length_append,header_length]
  exact Nat.add_le_add (Nat.succ_le_succ (steps_pc ..)) (dump_bound _ h)

theorem view_after (p : Program) (q : Calc E u) (a : Calc E w) (b : Num E f) :
    View E (tapes p) (fun x => steps p (f x) (initial (u x) (w x))) := by
  apply image_fast.mp
  let m := q.length.add a.length
  have d := m.add ((Num.const 2).mul b)
  have z := (Num.const (limit p+1)).add
    ((Num.const (tapes p)).mul (((Num.const 4).mul d).add (.const 2)))
  apply Calc.loop (state:=fun x j => image (tapes p) (steps p j (initial (u x) (w x))))
    b (image_fast.mpr (start_view p q a)) z.size
  · intro x j l
    apply image_space
    intro i _
    exact Nat.le_trans (steps_space ..) (by omega)
  intro Y G r j _ _ _ old
  have v := image_fast (E:=G) (n:=tapes p)
    (c:=fun y => steps p (j y) (initial (u (r y)) (w (r y))))
  exact image_fast.mpr (v.mp old).step

theorem bit_after (p : Program) (q : Calc E u) (a : Calc E w) (b : Num E f) :
    Bit E (fun x => accepts p (f x) (u x) (w x)) :=
  ((view_after p q a b).state 2 (by unfold tapes;omega)).right.head.data

theorem to_counts (h : Sharp enc r₁) : Counts enc r₁ := by
  obtain ⟨p,q,t,d,e,z⟩ := h
  refine ⟨fun x => q (enc x).length,fun x w => accepts p (t (enc x).length) (enc x) w,
    ?_,?_,z⟩
  · intro Y G x a; exact a.length.poly d
  intro Y G x w a b _
  exact bit_after p a b (a.length.poly e)

theorem sharp_iff : Sharp enc r₁ ↔ Uniform.Sharp enc r₁ :=
  ⟨fun h => (to_counts h).sharp,sharp_of⟩

end TM
end Uniform
