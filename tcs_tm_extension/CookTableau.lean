import TableauStep

/-! Uniform parsimonious reduction from every clocked verifier to
three-literal CNF. The auxiliary wire must be true; this handles
even a zero-length witness without multiplying the count. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Wiring.Rows
variable {A B : Type} {enc : A → Word} {src : B → Word} {r₁ r₂ : A → Nat}
namespace Tableau
open Layout
namespace Ver
variable {M : Ver} {z : X → Site M.sheet}

theorem build (M : Ver) :
    Built (S:=M.sheet) (fun p v => M.sheet.val p.word p.pos v) := by
  have a := primary (M:=M) (i:=fun p => M.guess p.word.length)
    (fun q => q.word.length.poly M.gv) (fun p => Nat.lt_succ_self _)
  have b := table_peek (M:=M) 2 (by unfold tapes;omega) true
  have last : Built (S:=M.sheet) (fun p _ => decide (p.pos+1=M.cells p.word)) :=
    .flag (fun q => q.pos.succ.same q.cells)
  have first : Built (S:=M.sheet) (fun p _ => decide (M.timeIdx p=0)) :=
    .flag (fun q => (coord q).1.zeroTest)
  apply (last.ite (a.and b) (first.ite M.initial_cells M.step_cells)).eq
  intro x v
  change _ = M.entry x.word x.pos v
  rw [entry]
  by_cases h : x.pos+1=M.cells x.word
  · simp [h,last_row x v h]
  rw [ite_eq_right h,show M.timeAt x.word x.pos=M.timeIdx x from rfl]
  by_cases e : M.timeIdx x=0
  · simp only [h,e,decide_false,Bool.false_eq_true,↓reduceIte,decide_true];rfl
  rw [step_eq x v e];simp [e,h];rfl

theorem pack_short {r : Nat} (v : Bits) (d : Bool) : pack r (put r d v)=pack r v := by
  apply List.map_congr_left
  intro i h
  have b := List.mem_range.mp h
  simp [put,show i≠r by omega]

theorem output (M : Ver) (x : Word) (v : Bits) :
    M.sheet.val x (M.sheet.cells x-1) v =
      (v (M.guess x.length) &&
        accept M.code (M.time x.length) x (pack (M.guess x.length) v)) := by
  change M.entry x (M.cells x-1) v=_
  have z : M.cells x-1+1=M.cells x := Nat.sub_add_cancel (M.sheet.count x)
  rw [entry,ite_eq_left z]
  unfold atRow init accept readOut see symbol
  cases (steps M.code (M.time x.length) (0,inputs x (pack (M.guess x.length) v))).2 2 <;> rfl

theorem path_count (M : Ver) (x : Word) :
    M.sheet.models x = paths M.code M.guess M.time x := by
  rw [Sheet.models,show M.sheet.vars x=M.guess x.length+1 from rfl,count,weight_step]
  simp only [M.output,pack_short]
  have a (v : Bits) (b : Bool) : put (M.guess x.length) b v (M.guess x.length)=b := by
    simp [put]
  simp only [a,Bool.false_and,Bool.true_and]
  have b : weight (M.guess x.length) (fun _ => false.toNat)=0 := tally_false _
  rw [b,Nat.zero_add]
  rfl

end Ver
end Tableau

theorem cook (p : Machine) {q t : Nat → Nat} (h : Poly q) (k : Poly t) :
    ∃ R : Word → CNF, Fast id (fun x => formulaCode (R x)) ∧
      ∀ x, (R x).K = paths p q t x := by
  let M : Tableau.Ver := ⟨p,q,t,h,k⟩
  obtain ⟨R,f,g⟩ := Layout.sheet_cnf M.sheet M.build
  exact ⟨R,@f,fun x => (g x).trans (M.path_count x)⟩

theorem Sharp.cnf (s : Sharp enc r₁) :
    ∃ R : A → CNF, Fast enc (fun x => formulaCode (R x)) ∧ ∀ x, (R x).K=r₁ x := by
  obtain ⟨p,q,t,h,k,g⟩ := s
  obtain ⟨R,a,b⟩ := cook p h k
  refine ⟨fun x => R (enc x),?_,fun x => (b _).trans (g x)⟩
  intro Y G x t
  exact a (x:=fun y => enc (x y)) t

theorem Sharp.counts (s : Sharp enc r₁) : Counts enc r₁ := by
  obtain ⟨R,a,b⟩ := s.cnf
  rw [← funext b]
  exact cnf_counts.comp (a:=R) @a

theorem counts_iff : Counts enc r₁ ↔ Sharp enc r₁ := ⟨Counts.sharp,Sharp.counts⟩

end Uniform
