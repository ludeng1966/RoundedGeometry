import WordRules
namespace Wiring.Frame
open Pillar
variable {f : Formula} {i j e : Nat} {a b k x y z m n : Int}
variable {r s d : Int} {p : Site} {b' : Bridge} {q : Post} {v : Port} {plus : Bool} {t' : Rule} {w : Word}

instance (f : Formula) (plus : Bool) (a : Rule) : Decidable (Issued f plus a) := by
  cases a with
  | tower j v => simp only [Issued,ValidPost]; infer_instance
  | edge b => cases b <;> simp only [Issued,ValidBridge] <;> infer_instance
  | pad p r => cases p <;> simp only [Issued,Pad] <;> infer_instance
  | fill => simp only [Issued]; infer_instance

def levelRules (j : Nat) : List Rule :=
  [.tower j .low, .tower j .mid, .tower j .high,
   .edge (.wire j .low), .edge (.wire j .toMid), .edge (.wire j .fromMid), .edge (.wire j .high)]

def clauseRules (c : Nat) : List Rule :=
  [.edge (.lane c 0),.edge (.lane c 1),.edge (.lane c 2),.edge (.lane c 3),
   .pad (.clause c false) (row c-1),.pad (.clause c false) (row c-3),
   .pad (.clause c false) (row c-5),.pad (.clause c false) (row c-7),
   .pad (.clause c true) (row c-1),.pad (.clause c true) (row c-3),
   .pad (.clause c true) (row c-5),.pad (.clause c true) (row c-7)]

def draft (f : Formula) : List Rule :=
  [.fill,.edge .top,.edge .bottom] ++
  (List.range (f.n+1)).flatMap levelRules ++
  (List.range f.m).flatMap clauseRules ++
  (intList (-7) 0).map (.pad (.clause 0 false)) ++
  (intList (bottom f+1) (H f-1)).map (.pad .back)

def rules (f : Formula) (plus : Bool) :=
  (draft f).filter (fun a => decide (Issued f plus a))
def words (f : Formula) (plus : Bool) (d : Int) :=
  (rules f plus).flatMap (emit f d)
def parallelCopy (f : Formula) := words f false 0 ++ words f true (shift f)

theorem issued_in (h : Issued f plus t') : t' ∈ draft f := by
  simp only [draft,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_map,int_mem]
  cases t' with
  | tower j v =>
    change ValidPost f (.station j v) at h
    exact .inl (.inl (.inl (.inr ⟨j,by have := h.1; omega,by cases v <;> simp [levelRules]⟩)))
  | edge b =>
    change ValidBridge f b at h
    cases b with
    | top | bottom => exact .inl (.inl (.inl (.inl (by simp))))
    | wire j g =>
      exact .inl (.inl (.inl (.inr ⟨j,by have := h.1; omega,by cases g <;> simp [levelRules]⟩)))
    | lane c i =>
      exact .inl (.inl (.inr ⟨c,h.1,by have := h.2; simp [clauseRules]; omega⟩))
  | pad p r =>
    change Pad f p r at h
    cases p with
    | station => contradiction
    | back =>
      simp only [Pad] at h; exact .inr ⟨r,by omega,rfl⟩
    | clause c b =>
      simp only [Pad] at h
      by_cases special : c = 0 ∧ b = false ∧ -7 ≤ r ∧ r ≤ 0
      · exact .inl (.inr ⟨r,special.2.2,by rw [special.1,special.2.1]⟩)
      exact .inl (.inl (.inr ⟨c,h.1,by cases b <;> simp [clauseRules] <;> grind⟩))
  | fill => exact .inl (.inl (.inl (.inl (by simp))))

theorem issued_iff : t' ∈ rules f plus ↔ Issued f plus t' := by
  simp only [rules,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun u => ⟨issued_in u,u⟩⟩

theorem words_iff : w ∈ words f plus d ↔ ∃ a, Issued f plus a ∧ w ∈ emit f d a := by
  simp only [words,List.mem_flatMap,issued_iff]

theorem words_good (g : Shift f d) (h : w ∈ words f plus d) : w.Good f := by
  obtain ⟨a,u,v⟩ := words_iff.mp h
  exact emit_good g u v

theorem parallel_good (h : w ∈ parallelCopy f) : w.Good f := by
  rcases List.mem_append.mp h with a|a
  · exact words_good (.inl rfl) a
  exact words_good (.inr rfl) a

end Wiring.Frame
