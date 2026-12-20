import GenerateWords

/-!
Generate the original word list once. Inserting the filling rule and
translating vertical intervals recover both controls in their original
order, including repetitions. No geometry or evaluation is approximated.
-/
namespace Wiring.Frame

def raiseWord (d : Int) (w : Word) : Word :=
  ⟨w.horiz,⟨w.vert.lo+2*d,w.vert.hi+2*d⟩⟩

theorem raise_band (f : Formula) (d r s : Int) (I : Interval) :
    raiseWord d ⟨I,bandZ f 0 r s⟩ = ⟨I,bandZ f d r s⟩ := by
  simp only [raiseWord,bandZ,zOut,zM,Word.mk.injEq,Interval.mk.injEq]
  exact ⟨trivial,by omega,by omega⟩

theorem raise_emit (f : Formula) (d : Int) (a : Rule) :
    (emit f 0 a).map (raiseWord d) = emit f d a := by
  cases a <;> simp [emit,List.map_map,Function.comp_def,raise_band]

theorem raise_words (f : Formula) (d : Int) (b : Bool) :
    (words f b 0).map (raiseWord d) = words f b d := by
  simp only [words,List.map_flatMap,raise_emit]

private theorem draft_tail (f : Formula) :
    Rule.fill ∉ (draft f).tail := by
  simp [draft,levelRules,clauseRules]

theorem fill_rules (f : Formula) : rules f true = .fill :: rules f false := by
  have shape : draft f = .fill :: (draft f).tail := rfl
  have eq : (draft f).tail.filter (fun a => decide (Issued f true a)) =
      (draft f).tail.filter (fun a => decide (Issued f false a)) := by
    apply List.filter_congr
    intro a ha
    cases a with
    | fill => exact False.elim (draft_tail f ha)
    | _ => rfl
  unfold rules
  rw [shape,List.filter_cons,List.filter_cons,eq]
  simp [Issued]

theorem fill_words (f : Formula) : words f true 0 = emit f 0 .fill ++ words f false 0 := by
  simp only [words,fill_rules,List.flatMap_cons]

structure WordBatch where
  raw : List Word
  filled : List Word
  both : List Word

def batch (f : Formula) : WordBatch :=
  let a := words f false 0
  let b := emit f 0 .fill ++ a
  ⟨a,b,a ++ b.map (raiseWord (shift f))⟩

theorem batch_eq (f : Formula) :
    batch f = ⟨words f false 0,words f true 0,parallelCopy f⟩ := by
  simp only [batch,← fill_words,raise_words,parallelCopy]

end Wiring.Frame
