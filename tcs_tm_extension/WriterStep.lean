import WriterTable

/-! Decoding the commands actually reached by the writer. Control
on invalid inputs takes the same rejection branch as the evaluator. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Unified.Rails.Endpoint RN Wiring.Phase Wiring.Phase.Guards Wiring.Phase.Guards.Front
open Return Uniform.Rail Uniform.Rail.Engine Wiring.Phase.Slices Input
namespace Writer
variable {K I J L M N A D : X → Nat} {T U : Graph.Table} {addr : Nat}
variable {q y z z₁ z₂ w₀ : Word} {α : X → Action} {B : X → Book} {s : Book}
variable {R : List Run} {pre : Word} {j₀ i₀ a₀ e₀ d₀ t₀ : Nat} {A₀ : List Nat}
variable {r₀ : Run} {σ : Bool} {α₀ : Action}

def Fires (d q : Word) (a : Action) (z : Word) :=
  table false d q a ∧ table true d q (done z)

theorem fires {d q z : Word} {a : Action}
    (h : ∀ σ, table σ d q (select σ a z)) : Fires d q a z := ⟨h false,h true⟩

theorem start_step (σ : Bool) (w : Word) : table σ w [] (launch σ w) :=
  ⟨w,rfl,rfl,rfl⟩

theorem start_long (s : Book) (h : H s.obj≠0) :
    Fires s.word [] (invoke (job 0 0 (rootJob s.obj)) discard) [] := by
  apply fires; intro σ
  obtain ⟨v,g⟩ := accepts_book s
  simpa only [launch,ite_eq_left v,g,ite_eq_right h] using start_step σ s.word

theorem start_single (s : Book) (h : H s.obj=0) :
    Fires s.word [] (done []) (Graph.encode (s.word.length+2) (.load 0)) := by
  apply fires;intro σ
  obtain ⟨v,g⟩ := accepts_book s
  simpa only [launch,ite_eq_left v,g,h,ite_true] using start_step σ s.word

theorem start_fail (w : Word) (h : valid w=false) : Fires w [] (done []) [] := by
  apply fires;intro σ
  simpa only [launch,h,Bool.false_eq_true,↓reduceIte] using start_step σ w

theorem keep_step (w v : Word) : Fires w (keep++v) (done v) [] := by
  apply fires;intro σ
  exact ⟨(w,v),rfl,rfl,rfl⟩

theorem discard_step (w v : Word) : Fires w (discard++v) (done []) [] :=
  ⟨⟨(w,v),rfl,rfl,rfl⟩,⟨(w,v),rfl,rfl,rfl⟩⟩

theorem begin_step (σ : Bool) (h : control false w₀ q α₀) (i j : Nat) :
    table σ w₀ (job i j q) (advance σ (w₀.length+2) i j α₀) :=
  ⟨(⟨w₀,q,α₀,h⟩,i,j),rfl,rfl,rfl⟩

theorem vacant (h : control false w₀ q (done y)) (i j : Nat) :
    Fires w₀ (job i j q) (done (summary i j 0)) [] := by
  apply fires;intro σ
  exact begin_step σ h i j

theorem relay (h : control false w₀ q (invoke y echo)) (i j : Nat) :
    Fires w₀ (job i j q) (invoke (job i j y) keep) [] := by
  apply fires;intro σ
  exact begin_step σ h i j

theorem sweep (h : control false w₀ q (invoke y (merge a₀ true z))) (i j : Nat) :
    Fires w₀ (job i j q) (invoke (job (i+1) (j+1) y) (singleJoin (i+1)))
      (Graph.encode (w₀.length+2) (.load j)) := by
  apply fires;intro σ
  have a := begin_step σ h i j
  simp only [advance,invoke,Engine.merge,labelKey,front_read] at a
  exact a

theorem grouping (h : control false w₀ q (invoke y (afterFirst r₀ z))) (i j : Nat) :
    Fires w₀ (job i j q) (invoke (job i j y) (cross r₀.next z)) [] := by
  apply fires;intro σ
  have a := begin_step σ h i j
  simp only [advance,invoke,afterFirst,labelKey,front_read,after_tag,unpack_wrap] at a
  exact a

theorem shared (h : control false w₀ q (invoke y (powerUp m z))) (i j : Nat) :
    Fires w₀ (job i j q) (invoke (job i j y) (repeatAt j m z)) [] := by
  apply fires;intro σ
  have a := begin_step σ h i j
  simp only [advance,invoke,powerUp,labelKey,front_read,after_tag,unpack_wrap,binary_ok] at a
  exact a

theorem joined (w : Word) (a : Nat) (r : Reply) :
    Fires w (singleJoin a ++ out r) (done (summary (r.i+1) r.j (r.i+1)))
      (Graph.encode (w.length+2) (.combine a r.a)) := by
  apply fires;intro σ
  simp only [singleJoin,List.append_assoc,wrap_append,List.nil_append]
  exact ⟨(w,a,r),rfl,rfl,rfl⟩

theorem bridged (w : Word) (a b : Nat) (r : Reply) :
    Fires w (doubleJoin a b ++ out r) (done (summary (r.i+2) r.j (r.i+2)))
      (Graph.encode (w.length+2) (.combine b r.a) ++
        Graph.encode (w.length+2) (.combine a (r.i+1))) := by
  apply fires;intro σ
  simp only [doubleJoin,List.append_assoc,wrap_append,List.nil_append]
  exact ⟨(w,a,b,r),rfl,rfl,rfl⟩

theorem crossed (σ : Bool) (w : Word) (b : Bool) (t : Word) (r : Reply) :
    table σ w (cross b t ++ out r) (marked σ (w.length+2) b t r) := by
  simp only [cross,List.append_assoc,List.cons_append,wrap_append,List.nil_append]
  exact ⟨(w,b,t,r),rfl,rfl,rfl⟩

theorem powered (s : Book) (j m : Nat) (t : Word) (r : Reply) :
    let c := DAG.binary (Guards.steps (H s.obj)) m
    Fires s.word (repeatAt j m t ++ out r)
      (invoke (job (r.i+DAG.rounds c) (j+m*(r.j-j)) t) (singleJoin (tip r.i (DAG.rounds c))))
      (pushes (s.word.length+2) r.i r.a c) := by
  dsimp only
  apply fires;intro σ
  simp only [repeatAt,List.append_assoc,wrap_append,List.nil_append]
  exact ⟨(s,j,m,t,r),rfl,rfl,rfl⟩

end Writer
end Uniform
