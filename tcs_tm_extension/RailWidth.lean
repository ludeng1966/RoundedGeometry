import RailBounds

/-! Each query, including a continuation paired with a returned
summary, fits a uniform polynomial capacity. -/
namespace Uniform
open Counting
variable {X Y Z : Type} {μ : X → Nat} {f g h : X → Nat} {m n k i j : Nat}
variable {E : Env X} {G : Env Y} {F : Env Z} {r : Y → X}
variable {u v w : X → Word} {x : X} {s : Bank}
variable {a b : X → Bool}
open Unified.Rails.Endpoint RN Wiring.Phase Wiring.Phase.Guards Wiring.Phase.Guards.Front
namespace Rail
variable {I : X → Instance} {J : Instance} {σ : Bool} {φ : X → Rank.Format}
variable {ax ay : Fin 3} {z t : X → Int} {d : X → Rat} {U : X → Unified.Gate 3}
variable {L : X → Rule} {r₁ r₂ : (x : X) → Row (I x)}
open Input
variable {S T : X → List Nat} {U₁ U₂ : X → List Run} {l : X → Run}
variable {label : X → Nat → Nat} {k₁ k₂ : X → Nat} {τ : X → Run × List Run}
open Return
namespace Engine
variable {B : X → Book} {K : Book} {p q : (x : X) → Cell (B x)}
variable {s : Book} {α β : Cell s} {a₀ e₀ d₀ t₀ : Nat} {A : List Nat}
variable {R : List Run} {pre : Word}

def Thin (s : Book) (pre : Word) := pre.length ≤ 16*unitSize s.word.length
def Fits (s : Book) (q : Word) := q.length ≤ capacity s.word

theorem scanThin (s : Book) : Thin s scan := by
  have := width_base s
  simp only [Thin,scan,labelKey,header_length];omega

theorem segmentThin (s : Book) : Thin s segment := by
  have := width_base s
  simp only [Thin,segment,labelKey,header_length];omega

theorem Admissible.key (a : Admissible s e₀ d₀ A) :
    (recur e₀ d₀ A).length ≤ 6*unitSize s.word.length := by
  have := width_base s;have := a.width;have := a.1;have := a.2.1
  simp only [recur,labelKey,TM.wrap,List.length_append,header_length,unary_len,List.length_nil]
  omega

theorem Admissible.thin (a : Admissible s e₀ d₀ A) :
    Thin s (recur e₀ d₀ A) := by have := a.key;unfold Thin;omega

theorem Admissible.grid (a : Admissible s e₀ d₀ A) (h : t₀≤s.word.length+1) :
    Thin s (splitAt t₀ (recur e₀ d₀ A)) := by
  have := width_base s;have := a.key
  simp only [Thin,splitAt,labelKey,TM.wrap,List.length_append,header_length,unary_len,List.length_nil]
  omega

theorem Thin.bounded (a : Thin s pre) (v : i+j≤lengthY s.obj) :
    (callOn pre i j).length ≤ 20*unitSize s.word.length := by
  have := width_base s
  have := index_width (s:=s) (j:=i) (by omega)
  have := index_width (s:=s) (j:=j) (by omega)
  unfold Thin at a
  simp only [callOn,coord,TM.wrap,List.length_append,header_length]
  omega

theorem Thin.fits (a : Thin s pre) (v : i+j≤lengthY s.obj) :
    Fits s (callOn pre i j) := by have := a.bounded v;unfold Fits capacity;omega

theorem Thin.list (a : Thin s pre) (v : Few s R) :
    (group pre R).length ≤ 34*unitSize s.word.length := by
  have := width_base s;have := v.width;unfold Thin at a
  simp only [group,labelKey,TM.wrap,List.length_append,header_length];omega

theorem Thin.batch (a : Thin s pre) (v : Few s R) : Fits s (group pre R) := by
  have := a.list v;unfold Fits capacity;omega

theorem after_width {z : Run} (a : Thin s pre) (v : Few s (z::R)) (l : Border.Short α) :
    Fits s (afterFirst z (group pre R) ++ data s α) := by
  have := width_base s;have := a.list v.tail;have := data_width l
  have := run_size (s:=s) (v.2 z (by simp))
  simp only [Fits,capacity,afterFirst,labelKey,TM.wrap,List.length_append,header_length,List.length_nil]
  omega

theorem power_width (a : Thin s pre) (m : k≤lengthY s.obj) (v : i+j≤lengthY s.obj)
    (l : Border.Short α) : Fits s (powerUp k (callOn pre i j) ++ data s α) := by
  have := width_base s;have := a.bounded v;have := data_width l;have := index_width m
  simp only [Fits,capacity,powerUp,labelKey,TM.wrap,List.length_append,header_length,List.length_nil]
  omega

theorem join_width (h : j<lengthY s.obj) (b : Bool) (l : Border.Short α) (r : Border.Short β) :
    Fits s (merge j b (data s α) ++ data s β) := by
  have := width_base s;have := data_width l;have := data_width r;have := index_width (s:=s) (Nat.le_of_lt h)
  simp only [Fits,capacity,merge,labelKey,TM.wrap,List.length_append,List.length_cons,header_length,List.length_nil]
  omega

theorem echo_width (l : Border.Short α) : Fits s (echo++data s α) := by
  have := width_base s;have := data_width l
  simp only [Fits,capacity,echo,labelKey,List.length_append,header_length];omega

theorem finish_width (l : Border.Short α) : Fits s (finish++data s α) := by
  have := width_base s;have := data_width l
  simp only [Fits,capacity,finish,labelKey,List.length_append,header_length];omega

end Engine
end Rail
end Uniform
