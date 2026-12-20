import CriticalLayers.GateReadout

/-! A finite, executable list of words. The extra Boolean is needed
only for the interior control, to keep the physical guard list fixed. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
variable {V J : Type} {n m : Nat} [DecidableEq V] [DecidableEq J]
variable {L : Layout V J n m} {G : Net V J} {i j k : V} {e : J}
variable {x y z : VecD K (n+m+1)} {r t u : K}

abbrev Code (V : Type) := (V × V) × Bool

def choices (inside : Bool) : List Bool := if inside then [false,true] else [false]
def codes (L : Layout V J n m) (G : Net V J) : List (Code V) :=
  L.stations.all.map (fun i => ((i,i),false)) ++ pairs G.arrows (choices G.inside)

def xBand (i j k : V) : Band := if k=i then high else if k=j then freeX else low

def selector (G : Net V J) (i j : V) (bit : Bool) :=
  if G.inside then bit else G.marked i j

def yBand (G : Net V J) (i j : V) (bit : Bool) (e : J) : Band :=
  if i=j ∨ e ≠ G.port i j then freePort G.inside else testPort G.inside (selector G i j bit)

def bands (L : Layout V J n m) (G : Net V J) (a : Code V) : VecD Band (n+m+1) :=
  L.pack freeX (xBand a.1.1 a.1.2) (yBand G a.1.1 a.1.2 a.2)

def word (L : Layout V J n m) (G : Net V J) (a : Code V) : List (Gate (n+m+1)) :=
  (List.finRange (n+m)).map fun k => mkGate k.succ (bands L G a k.succ)

def makeProgram (L : Layout V J n m) (G : Net V J) : Program (n+m+1) :=
  ⟨fun _ => binary32,absolute L G (lowerBox L G.inside),absolute L G (upperBox L G.inside),
    (codes L G).map (word L G)⟩

def Star {s : Nat} (P : Program (s+1)) :=
  (∀ i, P.input i = binary32) ∧
    ∀ w ∈ P.words, w.length = s ∧ w.map Gate.b = (List.finRange s).map Fin.succ ∧
    ∀ g ∈ w, g.a = 0 ∧ g.b ≠ 0 ∧ g.output = binary32 ∧ Band.Good ⟨g.lo,g.hi⟩

omit [DecidableEq V] [DecidableEq J] in
theorem codes_iff {bit : Bool} : ((i,j),bit) ∈ codes L G ↔
    (i=j ∧ bit=false) ∨ ((i,j) ∈ G.arrows ∧ bit ∈ choices G.inside) := by
  simp only [codes,List.mem_append,List.mem_map,mem_pairs,Prod.mk.injEq,L.stations.full]
  grind

omit [DecidableEq V] [DecidableEq J] in
theorem codes_once (L : Layout V J n m) (G : Net V J) : (codes L G).Nodup := by
  have c : (choices G.inside).Nodup := by cases G.inside <;> decide
  apply List.nodup_append.mpr
  refine ⟨nodup_image L.stations.once (by grind),pairs_once G.nodup c,?_⟩
  rintro a h b k rfl
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact G.different _ _ (mem_pairs.mp k).1 rfl

theorem word_count (L : Layout V J n m) (G : Net V J) :
    (makeProgram L G).words.length = n + G.arrows.length * (if G.inside then 2 else 1) := by
  simp only [makeProgram,codes,List.length_map,List.length_append,pairs_length,L.stations.size]
  cases G.inside <;> simp [choices]

theorem good_band (L : Layout V J n m) (G : Net V J) (a : Code V) (k : Fin (n+m+1)) :
    (bands L G a k).Good := by
  obtain ⟨l,h,f,g,o,p,e,w⟩ := physical_guards
  rcases L.split k with rfl|⟨i,rfl⟩|⟨j,rfl⟩
  · exact f.1
  · simp only [bands,Layout.at_x,xBand]
    split
    · exact h.1
    split
    · exact f.1
    exact l.1
  simp only [bands,Layout.at_y,yBand,freePort,testPort]
  repeat' first | split | exact f.1 | exact g.1 | exact o.1 | exact p.1 | exact e.1 | exact w.1

theorem star_shape (L : Layout V J n m) (G : Net V J) : Star (makeProgram L G) := by
  refine ⟨fun _ => rfl,?_⟩
  intro w h
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
  refine ⟨by simp [word],by simp [word,mkGate],?_⟩
  intro g m
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
  exact ⟨rfl,Fin.succ_ne_zero _,rfl,good_band L G a _⟩

theorem word_pass {a : Code V} {v o : VecD Int (n+m+1)} (h : Readout L G x v o) :
    (∀ g ∈ word L G a, g.Pass (centres K v)) ↔
      (∀ i, (xBand a.1.1 a.1.2 i).Has (o (L.X i))) ∧
      (∀ e, (yBand G a.1.1 a.1.2 a.2 e).Has (o (L.Y e))) := by
  have eq : (∀ g ∈ word L G a, g.Pass (centres K v)) ↔
      ∀ k : Fin (n+m+1), k ≠ 0 → (mkGate k (bands L G a k)).Pass (centres K v) := by
    constructor
    · intro all k ne
      cases k using Fin.cases with
      | zero => exact False.elim (ne rfl)
      | succ i => exact all _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
    intro all g m
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
    exact all k.succ (Fin.succ_ne_zero k)
  rw [eq]
  constructor
  · intro f
    constructor
    · intro i
      have t := (pass_iff h.anchor (h.xs i).1 _).mp (f (L.X i) (Fin.succ_ne_zero _))
      simpa only [bands,Layout.at_x] using t
    intro e
    have t := (pass_iff h.anchor (h.ys e).1 _).mp (f (L.Y e) (Fin.succ_ne_zero _))
    simpa only [bands,Layout.at_y] using t
  rintro ⟨f,w⟩ k ne
  rcases L.split k with rfl|⟨i,rfl⟩|⟨j,rfl⟩
  · contradiction
  · apply (pass_iff h.anchor (h.xs i).1 _).mpr
    simpa only [bands,Layout.at_x] using f i
  apply (pass_iff h.anchor (h.ys j).1 _).mpr
  simpa only [bands,Layout.at_y] using w j

end Station
end CriticalLayers
