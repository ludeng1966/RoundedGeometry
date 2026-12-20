import CriticalLayers.StationProgram

/-! From arbitrary field inputs and two genuine roundings to the local
union of rooms and directed lanes. No solver output is assumed. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
variable {V J : Type} {n m : Nat} [DecidableEq V] [DecidableEq J]
variable {L : Layout V J n m} {G : Net V J} {i j k : V} {e : J}
variable {x y z : VecD K (n+m+1)} {r t u : K}

variable {v o : VecD Int (n+m+1)}

theorem Readout.horizontal_iff (h : Readout L G x v o) (i j : V) :
    (∀ k, (xBand i j k).Has (o (L.X k))) ↔
    10 < x (L.X i)-(0:K) ∧ (∀ k, k ≠ i → k ≠ j → x (L.X k)+0 < 6) := by
  constructor
  · intro f
    have m := f i
    simp only [xBand,ite_true] at m
    have := (h.xs i).2.2.2.1.mp m
    refine ⟨by grind,?_⟩
    intro k a b
    have m := f k
    simp only [xBand,ite_eq_right a,ite_eq_right b] at m
    have := (h.xs k).2.2.1.mp m
    grind
  rintro ⟨hi,other⟩ k
  unfold xBand
  split
  · next eq => subst k; exact (h.xs i).2.2.2.1.mpr (by grind)
  split
  · exact (h.xs k).2.1
  exact (h.xs k).2.2.1.mpr (by have := other k; grind)

theorem Readout.room_pass (h : Readout L G x v o) (i : V) :
    (∀ g ∈ word L G ((i,i),false), g.Pass (centres K v)) ↔
    10 < x (L.X i)-0 ∧ Room L 0 x i := by
  rw [word_pass h,h.horizontal_iff]
  have y (e) : (yBand G i i false e).Has (o (L.Y e)) := by
    simp only [yBand,true_or,ite_true]; exact (h.ys e).2.1
  simp only [and_iff_left y,Room]
  grind

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Readout.port_iff (h : Readout L G x v o) (ne : i ≠ j) :
    (∃ bit ∈ choices G.inside, ∀ e, (yBand G i j bit e).Has (o (L.Y e))) ↔
      Window G.inside (G.live i j) 0 (x (L.Y (G.port i j))) := by
  let e := G.port i j
  constructor
  · rintro ⟨bit,_,f⟩
    have m := f (G.port i j)
    simp only [yBand,ne,ne_eq,not_true_eq_false,or_self,ite_false] at m
    obtain ⟨matchBit,w⟩ := ((h.ys e).2.2 _).mp m
    have eq : G.live i j = selector G i j bit := by
      unfold Net.live selector
      split
      · next hi => simpa [selector,hi,e] using matchBit hi
      rfl
    rwa [eq]
  intro w
  let bit := if G.inside then G.phase e else false
  have member : bit ∈ choices G.inside := by unfold bit choices; split <;> simp
  have eq : selector G i j bit = G.live i j := by
    unfold bit selector Net.live e; split <;> rfl
  refine ⟨bit,member,?_⟩
  intro z
  unfold yBand
  split
  · exact (h.ys z).2.1
  next f =>
    have t : z = G.port i j := by grind
    subst z
    rw [eq]
    exact ((h.ys _).2.2 _).mpr ⟨by intro hi; simp [Net.live,hi],w⟩

theorem Readout.body_iff (h : Readout L G x v o) :
    (∃ w ∈ (makeProgram L G).words, ∀ g ∈ w, g.Pass (centres K v)) ↔ Body L G 0 x := by
  constructor
  · rintro ⟨w,m,a⟩
    obtain ⟨⟨⟨i,j⟩,bit⟩,b,rfl⟩ := List.mem_map.mp m
    rcases codes_iff.mp b with ⟨rfl,rfl⟩|⟨edge,selected⟩
    · obtain ⟨hi,f⟩ := (h.room_pass _).mp a
      exact ⟨i,hi,.inl f⟩
    obtain ⟨xs,ys⟩ := (word_pass h).mp a
    obtain ⟨hi,other⟩ := (h.horizontal_iff i j).mp xs
    exact ⟨i,hi,.inr ⟨j,edge,other,(h.port_iff (G.different i j edge)).mp ⟨bit,selected,ys⟩⟩⟩
  rintro ⟨i,hi,room|⟨j,edge,other,port⟩⟩
  · exact ⟨word L G ((i,i),false),List.mem_map.mpr ⟨_,codes_iff.mpr (.inl ⟨rfl,rfl⟩),rfl⟩,
      (h.room_pass i).mpr ⟨hi,room⟩⟩
  obtain ⟨bit,b,y⟩ := (h.port_iff (G.different i j edge)).mpr port
  exact ⟨word L G ((i,j),bit),List.mem_map.mpr ⟨_,codes_iff.mpr (.inr ⟨edge,b⟩),rfl⟩,
    (word_pass h).mpr ⟨(h.horizontal_iff i j).mpr ⟨hi,other⟩,y⟩⟩

theorem region_iff (L : Layout V J n m) (G : Net V J) (x : VecD K (n+m+1)) :
    (makeProgram L G).Region (absolute L G x) ↔ Region L G x := by
  constructor
  · rintro ⟨clip,v,h,wordOK⟩
    have box := (clip_iff (L:=L) (G:=G) (x:=x)).mp clip
    obtain ⟨v',o,q⟩ := readout_exists box
    have eq : v = v' := funext fun k => round_unique (h k) (q.inputs k)
    subst v'
    exact ⟨box,q.body_iff.mp wordOK⟩
  rintro ⟨box,body⟩
  obtain ⟨v,o,q⟩ := readout_exists box
  exact ⟨clip_iff.mpr box,v,q.inputs,q.body_iff.mpr body⟩

theorem raw_region (L : Layout V J n m) (G : Net V J) (y : VecD K (n+m+1)) :
    (makeProgram L G).Region y ↔ Region L G (relative L G y) := by
  rw [← region_iff,abs_rel]

end Station
end CriticalLayers
