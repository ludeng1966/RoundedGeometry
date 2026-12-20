import CriticalLayers.RoofProgram

/-! Local semantics of an upper-face flag. On y=9 no edge is
available, and the room that is used has a unique high coordinate. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d : Nat}
open Wiring
namespace Station
namespace Roof
variable {V : Type} {n : Nat} [DecidableEq V]
variable {L : Layout V (Fin 1) n 1} {G H : Net V (Fin 1)} {i j k : V}
variable {x y z : VecD K (n+1+1)} {r t u : K} {b b' : V → Bool}

def Space (L : Layout V (Fin 1) n 1) (G : Net V (Fin 1)) (b : V → Bool)
    (x : VecD K (n+1+1)) :=
  Region L G x ∧ x (L.Y 0) ≤ 9 ∧
    (x (L.Y 0) = 9 → ∀ i, 10 < x (L.X i) → b i = true)

theorem region (floor : G.inside = false) (L : Layout V (Fin 1) n 1) (b : V → Bool)
    (x : VecD K (n+1+1)) :
    (program L G b).Region (absolute L G x) ↔ Space L G b x := by
  constructor
  · rintro ⟨clipOK,v,h,w,mem,ok⟩
    obtain ⟨box,top⟩ := (clip floor).mp clipOK
    obtain ⟨v',o,m⟩ := readout_exists box
    have eq : v = v' := funext fun k => round_unique (h k) (m.inputs k)
    subst v'
    obtain ⟨⟨⟨i,j⟩,bit⟩,d,rfl⟩ := List.mem_map.mp mem
    obtain ⟨pass,extra⟩ := (row_iff floor box m).mp ok
    refine ⟨⟨box,m.body_iff.mp ⟨_,List.mem_map.mpr ⟨_,d,rfl⟩,pass⟩⟩,top,?_⟩
    intro atTop k high
    rcases codes_iff.mp d with ⟨rfl,rfl⟩|⟨edge,select⟩
    · have room := ((m.room_pass _).mp pass).2
      have e : k = i := by have := room k; grind
      subst k
      exact (extra rfl).resolve_left (by grind)
    have test := (m.port_iff (G.different i j edge)).mp ⟨bit,select,((word_pass m).mp pass).2⟩
    rw [show G.port i j = 0 by omega] at test
    simp [Window,gateHi,gateLo,floor] at test
    grind
  rintro ⟨⟨box,body⟩,top,extra⟩
  obtain ⟨v,o,m⟩ := readout_exists box
  obtain ⟨w,mem,pass⟩ := m.body_iff.mpr body
  obtain ⟨⟨⟨i,j⟩,bit⟩,d,rfl⟩ := List.mem_map.mp mem
  refine ⟨(clip floor).mpr ⟨box,top⟩,v,m.inputs,row L G b ((i,j),bit),
    List.mem_map.mpr ⟨_,d,rfl⟩,(row_iff floor box m).mpr ⟨pass,?_⟩⟩
  intro _
  have high := ((m.horizontal_iff i j).mp ((word_pass m).mp pass).1).1
  by_cases k : x (L.Y 0) < 9
  · exact .inl k
  exact .inr (extra (by grind) i (by grind))

theorem shift (floor : G.inside = false) (L : Layout V (Fin 1) n 1) (b : V → Bool) :
    Matches (Space L G b) (program L G b).Region (absolute (K:=K) L G) (relative L G) :=
  ⟨translation L G,fun x => (region floor L b x).symm⟩

theorem transfer (w : Shared G H) (m : InteriorD (Space L G b) x) : Space L H b' x := by
  obtain ⟨r,pos,h⟩ := m
  have a := w.move_interior (L:=L) (x:=x)
    (show InteriorD (Region L G) x from ⟨r,pos,fun y k => (h y k).1⟩)
  have u := (h _ (port_nudge L x pos (by grind : -r < r/2) (by grind))).2.1
  simp only [corner,Layout.at_y] at u
  exact ⟨a,by grind,by grind⟩

theorem interior (w : Shared G H) (floor : G.inside = false)
    (L : Layout V (Fin 1) n 1) (b b' : V → Bool) :
    InteriorD ((program L G b).Region (K:=K)) = InteriorD (program L H b').Region := by
  have eq : InteriorD (Space L G b (K:=K)) = InteriorD (Space L H b') :=
    same_interior (fun _ => transfer w) (fun _ => transfer w.symm)
  funext y
  obtain ⟨x,rfl⟩ : ∃ x, absolute L G x = y := ⟨_,abs_rel L G y⟩
  apply propext
  rw [← (shift floor L b).interior.map,w.floor_absolute floor L,
    ← (shift (w.form.symm.trans floor) L b').interior.map,eq]

theorem window (n0 : 0 ≤ r) :
    SafeMargin (Space L G b) r x ↔
    SafeMargin (Region L G) r x ∧ x (L.Y 0)+r ≤ 9 ∧
      (x (L.Y 0)+r = 9 → ∀ i, 10 < x (L.X i)+r → b i = true) := by
  constructor
  · intro h
    have m := h (fun j => x j+r) (fun _ => by grind)
    exact ⟨fun y k => (h y k).1,m.2⟩
  rintro ⟨ok,top,extra⟩ y k
  have u := k (L.Y 0)
  exact ⟨ok y k,by grind,fun _ i _ => extra (by grind) i (by have := k (L.X i); grind)⟩

end Roof
end Station
end CriticalLayers
