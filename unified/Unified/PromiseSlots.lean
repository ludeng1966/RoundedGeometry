import Unified.PromiseMetric

/-! Physical target slots on the old x and z axes. Their four-unit
clearance covers both end ties and the displacement of a path centre. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}

open Pillar
namespace Endpoint
attribute [local instance] Semiring.natCast Ring.intCast
variable {p q : Site} {k l x z : Int} {j : Nat} {v : Port} {b c : Bool}

variable {y : K}

theorem side_slot {i : Fin 3} (ne : i ≠ 0)
    (l : first f i < k) (u : k < last f i)
    (a : C K f k-2 ≤ y) (h : y ≤ C K f k+2) : Cut f i k y := by
  have m := granular_room (pos K f) (side_granular f i ne)
    (by have := Frame.unit_pos f; omega) l u
  rw [side_length] at m
  exact RealAxis.slot_inside (pos K f) (by omega) (by omega) (by grind) (by grind)

theorem x_slot (a : X K f-2 ≤ y) (h : y ≤ X K f+2) :
    Cut f 1 (rank f (rootX f)) y := by
  have m := probe_strict f (start f) (.inl rfl) 1
  exact side_slot (by decide) m.1 m.2 a h

theorem left_inside (f : Formula) :
    first f 1 < rank f (farL f+1) ∧ rank f (farL f+1) < last f 1 := by
  have := root_space f
  change rank f (farL f) < _ ∧ _ < rank f (xHi f)
  unfold rank; omega

theorem left_slot (a : L K f-2 ≤ y) (h : y ≤ L K f+2) :
    Cut f 1 (rank f (farL f+1)) y :=
  side_slot (by decide) (left_inside f).1 (left_inside f).2 a h

theorem x_space (f : Formula) : L K f+2 ≤ X K f := by
  have a := left_inside f
  have m := granular_mid (pos K f) (side_granular f 1 (by decide))
    (by have := Frame.unit_pos f; omega) (Int.le_of_lt a.1) a.2
  rw [side_length] at m
  have t : C K f (rank f (farL f+1)+1) ≤ X K f :=
    (center_le (pos K f) _ _ _).mpr (by have := root_space f; unfold rank; omega)
  unfold L; grind

theorem x_slots (l : L K f ≤ y) (u : y ≤ X K f+1) :
    ∃ i, farL f+1 ≤ i ∧ i ≤ rootX f ∧ Cut f 1 (rank f i) y := by
  have v := root_space f
  obtain ⟨j,a,h,m⟩ := span_slot
    (show rank f (farL f+1) ≤ rank f (rootX f) by unfold rank; omega)
    (left_slot (y:=L K f) (by grind) (by grind))
    (x_slot (y:=X K f+1) (by grind) (by grind)) l u
  exact ⟨j+block f (baseExp f),by unfold rank at a; omega,by unfold rank at h; omega,
    by rwa [show rank f (j+block f (baseExp f))=j by unfold rank; omega]⟩

theorem z_slot (a : Z K f b-2 ≤ y) (h : y ≤ Z K f b+2) :
    Cut f 2 (rank f (zInput f (rowZ f b))) y := by
  have m := probe_strict f (tip f b) (by cases b <;> simp [tip]) 2
  exact side_slot (by decide) m.1 m.2 a h

theorem z_order (f : Formula) : rowZ f false ≤ rowZ f true := by
  simp [rowZ,tip,stop,start,H]; omega

theorem z_space (f : Formula) : Z K f false ≤ Z K f true :=
  (center_le (pos K f) _ _ _).mpr (by have := z_order f; unfold rank zInput; omega)

theorem z_slots (l : Z K f false-1 ≤ y) (u : y ≤ Z K f true+1) :
    ∃ z, rowZ f false ≤ z ∧ z ≤ rowZ f true ∧ Cut f 2 (rank f (zInput f z)) y := by
  obtain ⟨j,a,h,m⟩ := span_slot
    (show rank f (zInput f (rowZ f false)) ≤ rank f (zInput f (rowZ f true)) by
      have := z_order f; unfold rank zInput; omega)
    (z_slot (y:=Z K f false-1) (by grind) (by grind))
    (z_slot (y:=Z K f true+1) (by grind) (by grind)) l u
  refine ⟨j+block f (baseExp f)+block f 2+9*ticks f/8,?_,?_,?_⟩
  · unfold rank zInput at a; omega
  · unfold rank zInput at h; omega
  rwa [show rank f (zInput f (j+block f (baseExp f)+block f 2+9*ticks f/8))=j by
    unfold rank zInput; omega]

theorem vertical_slot (a : Cut f 2 (rank f (zInput f z)) y) : Vertical f z := by
  have m := RealAxis.slot_idx (pos K f) a
  have := tick_mod f
  simp [first,last,coords,triple,rank,zInput] at m
  unfold Vertical; omega



theorem row_band (b : Bool) (l : edgeK f-2 ≤ k) (u : k ≤ probeK f) :
    Band (bandLo f b) (bandHi f b) k (rowZ f b) := by
  have := scale_mod f.n
  unfold edgeK at l
  cases b <;>
    simp [Band,bandLo,bandHi,port,Port.lo,Port.hi,Wiring.t,rowZ,tip,stop,start,phase,probeK,H] at u ⊢ <;>
    omega

theorem cross_band (l : rowZ f false ≤ z) (u : z ≤ rowZ f true) :
    Band 0 (H f) (pinK f) z := by
  have a := row_band (f:=f) (k:=pinK f) false (by unfold pinK; omega)
    (by unfold pinK edgeK probeK; omega)
  have b := row_band (f:=f) (k:=pinK f) true (by unfold pinK; omega)
    (by unfold pinK edgeK probeK; omega)
  have := band_limits f false; have := band_limits f true
  unfold Band at *; omega

theorem left_old (f : Formula) : C K f (first f 1) ≤ L K f :=
  (center_le (pos K f) _ _ _).mpr (Int.le_of_lt (left_inside f).1)

theorem restrict_left (a : Cut f 1 (rank f x) y) (l : L K f ≤ y) :
    farL f+1 ≤ x := by
  have m := RealAxis.slot_idx (pos K f) (l:=rank f (farL f+1)) (u:=last f 1)
    (i:=rank f x) (x:=y) ⟨⟨l,a.1.2⟩,a.2⟩
  unfold rank at m; omega

theorem left_pair (a : Cut f 1 (rank f x) y) (h : y ≤ L K f+1) :
    x ≤ farL f+1 := by
  by_cases s : y ≤ L K f
  · have m := RealAxis.slot_idx (pos K f) (l:=first f 1) (u:=rank f (farL f+1))
      (i:=rank f x) (x:=y) ⟨⟨a.1.1,s⟩,a.2⟩
    unfold rank at m; omega
  have := RealAxis.unique (pos K f) a.2 (left_slot (by grind) (by grind)).2
  unfold rank at this; omega

end Endpoint
end Rails
end Unified
