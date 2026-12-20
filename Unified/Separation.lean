import Unified.Escape

/-! Above the live half-width the eroded region lies entirely in the
station subcomplex. Contact preserves the port of every station. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}
open Pillar
attribute [local instance] Semiring.natCast Ring.intCast
variable {p q : Site} {k l x z : Int} {j : Nat} {v : Port}

theorem occupied_box (o : Occupied (geom f) p) : Frame.Box f p := by
  rw [← old_exact] at o
  exact o.1

theorem posts_box (o : Posts f p) : Frame.Box f p := occupied_box (.inl o)

theorem original_regular (f : Formula) (K : Type) [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [Field K] [OrderedRing K] (t : Nat) :
    (cells f (delta K f t)).Regular (Occupied (geom f)) := by
  rw [← old_exact]
  exact regular_grid (delta_pos K f t) _ _

theorem posts_chains (f : Formula) (K : Type) [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [Field K] [OrderedRing K] (t : Nat) :
    (cells f (delta K f t)).Chains (Posts f) Touch := by
  have g := original_regular f K t
  have r : (cells f (delta K f t)).Regular (Posts f) :=
    ⟨fun a => g.hull (.inl a),fun a => g.openSlot (.inl a),
      fun a b => g.common (.inl a) (.inl b)⟩
  exact Products.chains_of_contacts r ((finite_box f).sub (fun _ h => posts_box h))
    fun _ _ a b _ u w => .step a b (raw_meeting (delta_pos K f t) (posts_box a) (posts_box b) u w)

theorem no_station_path (f : Formula) :
    ¬ Walk Touch (Posts f) (start f) (stop f) := by
  rw [starting,stopping]
  intro w
  have same := w.paint (fun p v => ∃ j, Station (geom f) j v p)
    (fun _ h => by obtain ⟨j,v,h⟩ := h; exact ⟨v,j,h⟩) (fun p _ => Touch.self p)
    (fun _ _ _ _ edge _ _ a b => by
      obtain ⟨_,r⟩ := a
      obtain ⟨_,s⟩ := b
      exact (station_contact r s edge).2.1)
  have bad : Port.low = Port.high := same _ _ ⟨_,entry_ok _⟩ ⟨_,exit_ok _⟩
  contradiction

theorem separation (complete : CompleteD K) (h : step K f t < e) :
    ¬ ArcD (SafeMargin (ShiftedPhysical f K t (words f false 0)) e)
      (ShiftedProbe f K t (start f)) (ShiftedProbe f K t (stop f)) := by
  rw [original_eq,shift_probe,shift_probe]
  intro path
  have d := delta_pos K f t
  have g := regular_grid d f (words f false 0)
  have z : 2*(0:K)<delta K f t := by grind
  have u := (probe_room d z (p:=start f) (.inl rfl)).member g (probe_sites f).1 (by grind)
  have v := (probe_room d z (p:=stop f) (.inr rfl)).member g (probe_sites f).2 (by grind)
  have l : Posts f (start f) := by rw [starting]; exact ⟨_,_,entry_ok _⟩
  have r : Posts f (stop f) := by rw [stopping]; exact ⟨_,_,exit_ok _⟩
  exact no_station_path f (posts_chains f K t _ _ l r _ _ u v
    ((path.mono (fun _ s => projects h s)).same complete))

end Rails
end Unified
