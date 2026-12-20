import CriticalLayers.ProfilePaths

/-! Realize every coherent completion of a numerical table at once.
The ambient dimension, box, cuts, pins and entire clearance field are
chosen before the first endpoint bit. Only membership of faces changes. -/
open Lean.Grind Std RN Unified
namespace CriticalLayers.Profile
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d n : Nat}
variable {H : Matrix K n} {B D : Bits n} {i j k : Fin n}
variable {u v r t a b : K} {x y z : VecD K (n+1)}


theorem colour (nr : 0 ≤ r) (safe : SafeMargin (space H a B) r x) :
    ∃ i : Fin n, a < x i.succ := (safe x (fun _ => by grind)).2.1

def together (H : Matrix K n) (B : Bits n) (r : K) (i j : Fin n) :=
  i=j ∨ link H B r i j

theorem cooccur (s : Scale H a) (nr : 0 ≤ r) (safe : SafeMargin (space H a B) r x)
    (hi : a < x i.succ) (hj : a < x j.succ) : together H B r i j := by
  by_cases same : i=j
  · exact .inl same
  right
  have m (u : K) (low : -r ≤ u) (high : u ≤ r) :
      -(H i j) ≤ x 0+u ∧ within (H i j) (B i j) (x 0+u) := by
    let z := lift (x 0+u) (fun k : Fin n => x k.succ)
    have h : ClosedBallD x r z := by
      intro k
      cases k using Fin.cases <;> simp only [z,lift_zero,lift_succ] <;> grind
    have := s.pos
    exact (safe z h).2.2.2 i j same (by change 0 ≤ x i.succ; grind)
      (by change 0 ≤ x j.succ; grind)
  have lower := (m (-r) (by grind) (by grind)).1
  have upper := (m r (by grind) (by grind)).2
  unfold link within at *
  grind

theorem necessary (complete : CompleteD K) (s : Scale H a) (ok : Coherent H B)
    (nr : 0 ≤ r) (w : ArcD (SafeMargin (space H a B) r) (pins a i) (pins a j)) :
    link H B r i j := by
  have c := w.same complete
  by_cases eq : i=j
  · subst j; exact (pin_iff s nr).mp c.ends.1
  have rev {i j} (m : together H B r i j) : together H B r j i :=
    m.imp Eq.symm (fun w => ok.rev nr w)
  have chain {i j k} (m : together H B r i j) (v : together H B r j k) : together H B r i k := by
    rcases m with rfl | h
    · exact v
    rcases v with rfl | g
    · exact .inr h
    exact .inr (ok.join nr h g)
  have top (i : Fin n) : a < pins a i i.succ := by
    simp only [pins,pinAt,lift_succ,ite_true]; have := s.pos; grind
  refine Or.resolve_left (relayD (fun z (k : Fin n) => a < z k.succ) (together H B r)
    rev chain (fun _ => colour nr) ?_ c.ends.1 c.ends.2 c.colours (top i) (top j)) eq
  intro x safe
  obtain ⟨k,h⟩ := colour nr safe
  refine ⟨x k.succ - a,by grind,?_⟩
  intro y near m l v u t
  have g : a < y k.succ := by have := near k.succ; grind
  exact chain (cooccur s nr safe u h) (cooccur s nr m g t)

theorem realizes (complete : CompleteD K) (s : Scale H a) :
    Realizes H B (space H a B) (pins a) ↔ Coherent H B := by
  refine ⟨fun w => w.necessary,?_⟩
  intro ok r nr i j
  exact ⟨necessary complete s ok nr,fun h => (path s ok nr h).arc⟩

theorem universal (complete : CompleteD K) (H : Matrix K n)
    (nonneg : ∀ i j, 0 ≤ H i j) :
    ∃ (lo hi : VecD K (n+1)) (W : CutsD K (n+1)) (p : Fin n → VecD K (n+1))
        (c : VecD K (n+1) → K) (build : Bits n → VecD K (n+1) → Prop),
      (∀ i j, p i = p j → i=j) ∧
      (∀ B, OnGrid W (build B) ∧ (∀ x, build B x → InsideBoxD lo hi x) ∧ FieldOf (build B) c) ∧
      ∀ B, (Realizes H B (build B) p ↔ Coherent H B) ∧
        (Coherent H B ↔ ∃ d, ∃ (S : VecD K d → Prop) (pins : Fin n → VecD K d),
           Realizes H B S pins) := by
  obtain ⟨a,s⟩ := scale_exists nonneg
  obtain ⟨c,f⟩ := common_field complete H a
  exact ⟨fun _ => -(4*a),fun _ => 4*a,cuts H a,pins a,c,space H a,
    fun _ _ => distinct s.pos,fun B => ⟨grid H a B,fun _ h => h.1,f B⟩,fun B =>
    ⟨realizes complete s,fun w => ⟨_,_,_,(realizes (B:=B) complete s).mpr w⟩,
      fun ⟨_,_,_,w⟩ => w.necessary⟩⟩

end CriticalLayers.Profile
