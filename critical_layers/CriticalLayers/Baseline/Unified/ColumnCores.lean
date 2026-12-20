import Unified.Tracks

/-! Move between two live slices in one station. For a phase change
the same lateral row works through all four intervening anchor steps.
Recenter vertically only after reaching the next live slice. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}
open Pillar
attribute [local instance] Semiring.natCast Ring.intCast
variable {p q : Site} {k l x z : Int} {j : Nat} {v : Port}

theorem station_route (lp : Live p.k) (lq : Live q.k)
    (a : Station (geom f) j v p) (b : Station (geom f) j v q)
    (same : idx j p.k = idx j q.k) : Route K f t p q := by
  let r := Port.lo f j v
  let s := Port.hi f j v
  let c := p.x
  let L := min (phase p.k) (phase q.k)
  let H := max (phase p.k) (phase q.k)
  let atPhase := fun o : Int => Site.mk (4*o+2) c (r+2-o)
  have valid := a.2.1
  have thick : r+8 ≤ s := (station_size valid).2.1
  have live (o : Int) : Live (4*o+2) := by unfold Live; omega
  have p0 := lp.form
  have q0 := lq.form
  have fixed (m : Int) (lo : 4*L+2 ≤ m) (hi : m ≤ 4*H+2) :
      Anchor f m ∧ Supported j m ∧ c = ((geom f).lay m).col j := by
    have a0 := a.column
    have b0 := b.column
    rw [← same] at b0
    have cond : Anchor f m ∧ inBlock j (idx j p.k) m := by
      unfold L at lo
      unfold H at hi
      by_cases vt : p.k ≤ q.k
      · exact ⟨anchor_between a.1 b.1 (by omega) (by omega),
          block_between a0.2.1 b0.2.1 (by omega) (by omega)⟩
      exact ⟨anchor_between b.1 a.1 (by omega) (by omega),
        block_between b0.2.1 a0.2.1 (by omega) (by omega)⟩
    exact ⟨cond.1,block_supported cond.2,a.2.2.2.1.trans
      ((geom f).fixed valid.1 a.1 cond.1 (idx_unique cond.2).symm)⟩
  have full (o : Int) (m : Int) (lo : 4*L+2 ≤ m) (hi : m ≤ 4*H+2)
      (l : 4*o+2 ≤ m) (u : m ≤ 4*(o+1)+2) :
      Station (geom f) j v ⟨m,c,r+2-o⟩ := by
    obtain ⟨e,h,k⟩ := fixed m lo hi
    refine ⟨e,valid,h,k,?_⟩
    change Band r s m (r+2-o)
    unfold Band; omega
  have here (o : Int) (lo : L ≤ o) (hi : o ≤ H) : Station (geom f) j v (atPhase o) :=
    full o _ (by omega) (by omega) (by omega) (by omega)
  have move : Route K f t (atPhase (phase p.k)) (atPhase (phase q.k)) := by
    apply intChain (R:=Route K f t) (fun h => h.rev) (fun h w => h.join w)
      atPhase (l:=L) (u:=H) (by unfold L; omega) (by unfold H; omega)
        (by unfold L; omega) (by unfold H; omega)
    · intro o l u
      exact .refl (here o l u).inSet (live o)
    intro o l u
    have cross : Route K f t (atPhase o) ⟨4*(o+1)+2,c,r+2-o⟩ :=
      .along (live o) (live (o+1)) (fun k a b =>
        (full o k (by omega) (by omega) a b).inSet) (by omega)
    exact cross.join (.vertical (full o _ (by omega) (by omega) (by omega) (by omega))
      (here (o+1) (by omega) (by omega)) (live (o+1)))
  have base (w : Site) (occ : Station (geom f) j v w) (l : Live w.k)
      (col : w.x = c) (lo : L ≤ phase w.k) (hi : phase w.k ≤ H) :
      Route K f t w (atPhase (phase w.k)) := by
    have h := here (phase w.k) lo hi
    have g : atPhase (phase w.k) = ⟨w.k,w.x,r+2-phase w.k⟩ := by
      simp only [atPhase,← l.form,← col]
    rw [g] at h ⊢
    exact .vertical occ h l
  have col : q.x=c := b.2.2.2.1.trans (fixed q.k (by unfold L; omega) (by unfold H; omega)).2.2.symm
  exact ((base p a lp rfl (by unfold L; omega) (by unfold H; omega)).join move).join
    (base q b lq col (by unfold L; omega) (by unfold H; omega)).rev

end Rails
end Unified
