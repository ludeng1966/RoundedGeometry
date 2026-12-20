import Unified.ColumnCores

/-!
Transport a walk without choosing a center in an odd cell. A visit to a
non-live vertex is recorded by the last reachable live vertex on the
same station. This also handles columns truncated by an anchor clip.
-/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring Wiring.Frame Margin
namespace Rails
variable {f : Formula} {t : Nat} {e : K}
open Pillar
attribute [local instance] Semiring.natCast Ring.intCast
variable {p q : Site} {k l x z : Int} {j : Nat} {v : Port}

variable {source : Site}

def SamePost (f : Formula) (p q : Site) :=
  ∃ j v, Station (geom f) j v p ∧ Station (geom f) j v q ∧ idx j p.k = idx j q.k

theorem SamePost.symm (h : SamePost f p q) : SamePost f q p := by
  obtain ⟨j,v,a,b,m⟩ := h
  exact ⟨j,v,b,a,m.symm⟩

theorem SamePost.trans {r : Site} (g : SamePost f p q) (h : SamePost f q r) :
    SamePost f p r := by
  obtain ⟨i,u,a,b,l⟩ := g
  obtain ⟨j,v,c,d,m⟩ := h
  obtain ⟨rfl,rfl,_⟩ := station_contact b c (Touch.self _)
  exact ⟨_,_,a,d,l.trans m⟩

theorem facet_post (a : Occupied (geom f) p) (b : Occupied (geom f) q)
    (edge : Facet p q) (n : ¬ Live q.k) : SamePost f p q := by
  obtain ⟨j,v,g⟩ : Posts f q := b.elim id (fun u => False.elim (n u.2.1))
  by_cases live : Live p.k
  · have e : p.k ≠ q.k := fun h => n (h ▸ live)
    have u := g.lift edge.1.1 a.anchor live
    have t : ⟨p.k,q.x,q.z⟩ = p := by
      have pair : p.x=q.x ∧ p.z=q.z := by rcases edge.2 with h|h|h <;> grind
      rw [← pair.1,← pair.2]
    rw [t] at u
    exact ⟨j,v,u.1,g,u.2.symm⟩
  obtain ⟨i,w,h⟩ : Posts f p := a.elim id (fun u => False.elim (live u.2.1))
  obtain ⟨rfl,rfl,s⟩ := station_contact h g edge.1
  exact ⟨_,_,h,g,s⟩

def Visit (K : Type) [LE K] [LT K] [Field K] (f : Formula) (t : Nat) (source p : Site) :=
  ∃ r, Live r.k ∧ Route K f t source r ∧ (r=p ∨ SamePost f r p)

theorem Visit.arrive (h : Visit K f t source p) (m : Live p.k) : Route K f t source p := by
  obtain ⟨r,l,path,rfl|⟨_,_,a,b,e⟩⟩ := h
  · exact path
  exact path.join (station_route l m a b e)

omit [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem Visit.on_post (h : Visit K f t source p) (g : SamePost f p q) :
    Visit K f t source q := by
  obtain ⟨r,l,path,e⟩ := h
  refine ⟨r,l,path,.inr ?_⟩
  rcases e with rfl | m
  · exact g
  exact m.trans g

theorem Visit.next (h : Visit K f t source p) (a : Occupied (geom f) p)
    (b : Occupied (geom f) q) (edge : Facet p q) : Visit K f t source q := by
  by_cases l : Live p.k
  · by_cases r : Live q.k
    · exact ⟨q,r,(h.arrive l).join (.facet a b l r edge),.inl rfl⟩
    exact h.on_post (facet_post a b edge r)
  exact h.on_post (facet_post b a edge.flip l).symm

theorem cross_walk (h : Walk Facet (Occupied (geom f)) p q) :
    Visit K f t source p ↔ Visit K f t source q := by
  induction h with
  | point _ => exact Iff.rfl
  | step a b h => exact ⟨fun m => m.next a b h,fun m => m.next b a h.flip⟩
  | rev _ ih => exact ih.symm
  | join _ _ u v => exact u.trans v

theorem live_path (h : Walk Facet (Occupied (geom f)) p q)
    (lp : Live p.k) (lq : Live q.k) : Route K f t p q :=
  ((cross_walk (K:=K) (t:=t) (source:=p) h).mp
    ⟨p,lp,.refl h.ends.1 lp,.inl rfl⟩).arrive lq

theorem at_threshold (truth : Truth f) :
    PolyD (SafeMargin (ShiftedPhysical f K t (words f false 0)) (step K f t))
      (ShiftedProbe f K t (start f)) (ShiftedProbe f K t (stop f)) := by
  have walk := (rank_truth f facetTrack).mpr truth
  rw [old_exact] at walk
  have path := live_path (K:=K) (t:=t) walk (first_anchor f).1 (first_anchor f).1
  unfold Route at path
  rw [core_probe f t (.inl rfl),core_probe f t (.inr rfl)] at path
  rwa [original_eq,shift_probe,shift_probe]

end Rails
end Unified
