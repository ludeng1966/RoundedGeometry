import Unified.BinaryView

/-! Turn the default zero-scale solver run into an answer at any
successful certificate scale on the same bytes. -/
open Lean.Grind Std
namespace Unified
variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
open RN Wiring
namespace Legacy
variable {s : Stmt} {D : DenQ} {c : Scene s}

variable {file eps : String} {o : Option (Rat × Bool)}

def View.bounded (a : View) :=
  ∀ i, dyadicD (K:=Rat) (wall (-top-1)) < a.lo i ∧ a.lo i ≤ a.hi i ∧
    a.hi i < dyadicD (wall top)

theorem view_bounded (a : InputQ) :
    (view a).bounded ↔ SceneFiniteD a.den a.scene := by
  simp only [View.bounded,view,pinsRatD,tick_val,SceneFiniteD,sceneBandD,
    ← vw a.den,emb_ltD (val_order (K:=Rat) a.den),emb_leD (val_order (K:=Rat) a.den)]

theorem rescale (complete : CompleteD K) (out : exact file = .ok o) {a : InputQ}
    (p : parseQ file eps = some a) :
    0 < Dim a.stmt ∧ SceneFiniteD a.den a.scene ∧
      AnswerSpecD (RegionQ (K:=K) a.den a.scene) (lift a.den a.scene.p)
        (lift a.den a.scene.b) o := by
  obtain ⟨b,q,hd,ok,spec⟩ := from_exact complete file out
  have same := same_view p q
  have dim : 0 < (view a).d := by rw [same]; exact hd
  have bound := (view_bounded a).mp (by rw [same,view_bounded]; exact ok)
  refine ⟨dim,bound,?_⟩
  have eq := (from_view same dim hd).trans ((answer complete hd ok (parsed_valid q)).unique spec)
  rw [← eq]
  exact answer complete dim bound (parsed_valid p)

theorem magic (p : parseAll statement file = .ok s) :
    ∃ ts, splitQ file = "U11E" :: ts := by
  have occ : ∃ ts, statement.run (splitQ file) = .ok (s,ts) := by
    unfold parseAll at p
    unfold splitQ
    generalize e : StateT.run statement _ = v at p ⊢
    cases v with
    | error => contradiction
    | ok z =>
      obtain ⟨u,t⟩ := z
      cases t with
      | nil =>
        change Except.ok (ε:=String) u = .ok s at p
        cases p; exact ⟨[],rfl⟩
      | cons => contradiction
  have rest {hd : String} {tl ts : List String} {g : String → Parse Stmt}
      (h : (token >>= g).run (hd::tl) = .ok (s,ts)) : Occurs (g hd) s :=
    ⟨tl,ts,h⟩
  obtain ⟨ts,h⟩ := occ
  unfold statement at h
  cases a : splitQ file with
  | nil => rw [a] at h; contradiction
  | cons hd tl =>
    rw [a] at h
    obtain ⟨_,req,_⟩ := bind_occurs (rest h)
    have g := req_occurs req
    exact ⟨tl,by rw [beq_iff_eq.mp g]; rfl⟩

theorem overlap (complete : CompleteD K) (out : exact file = .ok o)
    (p : parseAll statement file = .ok s) :
    AnswerSpecD (PhysicalD s (dyadicD (K:=K))) (liftMargin (pinMargin s 0))
      (liftMargin (pinMargin s 1)) o := by
  obtain ⟨b,q,_,_,spec⟩ := from_exact complete file out
  obtain ⟨ts,m⟩ := magic p
  rw [parseQ,m] at q
  change binaryQ file "0" none = some b at q
  unfold binaryQ at q
  rw [p] at q
  obtain ⟨_,_,q⟩ := one_read q
  obtain ⟨d,_,q⟩ := one_read q
  rw [← Option.some.inj q] at spec
  unfold RegionQ lift at spec
  simp only [Int.add_zero,vscale] at spec
  exact spec

end Legacy
end Unified
