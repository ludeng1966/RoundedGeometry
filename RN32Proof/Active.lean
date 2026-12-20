import RN32Proof.CertifiedE
import RN32Proof.ClippedQuotient
import RN32Proof.ExactSum
namespace RN
def ActiveD (s : Stmt) (o : Bool) (i : Nat) :=
  emptyBox s o = false ∧ Here s.words.size (spanY s o).a (spanY s o).b i ∧ liveND (block s o i)

theorem active_finiteD (s : Stmt) (o : Bool) : ∃ n, ∀ i, ActiveD s o i → i < n := by
  let y := spanY s o
  let m := s.words.size
  let N := 2*y.a.natAbs+2*y.b.natAbs+1
  refine ⟨2+(m+1)*N+m,?_⟩
  rintro i ⟨_,a,_⟩
  change Here m y.a y.b i at a
  have e : pack (layer m i) ≤ N := by unfold pack N; unfold Here at a; split <;> omega
  have t := Nat.mul_le_mul_left (m+1) e
  have eq := recode m i a.1
  unfold code at eq; have := a.2.1; omega

theorem active_plainD (s : Stmt) (o : Bool) (hd : 0 < s.axes.size) :
    Plain (fullGraph s o) = TileGraphD (ActiveD s o) (block s o) o := by
  funext i j; apply propext
  unfold fullGraph TileGraphD ActiveD
  split
  · rename_i e; simp [e,Plain]
  · rename_i e; rw [plain_edges _ _ _ _ _ _ hd]; grind

theorem active_markerD (s : Stmt) (o : Bool) {k : Nat} (hk : k < 2) (i : Nat) :
    fullGraph s o i k ↔ ActiveD s o i ∧ marked s o i k := by
  unfold fullGraph ActiveD; split
  · rename_i e; simp [e]
  · rename_i e; simp only [World,Here]; grind

theorem span_liveD {s : Stmt} {o : Bool} (e : emptyBox s o = false) {d : Nat}
    (h : d < s.axes.size) : (s.axes[d]!.span o).live := by
  rw [getElem!_pos s.axes d h]
  unfold emptyBox at e
  have a := Array.any_eq_false.mp e d h
  simp only [decide_eq_true_eq] at a
  unfold Seg.live; omega

theorem active_spanD {s : Stmt} {o : Bool} (_hd : 0 < s.axes.size) {i}
    (a : ActiveD s o i) (d : Fin (Dim s)) :
    let x := s.axes[d.val]!.span o
    x.a ≤ (block s o i d).a ∧ (block s o i d).b ≤ x.b := by
  by_cases z : d.val = 0
  · simpa only [block,cell,z,ite_true,spanY] using a.2.1.2.2
  let r := s.axes[d.val]!.span o
  let t := s.words[wordAt s.words.size i]![d.val-1]!
  have hr := span_liveD a.1 d.isLt
  have l := boundary_bounds r (layer s.words.size i) (t.a-1) hr
  have h := boundary_bounds r (layer s.words.size i) t.b hr
  simp only [block,cell,ite_eq_right z,cut]
  exact ⟨l.1,by change boundary r _ t.b - 1 ≤ r.b; omega⟩

def RankInD (s : Stmt) (o : Bool) (x : Point (Dim s)) :=
  ∀ d : Fin (Dim s), (s.axes[d.val]!.span o).has (x d)
def GuardD (s : Stmt) (hd : 0 < s.axes.size) (x : Point (Dim s)) :=
  ∃ w, w < s.words.size ∧ ∀ d : Fin (Dim s), d.val ≠ 0 →
    (s.words[w]![d.val-1]!).has (plus (q (x d)+q (x ⟨0,hd⟩)))
def ValidWordsD (s : Stmt) :=
  ∀ w, w < s.words.size → ∀ d : Fin (Dim s), d.val ≠ 0 →
    Valid s.words[w]![d.val-1]!.a ∧ Valid s.words[w]![d.val-1]!.b

theorem rank_nonemptyD {s : Stmt} {o : Bool} {x} (inside : RankInD s o x) :
    emptyBox s o = false := by
  unfold emptyBox
  apply Array.any_eq_false.mpr
  intro i hi t
  simp only [decide_eq_true_eq] at t
  have v := inside ⟨i,hi⟩
  simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq,getElem!_pos s.axes i hi] at v; omega

theorem guard_unionD {s : Stmt} {o : Bool} (hd : 0 < s.axes.size) (valid : ValidWordsD s)
    {x : Point (Dim s)} (inside : RankInD s o x) :
    GuardD s hd x ↔ ∃ i, ActiveD s o i ∧ ∀ d, (block s o i d).has (x d) := by
  let z : Fin (Dim s) := ⟨0,hd⟩
  have e := rank_nonemptyD inside
  have cutEq (w) (hw : w < s.words.size) (d : Fin (Dim s)) (h : d.val ≠ 0) :
      (cut s o d.val w (x z)).has (x d) ↔
        (s.words[w]![d.val-1]!).has (plus (q (x d)+q (x z))) := by
    have a := inside d
    simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq] at a ⊢
    exact cut_iff _ _ (span_liveD e d.isLt) (valid w hw d h).1 (valid w hw d h).2 _ _ a.1 a.2
  constructor
  · rintro ⟨w,hw,h⟩
    let i := code s.words.size (x z) w
    have g := decode s.words.size (x z) w (by omega)
    have hit (d : Fin (Dim s)) : (block s o i d).has (x d) := by
      simp only [i,block,cell,g.1,g.2]
      split
      · rename_i u; have eq : d = z := Fin.ext u; rw [eq]; simp [Seg.has]
      · rename_i u; exact (cutEq w hw d u).mpr (h d u)
    refine ⟨i,⟨e,?_,?_⟩,hit⟩
    · have a := inside z
      simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq] at a
      unfold Here i; rw [g.1,g.2]; exact ⟨by unfold code;omega,hw,a⟩
    · intro d; have := hit d; simp only [Seg.has,Bool.and_eq_true,decide_eq_true_eq,Seg.live] at *; omega
  · rintro ⟨i,a,h⟩
    have m := h z
    simp only [block,cell,z,ite_true,Seg.has,Bool.and_eq_true,decide_eq_true_eq] at m
    have eq : layer s.words.size i = x z := Int.le_antisymm m.1 m.2
    refine ⟨_,a.2.1.2.1,?_⟩
    intro d t
    apply (cutEq _ a.2.1.2.1 d t).mp
    simpa only [block,cell,ite_eq_right t,eq] using h d
end RN