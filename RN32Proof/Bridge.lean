import RN32Proof.CellSpace
import RN32Proof.VerifiedChecker
namespace RN
variable {D : Nat} {x y : Box D}
theorem total_geometry (hx : liveND x) (hy : liveND y) :
    touch false x y ↔
      (∃ p, region x p ∧ (starSpace D).closure (region y) p) ∨
      (∃ p, region y p ∧ (starSpace D).closure (region x) p) := by
  rw [true_contact _ _ hx hy]; simp [touch_spec,contactP]
theorem open_geometry (hx : liveND x) (hy : liveND y) :
    touch true x y ↔ face x y := by
  rw [face_iff _ _ hx hy]; simp [touch_spec,contactP]
theorem no_skip {s : Stmt} {o : Bool} {i j : Nat} (hd : 0 < s.axes.size)
    (h : touch o (block s o i) (block s o j)) :
    layer s.words.size i ≤ layer s.words.size j + 1 ∧
    layer s.words.size j ≤ layer s.words.size i + 1 := by
  let z : Fin (Dim s) := ⟨0,hd⟩
  have t := (touch_spec _ _ _).mp h
  have g : near (block s o i z) (block s o j z) ∨ owns (block s o i z) (block s o j z) ∨
      owns (block s o j z) (block s o i z) := by
    unfold contactP at t
    split at t
    · exact .inl (t.1 z)
    · exact .inr (t.imp (· z) (· z))
  simp only [block,cell,z,ite_true,near,owns,overlap,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq] at g
  omega
theorem plain_edges (s : Stmt) (o : Bool) (l h : Int) (i j : Nat) (hd : 0 < s.axes.size) :
    Plain (World s o l h) i j ↔ Here s.words.size l h i ∧ Here s.words.size l h j ∧
      liveND (block s o i) ∧ liveND (block s o j) ∧ touch o (block s o i) (block s o j) := by
  constructor
  · rintro ⟨_,u,a,b,m|⟨c,d,_,_,t⟩⟩
    · have := m.1; omega
    · exact ⟨a,c,b,d,t⟩
  · rintro ⟨a,c,b,d,t⟩
    exact ⟨a.1,c.1,a,b,.inr ⟨c,d,(no_skip hd t).1,(no_skip hd t).2,t⟩⟩

-- An orthant is a list of independent axis choices.
def orthants : List (Nat × Array Int) → List (List (Nat × Int))
  | [] => [[]]
  | (i,a)::xs => a.toList.flatMap fun z => (orthants xs).map ((i,z) :: ·)
def Covers (axes : List (Nat × Array Int)) (boxes : List (Array Seg)) :=
  ∀ p ∈ orthants axes, ∃ b ∈ boxes, ∀ t ∈ p, b[t.1]!.has t.2
theorem star_correct (axes : List (Nat × Array Int)) (boxes : List (Array Seg))
    (hne : ∀ t ∈ axes, t.2.toList ≠ []) :
    covers_hypercube axes boxes ↔ Covers axes boxes := by
  induction axes generalizing boxes with
  | nil =>
    cases boxes <;> simp [covers_hypercube,Covers,orthants]
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    have tail : ∀ t ∈ xs, t.2.toList ≠ [] := fun t h => hne t (List.mem_cons_of_mem _ h)
    have nonempty (ys : List (Nat × Array Int)) (h : ∀ t ∈ ys, t.2.toList ≠ []) :
        ∃ p, p ∈ orthants ys := by
      induction ys with
      | nil => exact ⟨[],by simp [orthants]⟩
      | cons u us rec =>
        obtain ⟨k,b⟩ := u
        obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil b.toList (h (k,b) (by simp))
        obtain ⟨p,hp⟩ := rec (fun t ht => h t (List.mem_cons_of_mem _ ht))
        exact ⟨(k,z)::p,List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr ⟨p,hp,rfl⟩⟩⟩
    rw [covers_hypercube,Bool.and_eq_true]
    constructor
    · rintro ⟨_,all⟩ p hp
      simp only [orthants,List.mem_flatMap,List.mem_map] at hp
      obtain ⟨z,hz,q,hq,rfl⟩ := hp
      have hz' : z ∈ a := by simpa using hz
      have sub := (ih _ tail).mp (Array.all_eq_true_iff_forall_mem.mp all z hz')
      obtain ⟨b,hb,u⟩ := sub q hq
      rw [List.mem_filter] at hb
      exact ⟨b,hb.1,by simp [hb.2]; exact fun i j => u (i,j)⟩
    · intro cover
      obtain ⟨p,hp⟩ := nonempty _ hne
      obtain ⟨b,hb,_⟩ := cover p hp
      refine ⟨by cases boxes <;> simp_all only [List.not_mem_nil,List.isEmpty,Bool.not_false],?_⟩
      apply Array.all_eq_true_iff_forall_mem.mpr
      intro z hz
      apply (ih _ tail).mpr
      intro q hq
      have hp' : (i,z)::q ∈ orthants ((i,a)::xs) :=
        List.mem_flatMap.mpr ⟨z,by simpa using hz,List.mem_map.mpr ⟨q,hq,rfl⟩⟩
      obtain ⟨c,hc,u⟩ := cover _ hp'
      exact ⟨c,List.mem_filter.mpr ⟨hc,u (i,z) (by simp)⟩,fun t h => u t (List.mem_cons_of_mem _ h)⟩
end RN

