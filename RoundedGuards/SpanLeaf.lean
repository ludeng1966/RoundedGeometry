import SpanBands
namespace Wiring.Rows.Template
open Pillar
variable {f : Spec} {i j : Nat} {M : Int → Prop} {E : Site → Site → Prop}

def pairX (f : Spec) (i : Nat) :=
  splitAtMarks (wide f) [mark f ⟨i,false⟩]
def accepted (f : Spec) (M : Int → Prop) (p : Site) :=
  M p.k ∧ Full f p.x ∧ ∃ i, i < f.r ∧ band f i p.k p.z ∧
    ∃ I ∈ pairX f i, Interval.Uses f p.k p.x I
def port (f : Spec) (j i : Nat) (s : Bool) : Site :=
  ⟨liveK j,core f s,Z f (10*i+3)⟩

theorem pairs_size (f : Spec) (h : i < f.r) : (pairX f i).length = 2 := by
  let t : Mark := ⟨i,false⟩
  have b := exp_small (f:=f) (t:=t) h
  have e := mark_bounds f b.1 b.2 t.prime
  have := block_mono f (i:=exp t-1) (j:=peak f) (by omega)
  have := block_mono f (i:=2) (j:=exp t-1) (by omega)
  have := tick_size f
  have k : farL f < mark f t ∧ mark f t < xmax f := by
    unfold farL mark xmax; omega
  change (splitAtMarks (wide f) [mark f t]).length = 2
  simp [splitAtMarks,cut,wide,k.1,k.2,Int.not_lt.mpr (Int.le_of_lt k.1),
    Int.not_lt.mpr (Int.le_of_lt k.2)]

theorem pair_iff {k x : Int} (a : Anch f k) (u : Full f x) :
    (∃ I ∈ pairX f i, Interval.Uses f k x I) ↔ ¬ Hit f k x (mark f ⟨i,false⟩) := by
  rw [pairX,split_accepts,and_iff_right (show Interval.Uses f k x (wide f)
    from full_span a u)]; simp

theorem signature (a : j < N f) (b : i < f.r) (m : M (liveK j))
    (near : ∀ k, M k → Next (liveK j) k) (t : Track E) :
    Walk E (accepted f M) (port f j i false) (port f j i true) ↔ gray j i = false := by
  have ax := anch a
  have all (k) (h : M k) : Anch f k := by
    have n := near _ h
    unfold Next liveK at n; unfold Anch; omega
  constructor
  · intro w
    by_cases g : gray j i = false
    · exact g
    have h : gray j i = true := by cases e : gray j i <;> simp [e] at g ⊢
    let cut := loc f (liveK j) ⟨i,false⟩
    let label := fun p : Site => fun s : Nat × Bool =>
      s.1 < f.r ∧ band f s.1 p.k p.z ∧
        (∃ I ∈ pairX f s.1, Interval.Uses f p.k p.x I) ∧
        s.2 = decide (s.1 = i ∧ p.x < cut)
    have paint (p) (u : accepted f M p) : ∃ s, label p s := by
      obtain ⟨_,_,l,r,y,q⟩ := u
      exact ⟨(l,decide (l=i ∧ p.x < cut)),r,y,q,rfl⟩
    have no (p : Site) (u : accepted f M p) (v : ∃ I ∈ pairX f i, Interval.Uses f p.k p.x I) :
        p.x ≠ cut := fun e => (pair_iff (all _ u.1) u.2.1).mp v
          ((flank_hit a b (near _ u.1) h _).mpr e)
    have step (p q) (u : accepted f M p) (v : accepted f M q) (edge : E p q)
        (s r) (l : label p s) (y : label q r) : s=r := by
      obtain ⟨s,c⟩ := s; obtain ⟨r,d⟩ := r
      change s < _ ∧ band f s _ _ ∧ _ ∧ c = decide (s=i ∧ p.x<cut) at l
      change r < _ ∧ band f r _ _ ∧ _ ∧ d = decide (r=i ∧ q.x<cut) at y
      have eq := band_separate (all _ u.1) (all _ v.1) l.1 y.1 l.2.1 y.2.1 (t.upper _ _ edge).2.2
      subst r
      rw [l.2.2.2,y.2.2.2]
      by_cases e : s=i
      · subst s
        have := no p u l.2.2.1
        have := no q v y.2.2.1
        have n := (t.upper _ _ edge).2.1
        unfold Next at n
        simp; omega
      simp [e]
    have ends (s : Bool) (u : accepted f M (port f j i s)) :
        label (port f j i s) (i,!s) := by
      have r := core_band ax b
      obtain ⟨_,_,l,d,g,w⟩ := u
      have e := band_separate ax ax b d r g (by simp [Next,port]; omega)
      subst l
      refine ⟨b,r,w,?_⟩
      have v := inside ax (t:=⟨i,false⟩) b
      have := core_bounds f
      cases s <;> simp [port,cut] <;> omega
    have bad := w.paint label paint (fun x _ => t.lower _ _ ⟨Touch.self x,.inl ⟨rfl,rfl⟩⟩)
      step _ _ (ends false w.ends.1) (ends true w.ends.2)
    simp at bad
  intro g
  have c := core_bounds f
  refine Walk.chain (fun x => Site.mk (liveK j) x (Z f (10*i+3))) (l:=farL f) (u:=xHi f)
    (a:=core f false) (b:=core f true) (by omega) (by omega) (by omega) (by omega) ?_ ?_
  · intro x lo hi
    refine ⟨m,⟨lo,hi⟩,i,b,core_band ax b,(pair_iff ax ⟨lo,hi⟩).mpr ?_⟩
    rw [read_cell a _ b]; simp [active,g]
  intro x _ _; apply t.lower; simp [Facet,Touch,Next]; omega

/-- A summary needs only to expose its answers on the r distinguished
port pairs. There is no restriction on its internal representation. -/
theorem leaf_lower {C : Type} (f : Spec) (t : Track E)
    (mask : Nat → Int → Prop) (has : ∀ j, j < N f → mask j (liveK j))
    (short : ∀ j, j < N f → ∀ k, mask j k → Next (liveK j) k)
    (library : List C) (useLeaf : Nat → C) (read : C → Nat → Prop)
    (use : ∀ j, j < N f → useLeaf j ∈ library)
    (view : ∀ j, j < N f → ∀ i, i < f.r →
      (read (useLeaf j) i ↔ Walk E (accepted f (mask j)) (port f j i false) (port f j i true))) :
    2^f.r ≤ library.length := by
  have nd : ((List.range (N f)).map useLeaf).Nodup := by
    apply List.pairwise_map.mpr
    apply List.nodup_range.imp_of_mem
    intro j k a b ne e
    have l := List.mem_range.mp a; have u := List.mem_range.mp b
    apply ne; apply gray_inj (r:=f.r) l u
    intro i g
    have v := (view j l i g).trans (signature l g (has j l) (short j l) t)
    have w := (view k u i g).trans (signature u g (has k u) (short k u) t)
    rw [e] at v
    have eq := v.symm.trans w
    cases p : gray j i <;> cases q : gray k i <;> simp_all
  have sub : (List.range (N f)).map useLeaf ⊆ library := by
    intro x h; obtain ⟨j,a,rfl⟩ := List.mem_map.mp h
    exact use j (List.mem_range.mp a)
  simpa only [List.length_map,List.length_range,N] using nd.length_le_of_subset sub

end Wiring.Rows.Template
