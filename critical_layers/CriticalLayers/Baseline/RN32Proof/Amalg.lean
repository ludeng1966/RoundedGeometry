import RN32Proof.Protocol
namespace RN
def Anchored (L R : Graph) (P : Region) :=
  ∀ i, incident L i → incident R i → ∃ j, P j ∧ Walk L i j ∧ Walk R i j

theorem amalg_walk {L R : Graph} {P : Region} (rod : Anchored L R P)
    {i j : Nat} (si : P i) (sj : P j) :
    Walk (unionG L R) i j ↔ Walk (seamGraph L R P) i j := by
  classical
  rw [← reach_walk,← reach_walk]
  constructor
  · intro h f hf
    obtain ⟨a,u,v⟩ := extend_color L P f (fun _ _ e => hf _ _ (.inl e))
    obtain ⟨b,w,z⟩ := extend_color R P f (fun _ _ e => hf _ _ (.inr e))
    let g := fun x => if incident L x then a x else b x
    have left (x) (l : incident L x) : g x = a x := by simp [g,l]
    have right (x) (r : incident R x) : g x = b x := by
      unfold g; split
      · rename_i l
        obtain ⟨k,p,c,d⟩ := rod x l r
        rw [(reach_walk _ _ _).mpr c a v,(reach_walk _ _ _).mpr d b z,u k p,w k p]
      · rfl
    have keep (x) (s : P x) : g x = f x := by unfold g; split <;> simp [u x s,w x s]
    refine (keep _ si).symm.trans ((h g ?_).trans (keep _ sj))
    rintro x y (e|e)
    · rw [left x ⟨y,.inl e⟩,left y ⟨x,.inr e⟩,v x y e]
    · rw [right x ⟨y,.inl e⟩,right y ⟨x,.inr e⟩,z x y e]
  · intro h f hf
    apply h
    rintro x y (e|e)
    · exact (reach_walk L x y).mpr e.2.2 f fun _ _ a => hf _ _ (.inl a)
    · exact (reach_walk R x y).mpr e.2.2 f fun _ _ a => hf _ _ (.inr a)

theorem amalg_basis {L R : Graph} {P : Region} (rod : Anchored L R P)
    {xs ys : List Nat} (a : Basis L (hidden L P) xs) (b : Basis R (hidden R P) ys) :
    Basis (unionG L R) (hidden (unionG L R) P) (xs ++ ys) := by
  let U := unionG L R
  let O := fun i => P i ∧ incident U i
  let S := fun i => O i ∨ incident L i ∧ incident R i
  have sep : Sep L R S := fun _ l r => .inr ⟨l,r⟩
  have act : ∀ i, S i → incident U i := by
    rintro i (h|h)
    · exact h.2
    · exact (in_union L R i).mpr (.inl h.1)
  have anchor (i) (hi : S i) : ∃ k, O k ∧ Walk L i k ∧ Walk R i k := by
    rcases hi with h|h
    · exact ⟨i,h,.refl _,.refl _⟩
    obtain ⟨k,p,c,d⟩ := rod i h.1 h.2
    refine ⟨k,⟨p,(in_union L R k).mpr (.inl ?_)⟩,c,d⟩
    rcases support_walk c with e|e
    · exact e ▸ h.1
    · exact e.2
  have eq (G : Graph) (sub : ∀ i, incident G i → incident U i)
      (reach : ∀ i, S i → ∃ j, P j ∧ Walk G i j) : hidden G S = hidden G P := by
    funext i; apply propext
    constructor
    · rintro ⟨a,h⟩
      refine ⟨a,fun j p w => h j (.inl ⟨p,sub j ?_⟩) w⟩
      rcases support_walk w with e|e
      · exact e ▸ a
      · exact e.2
    · rintro ⟨a,h⟩
      refine ⟨a,?_⟩
      intro j s w
      obtain ⟨k,p,z⟩ := reach j s
      exact h k p (w.trans z)
  have l := eq L (fun i h => (in_union L R i).mpr (.inl h)) (by
    intro i h; obtain ⟨k,p,c,_⟩ := anchor i h; exact ⟨k,p.1,c⟩)
  have r := eq R (fun i h => (in_union L R i).mpr (.inr h)) (by
    intro i h; obtain ⟨k,p,_,c⟩ := anchor i h; exact ⟨k,p.1,c⟩)
  have none : Basis (seamGraph L R S) (lost L R S O) [] := by
    refine ⟨by simp,by simp,?_⟩
    rintro i ⟨h,t⟩
    obtain ⟨k,p,c,_⟩ := anchor i h
    exact False.elim (t k p (.edge (.inl ⟨h,.inl p,c⟩)))
  rw [← l] at a
  rw [← r] at b
  have res := closed_basis sep (fun _ h => .inl h : ∀ i, O i → S i) act a b none
  have o : hidden U O = hidden U P := by
    funext i; apply propext
    constructor
    · rintro ⟨h,t⟩
      refine ⟨h,fun j p w => t j ⟨p,?_⟩ w⟩
      rcases support_walk w with e|e
      · exact e ▸ h
      · exact e.2
    · exact fun ⟨h,t⟩ => ⟨h,fun j p => t j p.1⟩
  rw [List.append_nil] at res
  rw [← o]; exact res

theorem amalg_exact {L R : Graph} {P : Region} {a b : Frame}
    (rod : Anchored L R P) (ha : Exact L P a) (hb : Exact R P b) :
    Exact (unionG L R) P ⟨a.es ++ b.es,a.closed+b.closed⟩ := by
  obtain ⟨ta,xs,ax,nx⟩ := ha
  obtain ⟨tb,ys,by',ny⟩ := hb
  refine ⟨?_,xs++ys,amalg_basis rod ax by',by simp [nx,ny]⟩
  have e : relation (a.es ++ b.es) = unionG (relation a.es) (relation b.es) := by
    funext i j; simp [relation,unionG]
  change Trace _ _ (relation (a.es ++ b.es))
  rw [e]
  constructor
  · intro i; rw [in_union,in_union,ta.1,tb.1]; grind
  · intro i j p q
    rw [amalg_walk rod p q]
    have liftW {G W : Graph} (t : Trace G P W) (u v) (h : W u v) :
        Walk (boundaryG G P) u v := by
      have x := ((t.1 u).mp ⟨v,.inl h⟩).2
      have y := ((t.1 v).mp ⟨u,.inr h⟩).2
      exact .edge ⟨x,y,(t.2 _ _ x y).mp (.edge h)⟩
    exact ⟨union_walk (liftW ta) (liftW tb),union_walk
      (fun u v h => (ta.2 u v h.1 h.2.1).mpr h.2.2)
      (fun u v h => (tb.2 u v h.1 h.2.1).mpr h.2.2)⟩

theorem repeat_append_exact {L B : Graph} {X Y : Region} {a b : Frame}
    {f g : Nat → Nat} (gf : ∀ x, g (f x) = x) (fg : ∀ x, f (g x) = x)
    (out : List Nat) (ha : Exact L X a) (hb : Exact B Y b)
    (seam : Interface L (Pull g B) X (fun i => Y (g i)) (· ∈ out)) :
    Exact (unionG L (Pull g B)) (· ∈ out) (combine a (renameFrame f b) out) :=
  combine_exact out ha (rename_exact gf fg hb) seam
end RN