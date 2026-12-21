import GuardSeams

/-! Discharge the two recursive premises of SpanDAG. The list used
at a node may overestimate active levels. Erasing the coarsest one
after the grid split suffices, with no scan of the anchor interval. -/
namespace Wiring.Phase.Guards.Input
open Rank DAG
open Frame (pow2 pos2)
variable {g : Input} {a n e k top i j d : Nat} {S : List Nat} {c : Rule}

def distinct : List Nat → List Nat
  | [] => []
  | x::xs =>
    let ys := distinct xs
    if x ∈ ys then ys else x::ys

theorem distinct_ok (L : List Nat) : (distinct L).Nodup ∧ (∀ i, i ∈ distinct L ↔ i ∈ L) := by
  induction L with
  | nil => simp [distinct]
  | cons x xs ih =>
    simp only [distinct]
    split
    · rename_i h
      have hx := (ih.2 x).mp h
      refine ⟨ih.1,fun i => ?_⟩
      rw [ih.2,List.mem_cons]
      exact ⟨Or.inr,fun t => t.elim (fun e => e.symm ▸ hx) id⟩
    rename_i h
    exact ⟨List.nodup_cons.mpr ⟨h,ih.1⟩,by simp [ih.2]⟩

def levelsAt (g : Input) (a n : Nat) :=
  distinct ((g.rules.filter fun c =>
    decide (g.pos c a ≠ g.pos c (a+n) ∧ level g.fmt (g.anchor a) < g.scale c (a+n))).map
      fun c => g.scale c (a+n))

theorem active_levels (g : Input) (a n : Nat) :
    (g.levelsAt a n).Nodup ∧
    (∀ t, t ∈ g.levelsAt a n ↔ ∃ c ∈ g.rules, g.pos c a ≠ g.pos c (a+n) ∧
        level g.fmt (g.anchor a) < t ∧ g.scale c (a+n) = t) ∧
    g.Covers a n (level g.fmt (g.anchor a)) (g.levelsAt a n) := by
  unfold levelsAt
  refine ⟨(distinct_ok _).1,?_,?_⟩
  · intro t
    rw [(distinct_ok _).2,List.mem_map]
    simp only [List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨c,⟨h,u,v⟩,rfl⟩; exact ⟨c,h,u,v,rfl⟩
    rintro ⟨c,h,u,v,rfl⟩; exact ⟨c,⟨h,u,v⟩,rfl⟩
  intro c m u v
  rw [(distinct_ok _).2,List.mem_map]
  exact ⟨c,List.mem_filter.mpr ⟨m,decide_eq_true ⟨u,v⟩⟩,rfl⟩

theorem peak (e : Nat) (S : List Nat) :
    ∃ t, e ≤ t ∧ (∀ x ∈ S, x ≤ t) ∧ (t = e ∨ t ∈ S) := by
  induction S with
  | nil => exact ⟨e,by omega,by simp,.inl rfl⟩
  | cons x S ih =>
    obtain ⟨t,h,b,m⟩ := ih
    by_cases z : x ≤ t
    · exact ⟨t,h,by simp [z]; exact b,m.imp_right (List.mem_cons_of_mem x)⟩
    refine ⟨x,by omega,?_,.inr (by simp)⟩
    intro y u
    rcases List.mem_cons.mp u with rfl|w
    · omega
    have := b y w; omega

theorem lose_top (p : g.Clean a n e) (q : g.Covers a n e S) (coarse : e+1 ≤ top)
    (equal : ∀ z, pow2 top ∣ z →
      (g.Y a < z ↔ g.Y (a+n) < z) ∧ (g.Y a = z ↔ g.Y (a+n) = z)) :
    g.Covers a n e (S.erase (top+1)) := by
  intro c m change larger
  have no : g.scale c (a+n) ≠ top+1 := by
    intro h
    apply change
    exact frozen (F:=g.fmt) (c:=c) (i:=g.anchor a) (j:=g.anchor (a+n)) (n:=top)
      (by unfold anchor; omega)
      (by rw [p.spacing a (by omega) (by omega)]; omega)
      (by rw [p.spacing _ (by omega) (by omega)]; omega)
      (p.labels c m _ (by omega) (by omega)).symm h equal
  exact (List.mem_erase_of_ne no).mpr (q c m change larger)

theorem tiny {α : Type} {L : List α} {b : Nat} (l : L.length < 2^k)
    (pos : 0 < b) (small : b ≤ 4) (h : Period b L) : Levels k d L := by
  cases d with
  | zero => exact base_period l pos small (fun _ => h)
  | succ d =>
    apply next_period l pos (fun _ => h)
    intro i n _ w
    exact .inl (by rw [List.length_take]; omega)

theorem certified (p : g.Clean a n e) (q : g.Covers a n e S)
    (cap : S.length ≤ d) (l : n < 2^k) : Levels k d (g.word a n) := by
  induction d generalizing a n S with
  | zero =>
    have z : S = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact tiny (by simpa) (period_pos e e) (by simp [periodSteps])
      (p.periodic q (Nat.le_refl _) (by simp [z]))
  | succ d ih =>
    obtain ⟨t,et,limit,mem⟩ := peak e S
    have per := p.periodic q et limit
    have w : (g.word a n).length < 2^k := by simpa
    by_cases small : t ≤ e+1
    · apply tiny w (period_pos e t) _ per
      have : t-e = 0 ∨ t-e = 1 := by omega
      rcases this with m|m <;> simp [periodSteps,m]
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
    have present := mem.resolve_left (by omega)
    have rem : (S.erase (b+1)).length ≤ d := by
      rw [List.length_erase_of_mem present]; omega
    apply next_period w (period_pos e (b+1)) (fun _ => per)
    intro i j sub short
    rw [word_length] at sub
    rw [slice _ _ _ sub]
    have inside := p.sub (i:=a+i) (j:=j) (by omega) (by omega)
    have cov := q.sub p (i:=a+i) (j:=j) (by omega) (by omega)
    apply grid_split (fun z => g.Y (a+i+z)) _ (pos2 b)
    · simp only [word_length,Nat.add_zero]
      rw [inside.diff (by omega) (by omega)]
      exact width et short
    · intro u v hv same
      rw [word_length] at hv
      rw [slice _ _ _ hv]
      have group := inside.sub (i:=a+i+u) (j:=v) (by omega) (by omega)
      apply ih group (lose_top group (cov.sub inside (by omega) (by omega))
        (top:=b) (by omega) _) rem (by omega)
      simpa only [Nat.add_assoc] using same
    intro r t h _
    exact g.rising (by omega)

end Wiring.Phase.Guards.Input
