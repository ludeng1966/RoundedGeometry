import CriticalLayers.ProfileCheck
import RN32Proof.MixedBounds
import RN32Proof.VoxelBinning

/- Named-program report verification and mixed-precision voxel premise:
   1. Entrywise report comparator (`accept_iff`, `decode_accepted`).
   2. O(n)-certificate ultrametric spanning-forest and cut-barrier binding
      protocol (`TreeCert`, `checkTree`, `accept_tree_iff`, `decode_tree_accepted`,
      `tree_cert_exists`), reducing Θ(n²) pairwise geometric queries to ≤ n
      single-pin checks, ≤ n - 1 spanning path witnesses, and ≤ n - 1 cut barriers.
   3. End-to-end IEEE-754 binary64 -> binary32 local centimeter-grid rounding
      soundness (`single_64`, `voxel_mixed_bound`, `voxel_mixed_floor`),
      discharging every hypothesis of `VoxelBinning.voxelFloor` inside `RN.Mixed`. -/
open Lean.Grind Std RN Unified

namespace SceneCheck
open CriticalLayers CriticalLayers.Profile CriticalLayers.FiltrationCode
open CriticalLayers.FiltrationCode.Solver

variable {K : Type} [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [Field K] [OrderedRing K]
variable {d n : Nat}

def accept (T : Table n) (H : Heights n) (obs : Fin n → Fin n → Bool) : Bool :=
  Profile.check T && (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide (value (T i j) = H i j ∧ hit (T i j) = obs i j)

theorem accept_iff (complete : CompleteD K) (dim : 0 < d) (P : Program d)
    (pins : Fin n → VecD Rat d) (H : Heights n) (obs : Fin n → Fin n → Bool)
    (he : H = heights (answers P pins))
    (tested : ∀ i j, obs i j = true ↔
      ArcD (SafeMargin P.Region (ratLineD (K:=K) (H i j)))
        (embedPointD (pins i)) (embedPointD (pins j))) (T : Table n) :
    accept T H obs = true ↔ T = answers P pins := by
  subst H
  have bits (i j : Fin n) : hit (answers P pins i j) = obs i j :=
    Bool.eq_iff_iff.mpr ((at_height (P.correct complete dim (pins i) (pins j))).trans
      (tested i j).symm)
  simp only [accept,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,forall_const,
    decide_eq_true_eq]
  constructor
  · rintro ⟨ok, entries⟩
    have canonical := ((Profile.check_iff T).mp ok).1
    funext i j
    calc
      T i j = restore (value (T i j)) (hit (T i j)) := (canonical i j).2.symm
      _ = restore (value (answers P pins i j)) (hit (answers P pins i j)) := by
        rw [(entries i j).1,(entries i j).2,bits i j]; rfl
      _ = answers P pins i j := recover_answer (P.correct complete dim (pins i) (pins j))
  · rintro rfl
    exact ⟨Profile.check_program complete dim P pins,fun i j => ⟨rfl,bits i j⟩⟩

theorem decode_accepted (complete : CompleteD K) (dim : 0 < d) (P : Program d)
    (pins : Fin n → VecD Rat d) (H : Heights n) (obs : Fin n → Fin n → Bool)
    (he : H = heights (answers P pins))
    (tested : ∀ i j, obs i j = true ↔
      ArcD (SafeMargin P.Region (ratLineD (K:=K) (H i j)))
        (embedPointD (pins i)) (embedPointD (pins j))) (T : Table n)
    (ok : accept T H obs = true) :
    Solver.read H (send T) = answers P pins := by
  have good := (Bool.and_eq_true _ _).mp ok |>.1
  have same := (accept_iff complete dim P pins H obs he tested T).mp ok
  have h : heights T = H := by rw [he,same]
  rw [← h,(Profile.checked_codec complete good).2.2.2,same]

/-! ### Part 2: O(n)-Certificate Ultrametric Spanning-Forest & Cut-Barrier Protocol -/

theorem testOrder_refl (o : Answer) : testOrder o o = true := by
  simp [testOrder]

theorem testOrder_trans {a b c : Answer}
    (h1 : testOrder a b = true) (h2 : testOrder b c = true) : testOrder a c = true := by
  simp only [testOrder, decide_eq_true_eq] at h1 h2 ⊢
  cases ha : hit a <;> cases hb : hit b <;> cases hc : hit c <;> simp_all <;> grind

theorem testOrder_total (a b : Answer) : testOrder a b = true ∨ testOrder b a = true := by
  simp only [testOrder, decide_eq_true_eq]
  cases ha : hit a <;> cases hb : hit b <;> simp_all <;> grind

theorem answer_antisymm {a b : Answer} (ha : Profile.sound a) (hb : Profile.sound b)
    (h1 : testOrder a b = true) (h2 : testOrder b a = true) : a = b := by
  have eqv : value a = value b ∧ hit a = hit b := by
    simp only [testOrder, decide_eq_true_eq] at h1 h2
    cases ha_hit : hit a <;> cases hb_hit : hit b <;> simp_all <;> grind
  calc
    a = restore (value a) (hit a) := ha.2.symm
    _ = restore (value b) (hit b) := by rw [eqv.1, eqv.2]
    _ = b := hb.2

theorem check_props {T : Table n} (ok : Profile.check T = true) :
    (∀ i j, Profile.sound (T i j)) ∧
    (∀ i j, testOrder (T i j) (T j i) = true) ∧
    (∀ i j k, testOrder (T i j) (T i k) = true ∨ testOrder (T j k) (T i k) = true) := by
  have hs := ((Profile.check_iff T).mp ok).1
  simp only [Profile.check, List.all_eq_true, List.mem_finRange, forall_const,
    Bool.and_eq_true, Bool.or_eq_true] at ok
  exact ⟨hs, fun i j => (ok i j).1.2, fun i j k => (ok i j).2 k⟩

theorem ultra_min {T : Table n} (ok : Profile.check T = true) {x : Answer} {i j k : Fin n}
    (h1 : testOrder x (T i j) = true) (h2 : testOrder x (T j k) = true) :
    testOrder x (T i k) = true := by
  rcases (check_props ok).2.2 i j k with h | h
  · exact testOrder_trans h1 h
  · exact testOrder_trans h2 h

theorem ultra_diag_left {T : Table n} (ok : Profile.check T = true) (i j : Fin n) :
    testOrder (T i j) (T i i) = true := by
  have p := check_props ok
  rcases p.2.2 i j i with h | h
  · exact h
  · exact testOrder_trans (p.2.1 i j) h

/-- O(n) witness bundle: at most `n - 1` spanning feasibility edges and at most
`n - 1` bipartite barrier cuts. -/
structure TreeCert (n : Nat) where
  edges : List (Fin n × Fin n)
  cuts  : List ((Fin n → Bool) × Answer)

def stepReach (T : Table n) (edges : List (Fin n × Fin n)) (lvl : Answer)
    (r : Fin n → Bool) (v : Fin n) : Bool :=
  r v || edges.any fun e =>
    testOrder lvl (T e.1 e.2) &&
      ((r e.1 && decide (e.2 = v)) || (r e.2 && decide (e.1 = v)))

def iterReach (T : Table n) (edges : List (Fin n × Fin n)) (lvl : Answer) :
    Nat → (Fin n → Bool) → (Fin n → Bool)
  | 0, r => r
  | k + 1, r => iterReach T edges lvl k (stepReach T edges lvl r)

def reachAt (T : Table n) (edges : List (Fin n × Fin n)) (lvl : Answer)
    (u v : Fin n) : Bool :=
  iterReach T edges lvl n (fun x => decide (x = u)) v

def cutCovers (T : Table n) (cuts : List ((Fin n → Bool) × Answer))
    (i j : Fin n) : Bool :=
  decide (i = j) ||
  cuts.any fun c => (c.1 i != c.1 j) && testOrder c.2 (T i j)

def checkTree (T : Table n) (C : TreeCert n) : Bool :=
  Profile.check T &&
  decide (C.edges.length ≤ n - 1 ∧ C.cuts.length ≤ n - 1) &&
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    reachAt T C.edges (T i j) i j && cutCovers T C.cuts i j

private theorem iterReach_sound {A T : Table n} (okA : Profile.check A = true)
    (edges : List (Fin n × Fin n))
    (edge_ok : ∀ e ∈ edges, testOrder (T e.1 e.2) (A e.1 e.2) = true)
    (lvl : Answer) (u : Fin n) :
    ∀ k (r : Fin n → Bool),
      (∀ v, r v = true → testOrder lvl (A u v) = true) →
      ∀ v, iterReach T edges lvl k r v = true → testOrder lvl (A u v) = true
  | 0, r, hr, v, hv => hr v hv
  | k + 1, r, hr, v, hv => by
    apply iterReach_sound okA edges edge_ok lvl u k (stepReach T edges lvl r) _ v hv
    intro w hw
    simp only [stepReach, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at hw
    rcases hw with hw | ⟨e, he, hlvl, hstep⟩
    · exact hr w hw
    have hedge : testOrder lvl (A e.1 e.2) = true := testOrder_trans hlvl (edge_ok e he)
    rcases hstep with ⟨h1, rfl⟩ | ⟨h2, rfl⟩
    · exact ultra_min okA (hr e.1 h1) hedge
    · have hsym := testOrder_trans hedge ((check_props okA).2.1 e.1 e.2)
      exact ultra_min okA (hr e.2 h2) hsym

/-- Soundness of O(n)-certificate report binding: verifying at most `n` single-pin
self-clearances, `≤ n - 1` spanning-forest path witnesses, and `≤ n - 1` bipartite
cut barriers uniquely binds all `n²` entries of `T` to `answers P pins`. -/
theorem accept_tree_iff (complete : CompleteD K) (dim : 0 < d) (P : Program d)
    (pins : Fin n → VecD Rat d) (T : Table n) (C : TreeCert n)
    (diag_ok : ∀ i : Fin n, T i i = answers P pins i i)
    (edge_ok : ∀ e ∈ C.edges, testOrder (T e.1 e.2) (answers P pins e.1 e.2) = true)
    (cut_ok : ∀ c ∈ C.cuts, ∀ u v : Fin n, c.1 u ≠ c.1 v →
      testOrder (answers P pins u v) c.2 = true) :
    checkTree T C = true → T = answers P pins := by
  intro hchk
  simp only [checkTree, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, decide_eq_true_eq] at hchk
  obtain ⟨⟨okT, _⟩, pairs⟩ := hchk
  have okA : Profile.check (answers P pins) = true := Profile.check_program complete dim P pins
  funext i j
  have ⟨hreach, hcut⟩ := pairs i j
  have hle : testOrder (T i j) (answers P pins i j) = true := by
    apply iterReach_sound okA C.edges edge_ok (T i j) i n
      (fun x => decide (x = i)) _ j hreach
    intro v hv
    simp only [decide_eq_true_eq] at hv
    rw [hv, ← diag_ok i]
    exact ultra_diag_left okT i j
  have hge : testOrder (answers P pins i j) (T i j) = true := by
    simp only [cutCovers, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, bne_iff_ne] at hcut
    rcases hcut with heq | ⟨c, hc, hsep, hcap⟩
    · rw [heq, diag_ok j]; exact testOrder_refl _
    · exact testOrder_trans (cut_ok c hc i j hsep) hcap
  exact answer_antisymm ((check_props okT).1 i j) ((check_props okA).1 i j) hle hge

theorem decode_tree_accepted (complete : CompleteD K) (dim : 0 < d) (P : Program d)
    (pins : Fin n → VecD Rat d) (T : Table n) (C : TreeCert n)
    (diag_ok : ∀ i : Fin n, T i i = answers P pins i i)
    (edge_ok : ∀ e ∈ C.edges, testOrder (T e.1 e.2) (answers P pins e.1 e.2) = true)
    (cut_ok : ∀ c ∈ C.cuts, ∀ u v : Fin n, c.1 u ≠ c.1 v →
      testOrder (answers P pins u v) c.2 = true)
    (ok : checkTree T C = true) :
    Solver.read (heights T) (send T) = answers P pins := by
  have good : Profile.check T = true := by
    simp only [checkTree, Bool.and_eq_true] at ok; exact ok.1.1
  have same := accept_tree_iff complete dim P pins T C diag_ok edge_ok cut_ok ok
  rw [(Profile.checked_codec complete good).2.2.2, same]

/-! Constructive completeness (`tree_cert_exists`). -/

private def stepPlain (edges : List (Fin n × Fin n)) (r : Fin n → Bool) (v : Fin n) : Bool :=
  r v || edges.any fun e =>
    (r e.1 && decide (e.2 = v)) || (r e.2 && decide (e.1 = v))

private def iterPlain (edges : List (Fin n × Fin n)) :
    Nat → (Fin n → Bool) → (Fin n → Bool)
  | 0, r => r
  | k + 1, r => iterPlain edges k (stepPlain edges r)

def connPlain (n : Nat) (edges : List (Fin n × Fin n)) (u v : Fin n) : Bool :=
  iterPlain edges n (fun x => decide (x = u)) v

private inductive Walk (edges : List (Fin n × Fin n)) (u : Fin n) : Fin n → Prop where
  | refl : Walk edges u u
  | stepL {a b : Fin n} : (a, b) ∈ edges → Walk edges u a → Walk edges u b
  | stepR {a b : Fin n} : (a, b) ∈ edges → Walk edges u b → Walk edges u a

private theorem walk_trans {edges : List (Fin n × Fin n)} {u v w : Fin n}
    (h1 : Walk edges u v) (h2 : Walk edges v w) : Walk edges u w := by
  induction h2 with
  | refl => exact h1
  | stepL he _ ih => exact .stepL he ih
  | stepR he _ ih => exact .stepR he ih

private theorem walk_symm {edges : List (Fin n × Fin n)} {u v : Fin n}
    (h : Walk edges u v) : Walk edges v u := by
  induction h with
  | refl => exact .refl
  | stepL he _ ih => exact walk_trans (.stepR he .refl) ih
  | stepR he _ ih => exact walk_trans (.stepL he .refl) ih

private theorem walk_mono {e1 e2 : List (Fin n × Fin n)} (sub : ∀ e ∈ e1, e ∈ e2)
    {u v : Fin n} (h : Walk e1 u v) : Walk e2 u v := by
  induction h with
  | refl => exact .refl
  | stepL he _ ih => exact .stepL (sub _ he) ih
  | stepR he _ ih => exact .stepR (sub _ he) ih

private theorem walk_ultra {T : Table n} (ok : Profile.check T = true)
    {edges : List (Fin n × Fin n)} {lvl : Answer}
    (he : ∀ e ∈ edges, testOrder lvl (T e.1 e.2) = true)
    {u v : Fin n} (hw : Walk edges u v) :
    u ≠ v → testOrder lvl (T u v) = true := by
  induction hw with
  | refl => intro ne; exact absurd rfl ne
  | @stepL a b hmem _ ih =>
    intro _
    by_cases eq : u = a
    · rw [eq]; exact he (a, b) hmem
    · exact ultra_min ok (ih eq) (he (a, b) hmem)
  | @stepR a b hmem _ ih =>
    intro _
    have hba := testOrder_trans (he (a, b) hmem) ((check_props ok).2.1 a b)
    by_cases eq : u = b
    · rw [eq]; exact hba
    · exact ultra_min ok (ih eq) hba

private theorem walk_split_snoc {edges : List (Fin n × Fin n)} {e : Fin n × Fin n}
    {u v : Fin n} (h : Walk (edges ++ [e]) u v) :
    Walk edges u v ∨
      (Walk edges u e.1 ∧ Walk edges e.2 v) ∨
      (Walk edges u e.2 ∧ Walk edges e.1 v) := by
  induction h with
  | refl => exact .inl .refl
  | @stepL a b hmem _ ih =>
    rw [List.mem_append] at hmem
    rcases hmem with hmem | hsingle
    · rcases ih with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl (.stepL hmem h0)
      · exact .inr (.inl ⟨h1, .stepL hmem h2⟩)
      · exact .inr (.inr ⟨h1, .stepL hmem h2⟩)
    · rw [List.mem_singleton] at hsingle
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsingle
      rcases ih with h0 | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact .inr (.inl ⟨h0, .refl⟩)
      · exact .inr (.inl ⟨h1, .refl⟩)
      · exact .inl h1
  | @stepR a b hmem _ ih =>
    rw [List.mem_append] at hmem
    rcases hmem with hmem | hsingle
    · rcases ih with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl (.stepR hmem h0)
      · exact .inr (.inl ⟨h1, .stepR hmem h2⟩)
      · exact .inr (.inr ⟨h1, .stepR hmem h2⟩)
    · rw [List.mem_singleton] at hsingle
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsingle
      rcases ih with h0 | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact .inr (.inr ⟨h0, .refl⟩)
      · exact .inl h1
      · exact .inr (.inr ⟨h1, .refl⟩)

private inductive VPath (edges : List (Fin n × Fin n)) (u : Fin n) :
    List (Fin n) → Fin n → Prop where
  | nil : VPath edges u [] u
  | stepL {a b : Fin n} {vs : List (Fin n)} :
      (a, b) ∈ edges → VPath edges u vs a → VPath edges u (vs ++ [a]) b
  | stepR {a b : Fin n} {vs : List (Fin n)} :
      (a, b) ∈ edges → VPath edges u vs b → VPath edges u (vs ++ [b]) a

private theorem walk_to_vpath {edges : List (Fin n × Fin n)} {u v : Fin n}
    (h : Walk edges u v) : ∃ vs, VPath edges u vs v := by
  induction h with
  | refl => exact ⟨[], .nil⟩
  | stepL he _ ih => obtain ⟨vs, hvs⟩ := ih; exact ⟨_, .stepL he hvs⟩
  | stepR he _ ih => obtain ⟨vs, hvs⟩ := ih; exact ⟨_, .stepR he hvs⟩

private theorem vpath_split_at {edges : List (Fin n × Fin n)} {x y : Fin n} {zs : List (Fin n)}
    (hp : VPath edges x zs y) :
    ∀ t ∈ zs, ∃ ps, ps.length < zs.length ∧ VPath edges x ps t := by
  induction hp with
  | nil => intro t ht; simp at ht
  | stepL he hprev ih =>
    intro t ht; simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · obtain ⟨ps, hl, hps⟩ := ih t ht; exact ⟨ps, by simp; omega, hps⟩
    · exact ⟨_, by simp, hprev⟩
  | stepR he hprev ih =>
    intro t ht; simp only [List.mem_append, List.mem_singleton] at ht
    rcases ht with ht | rfl
    · obtain ⟨ps, hl, hps⟩ := ih t ht; exact ⟨ps, by simp; omega, hps⟩
    · exact ⟨_, by simp, hprev⟩

private theorem vpath_split_dup {edges : List (Fin n × Fin n)} {x y : Fin n} {zs : List (Fin n)}
    (hp : VPath edges x zs y) :
    ¬ zs.Nodup → ∃ ps, ps.length < zs.length ∧ VPath edges x ps y := by
  induction hp with
  | nil => intro h; exact absurd List.nodup_nil h
  | @stepL a b ws he hprev ih =>
    intro hdup
    by_cases hndw : ws.Nodup
    · have ha : a ∈ ws := by
        apply Decidable.byContradiction
        intro hna; apply hdup
        rw [List.nodup_append]
        refine ⟨hndw, by simp, ?_⟩
        intro z hz1 w hw2; simp at hw2; subst hw2; intro rfl; exact hna hz1
      obtain ⟨ps, hl, hps⟩ := vpath_split_at hprev a ha
      exact ⟨ps ++ [a], by simp; omega, .stepL he hps⟩
    · obtain ⟨ps, hl, hps⟩ := ih hndw
      exact ⟨ps ++ [a], by simp; omega, .stepL he hps⟩
  | @stepR a b ws he hprev ih =>
    intro hdup
    by_cases hndw : ws.Nodup
    · have hb : b ∈ ws := by
        apply Decidable.byContradiction
        intro hnb; apply hdup
        rw [List.nodup_append]
        refine ⟨hndw, by simp, ?_⟩
        intro z hz1 w hw2; simp at hw2; subst hw2; intro rfl; exact hnb hz1
      obtain ⟨ps, hl, hps⟩ := vpath_split_at hprev b hb
      exact ⟨ps ++ [b], by simp; omega, .stepR he hps⟩
    · obtain ⟨ps, hl, hps⟩ := ih hndw
      exact ⟨ps ++ [b], by simp; omega, .stepR he hps⟩

private theorem vpath_shorten {edges : List (Fin n × Fin n)} {u : Fin n} :
    ∀ (m : Nat) {v : Fin n} {vs : List (Fin n)}, vs.length ≤ m → VPath edges u vs v →
      ∃ ws, ws.Nodup ∧ v ∉ ws ∧ VPath edges u ws v
  | 0, v, vs, hlen, hp => by
    cases hp with
    | nil => exact ⟨[], List.nodup_nil, by simp, .nil⟩
    | stepL _ _ => simp at hlen
    | stepR _ _ => simp at hlen
  | m + 1, v, vs, hlen, hp => by
    by_cases hv : v ∈ vs
    · obtain ⟨ps, hlt, hps⟩ := vpath_split_at hp v hv
      exact vpath_shorten m (by omega) hps
    · by_cases hnd : vs.Nodup
      · exact ⟨vs, hnd, hv, hp⟩
      · obtain ⟨ps, hlt, hps⟩ := vpath_split_dup hp hnd
        exact vpath_shorten m (by omega) hps

private theorem nodup_fin_length (l : List (Fin n)) (hnd : l.Nodup) : l.length ≤ n := by
  have sub : ∀ x ∈ l, x ∈ List.finRange n := fun x _ => List.mem_finRange x
  exact Nat.le_trans (List.Nodup.length_le_of_subset hnd sub) (by simp)

private theorem vpath_short_bound {edges : List (Fin n × Fin n)} {u v : Fin n}
    (h : Walk edges u v) : ∃ ws, ws.length ≤ n - 1 ∧ VPath edges u ws v := by
  obtain ⟨vs, hvs⟩ := walk_to_vpath h
  obtain ⟨ws, hnd, hnv, hws⟩ := vpath_shorten vs.length (Nat.le_refl _) hvs
  have hlen := nodup_fin_length (v :: ws) (List.nodup_cons.mpr ⟨hnv, hnd⟩)
  simp at hlen
  exact ⟨ws, by omega, hws⟩

private theorem iterPlain_mono (edges : List (Fin n × Fin n)) :
    ∀ k (r : Fin n → Bool) (v : Fin n), r v = true → iterPlain edges k r v = true
  | 0, _, _, h => h
  | k + 1, r, v, h =>
    iterPlain_mono edges k (stepPlain edges r) v (by simp [stepPlain, h])

private theorem vpath_to_iterPlain {edges : List (Fin n × Fin n)} {u : Fin n} :
    ∀ {ws : List (Fin n)} {v : Fin n}, VPath edges u ws v →
      ∀ k (r : Fin n → Bool), ws.length ≤ k → r u = true → iterPlain edges k r v = true := by
  intro ws v hp
  induction hp with
  | nil => intro k r _ hru; exact iterPlain_mono edges k r u hru
  | @stepL a b vs he _ ih =>
    intro k r hlen hru
    cases k with
    | zero => simp at hlen
    | succ k =>
      simp only [List.length_append, List.length_singleton] at hlen
      have comm : ∀ (r0 : Fin n → Bool) (m : Nat),
          iterPlain edges m (stepPlain edges r0) = stepPlain edges (iterPlain edges m r0) := by
        intro r0 m; induction m generalizing r0 with
        | zero => rfl
        | succ m ihm => simp only [iterPlain, ihm]
      rw [iterPlain, comm]
      have ha := ih k r (by omega) hru
      simp only [stepPlain, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact .inr ⟨(a, b), he, .inl ⟨ha, rfl⟩⟩
  | @stepR a b vs he _ ih =>
    intro k r hlen hru
    cases k with
    | zero => simp at hlen
    | succ k =>
      simp only [List.length_append, List.length_singleton] at hlen
      have comm : ∀ (r0 : Fin n → Bool) (m : Nat),
          iterPlain edges m (stepPlain edges r0) = stepPlain edges (iterPlain edges m r0) := by
        intro r0 m; induction m generalizing r0 with
        | zero => rfl
        | succ m ihm => simp only [iterPlain, ihm]
      rw [iterPlain, comm]
      have hb := ih k r (by omega) hru
      simp only [stepPlain, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact .inr ⟨(a, b), he, .inr ⟨hb, rfl⟩⟩

private theorem connPlain_iff (edges : List (Fin n × Fin n)) (u v : Fin n) :
    connPlain n edges u v = true ↔ Walk edges u v := by
  constructor
  · unfold connPlain
    have go : ∀ k (r : Fin n → Bool),
        (∀ x, r x = true → Walk edges u x) →
        ∀ x, iterPlain edges k r x = true → Walk edges u x := by
      intro k; induction k with
      | zero => intro r hr x hx; exact hr x hx
      | succ k ih =>
        intro r hr x hx
        apply ih (stepPlain edges r) _ x hx
        intro y hy
        simp only [stepPlain, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] at hy
        rcases hy with hy | ⟨e, he, ⟨h1, rfl⟩ | ⟨h2, rfl⟩⟩
        · exact hr y hy
        · exact .stepL he (hr e.1 h1)
        · exact .stepR he (hr e.2 h2)
    intro h
    apply go n (fun x => decide (x = u)) _ v h
    intro x hx; simp only [decide_eq_true_eq] at hx; rw [hx]; exact .refl
  · intro hw
    obtain ⟨ws, hlen, hvp⟩ := vpath_short_bound hw
    exact vpath_to_iterPlain hvp n (fun x => decide (x = u)) (by omega) (decide_eq_true_eq.mpr rfl)

private theorem reachAt_of_walk_filter {T : Table n} {edges : List (Fin n × Fin n)}
    {lvl : Answer} {u v : Fin n}
    (hw : Walk (edges.filter fun e => testOrder lvl (T e.1 e.2)) u v) :
    reachAt T edges lvl u v = true := by
  obtain ⟨ws, hlen, hvp⟩ := vpath_short_bound hw
  unfold reachAt
  have go : ∀ {xs : List (Fin n)} {y : Fin n},
      VPath (edges.filter fun e => testOrder lvl (T e.1 e.2)) u xs y →
      ∀ k (r : Fin n → Bool), xs.length ≤ k → r u = true →
        iterReach T edges lvl k r y = true := by
    intro xs y hp
    induction hp with
    | nil =>
      intro k r _ hru
      induction k generalizing r with
      | zero => exact hru
      | succ k ihk =>
        exact ihk (stepReach T edges lvl r) (by simp) (by unfold stepReach; rw [hru]; rfl)
    | @stepL a b vs he _ ih =>
      intro k r hlk hru
      cases k with
      | zero => simp at hlk
      | succ k =>
        simp only [List.length_append, List.length_singleton] at hlk
        have comm : ∀ (r0 : Fin n → Bool) (m : Nat),
            iterReach T edges lvl m (stepReach T edges lvl r0) =
              stepReach T edges lvl (iterReach T edges lvl m r0) := by
          intro r0 m; induction m generalizing r0 with
          | zero => rfl
          | succ m ihm => simp only [iterReach, ihm]
        rw [iterReach, comm]
        have ha := ih k r (by omega) hru
        rw [List.mem_filter] at he
        simp only [stepReach, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact .inr ⟨(a, b), he.1, he.2, .inl ⟨ha, rfl⟩⟩
    | @stepR a b vs he _ ih =>
      intro k r hlk hru
      cases k with
      | zero => simp at hlk
      | succ k =>
        simp only [List.length_append, List.length_singleton] at hlk
        have comm : ∀ (r0 : Fin n → Bool) (m : Nat),
            iterReach T edges lvl m (stepReach T edges lvl r0) =
              stepReach T edges lvl (iterReach T edges lvl m r0) := by
          intro r0 m; induction m generalizing r0 with
          | zero => rfl
          | succ m ihm => simp only [iterReach, ihm]
        rw [iterReach, comm]
        have hb := ih k r (by omega) hru
        rw [List.mem_filter] at he
        simp only [stepReach, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact .inr ⟨(a, b), he.1, he.2, .inr ⟨hb, rfl⟩⟩
  exact go hvp n (fun x => decide (x = u)) (by omega) (decide_eq_true_eq.mpr rfl)

private def hasSmaller (edges : List (Fin n × Fin n)) (u : Fin n) : Bool :=
  (List.finRange n).any fun v => decide (v.val < u.val) && connPlain n edges u v

private def potential (edges : List (Fin n × Fin n)) : Nat :=
  ((List.finRange n).filter (hasSmaller edges)).length

private theorem potential_bound (edges : List (Fin n × Fin n)) : potential edges ≤ n - 1 := by
  by_cases hn : n = 0
  · subst hn; simp [potential]
  · let z0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have h0 : z0 ∈ List.finRange n := List.mem_finRange z0
    have hnot : hasSmaller edges z0 = false := by simp [hasSmaller, z0]
    have hsub : ((List.finRange n).filter (hasSmaller edges)).Nodup :=
      (List.nodup_finRange n).filter _
    have hmem : ∀ x ∈ (List.finRange n).filter (hasSmaller edges),
        x ∈ (List.finRange n).erase z0 := by
      intro x hx
      rw [List.mem_filter] at hx
      rw [List.mem_erase_of_ne]
      · exact hx.1
      · intro heq; rw [heq, hnot] at hx; exact Bool.noConfusion hx.2
    have hle := List.Nodup.length_le_of_subset hsub hmem
    rw [List.length_erase_of_mem h0, List.length_finRange] at hle
    exact hle

private theorem min_in_comp (edges : List (Fin n × Fin n)) (u : Fin n) :
    ∃ m : Fin n, Walk edges u m ∧ ∀ w, Walk edges u w → m.val ≤ w.val := by
  let S := (List.finRange n).filter (fun w => connPlain n edges u w)
  have hne : S ≠ [] := by
    intro h
    have hu : u ∈ S := by
      simp [S, List.mem_filter, List.mem_finRange, (connPlain_iff edges u u).mpr .refl]
    rw [h] at hu; simp at hu
  have find_min : ∀ (L : List (Fin n)), L ≠ [] →
      ∃ m ∈ L, ∀ w ∈ L, m.val ≤ w.val := by
    intro L; induction L with
    | nil => intro h; exact absurd rfl h
    | cons a rest ih =>
      intro _
      cases rest with
      | nil => exact ⟨a, by simp, fun w hw => by simp at hw; subst hw; omega⟩
      | cons b rs =>
        obtain ⟨m, hm, hmin⟩ := ih (by simp)
        by_cases hle : a.val ≤ m.val
        · refine ⟨a, by simp, fun w hw => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hwr
          · omega
          · exact Nat.le_trans hle (hmin w hwr)
        · refine ⟨m, List.mem_cons_of_mem a hm, fun w hw => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hwr
          · omega
          · exact hmin w hwr
  obtain ⟨m, hm, hmin⟩ := find_min S hne
  simp only [S, List.mem_filter, List.mem_finRange, true_and, connPlain_iff] at hm hmin
  exact ⟨m, hm, hmin⟩

private theorem filter_length_le {α : Type} (L : List α) (p q : α → Bool)
    (hmono : ∀ x ∈ L, p x = true → q x = true) :
    (L.filter p).length ≤ (L.filter q).length := by
  induction L with
  | nil => simp
  | cons b bs ih =>
    have hb := hmono b (by simp)
    have hbs := ih (fun x hx => hmono x (List.mem_cons_of_mem _ hx))
    cases hpb : p b <;> cases hqb : q b <;> simp_all <;> omega

private theorem filter_length_strict {α : Type} (L : List α) (p q : α → Bool)
    (hnd : L.Nodup) (hmono : ∀ x ∈ L, p x = true → q x = true)
    (hgain : ∃ z ∈ L, p z = false ∧ q z = true) :
    (L.filter p).length < (L.filter q).length := by
  induction L with
  | nil => obtain ⟨_, hz, _⟩ := hgain; simp at hz
  | cons a rs ih =>
    obtain ⟨_, hnd_rs⟩ := List.nodup_cons.mp hnd
    obtain ⟨z0, hz0_mem, hp0, hq0⟩ := hgain
    rcases List.mem_cons.mp hz0_mem with rfl | hz_rs
    · rw [List.filter_cons, List.filter_cons, hp0, hq0]
      have hle := filter_length_le rs p q (fun x hx => hmono x (List.mem_cons_of_mem _ hx))
      simp
      omega
    · have h_ih := ih hnd_rs (fun x hx => hmono x (List.mem_cons_of_mem _ hx)) ⟨z0, hz_rs, hp0, hq0⟩
      have ha := hmono a (by simp)
      cases hpa : p a <;> cases hqa : q a <;> simp_all <;> omega

private theorem potential_strict_inc {edges : List (Fin n × Fin n)} {e : Fin n × Fin n}
    (hdis : connPlain n edges e.1 e.2 = false) :
    potential edges < potential (edges ++ [e]) := by
  have hnot : ¬ Walk edges e.1 e.2 := by
    intro hw; have := (connPlain_iff edges e.1 e.2).mpr hw; rw [hdis] at this; contradiction
  obtain ⟨m1, hw1, hmin1⟩ := min_in_comp edges e.1
  obtain ⟨m2, hw2, hmin2⟩ := min_in_comp edges e.2
  have hne : m1 ≠ m2 := by
    intro heq; rw [heq] at hw1; exact hnot (walk_trans hw1 (walk_symm hw2))
  have mono_hs : ∀ x, hasSmaller edges x = true → hasSmaller (edges ++ [e]) x = true := by
    intro x hx
    simp only [hasSmaller, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
      decide_eq_true_eq, connPlain_iff] at hx ⊢
    obtain ⟨v, hlt, hw⟩ := hx
    exact ⟨v, hlt, walk_mono (fun _ h => List.mem_append_left _ h) hw⟩
  have gain : ∃ z : Fin n, hasSmaller edges z = false ∧ hasSmaller (edges ++ [e]) z = true := by
    by_cases hlt : m1.val < m2.val
    · refine ⟨m2, ?_, ?_⟩
      · cases h : hasSmaller edges m2 with
        | false => rfl
        | true =>
          simp only [hasSmaller, List.any_eq_true, List.mem_finRange, true_and,
            Bool.and_eq_true, decide_eq_true_eq, connPlain_iff] at h
          obtain ⟨v, hvlt, hvw⟩ := h
          have := hmin2 v (walk_trans hw2 hvw); omega
      · simp only [hasSmaller, List.any_eq_true, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq, connPlain_iff]
        have w1 : Walk (edges ++ [e]) m2 e.2 :=
          walk_mono (fun _ h => List.mem_append_left _ h) (walk_symm hw2)
        have w2 : Walk (edges ++ [e]) e.2 e.1 :=
          .stepR (List.mem_append_right _ (List.mem_singleton_self _)) .refl
        have w3 : Walk (edges ++ [e]) e.1 m1 :=
          walk_mono (fun _ h => List.mem_append_left _ h) hw1
        exact ⟨m1, hlt, walk_trans (walk_trans w1 w2) w3⟩
    · have hlt2 : m2.val < m1.val := by
        have : m1.val ≠ m2.val := fun h => hne (Fin.ext h); omega
      refine ⟨m1, ?_, ?_⟩
      · cases h : hasSmaller edges m1 with
        | false => rfl
        | true =>
          simp only [hasSmaller, List.any_eq_true, List.mem_finRange, true_and,
            Bool.and_eq_true, decide_eq_true_eq, connPlain_iff] at h
          obtain ⟨v, hvlt, hvw⟩ := h
          have := hmin1 v (walk_trans hw1 hvw); omega
      · simp only [hasSmaller, List.any_eq_true, List.mem_finRange, true_and,
          Bool.and_eq_true, decide_eq_true_eq, connPlain_iff]
        have w1 : Walk (edges ++ [e]) m1 e.1 :=
          walk_mono (fun _ h => List.mem_append_left _ h) (walk_symm hw1)
        have w2 : Walk (edges ++ [e]) e.1 e.2 :=
          .stepL (List.mem_append_right _ (List.mem_singleton_self _)) .refl
        have w3 : Walk (edges ++ [e]) e.2 m2 :=
          walk_mono (fun _ h => List.mem_append_left _ h) hw2
        exact ⟨m2, hlt2, walk_trans (walk_trans w1 w2) w3⟩
  obtain ⟨z, hz0, hz1⟩ := gain
  exact filter_length_strict (List.finRange n) (hasSmaller edges) (hasSmaller (edges ++ [e]))
    (List.nodup_finRange n) (fun x _ => mono_hs x) ⟨z, List.mem_finRange z, hz0, hz1⟩

private def insertDesc (T : Table n) (e : Fin n × Fin n) :
    List (Fin n × Fin n) → List (Fin n × Fin n)
  | [] => [e]
  | x :: xs => if testOrder (T x.1 x.2) (T e.1 e.2) then e :: x :: xs else x :: insertDesc T e xs

private def sortPairsDesc (T : Table n) : List (Fin n × Fin n) → List (Fin n × Fin n)
  | [] => []
  | e :: es => insertDesc T e (sortPairsDesc T es)

private def allPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)

private theorem mem_allPairs (p : Fin n × Fin n) : p ∈ allPairs n := by
  rcases p with ⟨i, j⟩
  simp [allPairs, List.mem_finRange]

private def kruskalScan (n : Nat) :
    List (Fin n × Fin n) → List (Fin n × Fin n) → List (Fin n × Fin n)
  | [], kept => kept
  | e :: es, kept =>
    if connPlain n kept e.1 e.2 then kruskalScan n es kept
    else kruskalScan n es (kept ++ [e])

private def prefixCuts (T : Table n) (kept : List (Fin n × Fin n)) :
    List ((Fin n → Bool) × Answer) :=
  (List.range kept.length).filterMap fun r =>
    kept[r]?.map fun e => (fun x => connPlain n (kept.take r) e.1 x, T e.1 e.2)

def buildTreeCert (T : Table n) : TreeCert n :=
  let kept := kruskalScan n (sortPairsDesc T (allPairs n)) []
  ⟨kept, prefixCuts T kept⟩

private theorem mem_insertDesc (T : Table n) (e x : Fin n × Fin n)
    (L : List (Fin n × Fin n)) : x ∈ insertDesc T e L ↔ x = e ∨ x ∈ L := by
  induction L with
  | nil => simp [insertDesc]
  | cons a as ih =>
    simp only [insertDesc]; split
    · simp
    · simp only [List.mem_cons, ih]; grind

private theorem mem_sortPairsDesc (T : Table n) (x : Fin n × Fin n)
    (L : List (Fin n × Fin n)) : x ∈ sortPairsDesc T L ↔ x ∈ L := by
  induction L with
  | nil => simp [sortPairsDesc]
  | cons e es ih => simp [sortPairsDesc, mem_insertDesc, ih]

private theorem sorted_insertDesc (T : Table n) (e : Fin n × Fin n)
    (L : List (Fin n × Fin n))
    (hL : L.Pairwise (fun a b => testOrder (T b.1 b.2) (T a.1 a.2) = true)) :
    (insertDesc T e L).Pairwise (fun a b => testOrder (T b.1 b.2) (T a.1 a.2) = true) := by
  induction L with
  | nil => simp [insertDesc]
  | cons a as ih =>
    obtain ⟨ha, has⟩ := List.pairwise_cons.mp hL
    simp only [insertDesc]; split
    · rename_i hle
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr ⟨ha, has⟩⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hle
      · exact testOrder_trans (ha y hy') hle
    · rename_i hgt
      have hea : testOrder (T e.1 e.2) (T a.1 a.2) = true := by
        rcases testOrder_total (T a.1 a.2) (T e.1 e.2) with h | h
        · simp [h] at hgt
        · exact h
      rw [List.pairwise_cons]
      refine ⟨?_, ih has⟩
      intro y hy; rw [mem_insertDesc] at hy
      rcases hy with rfl | hy'
      · exact hea
      · exact ha y hy'

private theorem sorted_sortPairsDesc (T : Table n) (L : List (Fin n × Fin n)) :
    (sortPairsDesc T L).Pairwise (fun a b => testOrder (T b.1 b.2) (T a.1 a.2) = true) := by
  induction L with
  | nil => simp [sortPairsDesc]
  | cons e es ih => exact sorted_insertDesc T e (sortPairsDesc T es) ih

private theorem kruskal_invariants (T : Table n) :
    ∀ (es kept seen : List (Fin n × Fin n)),
      kept.length ≤ potential kept →
      kept.Pairwise (fun a b => testOrder (T b.1 b.2) (T a.1 a.2) = true) →
      es.Pairwise (fun a b => testOrder (T b.1 b.2) (T a.1 a.2) = true) →
      (∀ x ∈ kept, ∀ y ∈ es, testOrder (T y.1 y.2) (T x.1 x.2) = true) →
      (∀ p ∈ seen, Walk (kept.filter fun f => testOrder (T p.1 p.2) (T f.1 f.2)) p.1 p.2) →
      (∀ r (hr : r < kept.length),
        ∀ p ∈ seen ++ es,
          connPlain n (kept.take r) kept[r].1 p.1 ≠ connPlain n (kept.take r) kept[r].1 p.2 →
          testOrder (T p.1 p.2) (T kept[r].1 kept[r].2) = true) →
      let final := kruskalScan n es kept
      final.length ≤ potential final ∧
      final.Pairwise (fun a b => testOrder (T b.1 b.2) (T a.1 a.2) = true) ∧
      (∀ p ∈ seen ++ es,
        Walk (final.filter fun f => testOrder (T p.1 p.2) (T f.1 f.2)) p.1 p.2) ∧
      (∀ r (hr : r < final.length),
        ∀ p ∈ seen ++ es,
          connPlain n (final.take r) final[r].1 p.1 ≠ connPlain n (final.take r) final[r].1 p.2 →
          testOrder (T p.1 p.2) (T final[r].1 final[r].2) = true)
  | [], kept, seen, hpot, hpk, _, _, hseen, hcuts => by
    simp only [kruskalScan, List.append_nil] at hcuts ⊢
    exact ⟨hpot, hpk, hseen, hcuts⟩
  | hd :: es, kept, seen, hpot, hpk, hpes, hcross, hseen, hcuts => by
    obtain ⟨he_es, hpes'⟩ := List.pairwise_cons.mp hpes
    have same_list : (seen ++ [hd]) ++ es = seen ++ hd :: es := by simp
    simp only [kruskalScan]
    split
    · rename_i hconn
      have hw_kept : Walk kept hd.1 hd.2 := (connPlain_iff kept hd.1 hd.2).mp hconn
      have hw_filt : Walk (kept.filter fun f => testOrder (T hd.1 hd.2) (T f.1 f.2)) hd.1 hd.2 := by
        apply walk_mono _ hw_kept
        intro f hf
        rw [List.mem_filter]
        exact ⟨hf, hcross f hf hd (by simp)⟩
      have hseen' : ∀ p ∈ seen ++ [hd],
          Walk (kept.filter fun f => testOrder (T p.1 p.2) (T f.1 f.2)) p.1 p.2 := by
        intro p hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hseen p hp
        · exact hw_filt
      have hres := kruskal_invariants T es kept (seen ++ [hd]) hpot hpk hpes'
        (fun x hx y hy => hcross x hx y (List.mem_cons_of_mem hd hy))
        hseen'
        (by intro r hr; rw [same_list]; exact hcuts r hr)
      rw [same_list] at hres
      exact hres
    · rename_i hdis
      have hpot' : (kept ++ [hd]).length ≤ potential (kept ++ [hd]) := by
        have hinc := potential_strict_inc (Bool.eq_false_iff.mpr hdis)
        simp only [List.length_append, List.length_singleton]; omega
      have hpk' : (kept ++ [hd]).Pairwise (fun a b => testOrder (T b.1 b.2) (T a.1 a.2) = true) := by
        rw [List.pairwise_append]
        refine ⟨hpk, List.pairwise_singleton _ hd, ?_⟩
        intro x hx y hy; rw [List.mem_singleton] at hy; rw [hy]
        exact hcross x hx hd (by simp)
      have hcross' : ∀ x ∈ kept ++ [hd], ∀ y ∈ es, testOrder (T y.1 y.2) (T x.1 x.2) = true := by
        intro x hx y hy
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hcross x hx y (List.mem_cons_of_mem hd hy)
        · exact he_es y hy
      have hseen' : ∀ p ∈ seen ++ [hd],
          Walk ((kept ++ [hd]).filter fun f => testOrder (T p.1 p.2) (T f.1 f.2)) p.1 p.2 := by
        intro p hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · apply walk_mono _ (hseen p hp)
          intro f hf; rw [List.mem_filter] at hf ⊢
          exact ⟨List.mem_append_left _ hf.1, hf.2⟩
        · apply Walk.stepL _ .refl
          rw [List.mem_filter]
          exact ⟨List.mem_append_right _ (List.mem_singleton_self _), testOrder_refl _⟩
      have hcuts' : ∀ r (hr : r < (kept ++ [hd]).length),
          ∀ p ∈ (seen ++ [hd]) ++ es,
            connPlain n ((kept ++ [hd]).take r) (kept ++ [hd])[r].1 p.1 ≠
              connPlain n ((kept ++ [hd]).take r) (kept ++ [hd])[r].1 p.2 →
            testOrder (T p.1 p.2) (T (kept ++ [hd])[r].1 (kept ++ [hd])[r].2) = true := by
        intro r hr
        rw [same_list]
        simp only [List.length_append, List.length_singleton] at hr
        by_cases hlt : r < kept.length
        · have htake : (kept ++ [hd]).take r = kept.take r :=
            List.take_append_of_le_length (Nat.le_of_lt hlt)
          have hget : (kept ++ [hd])[r] = kept[r] := List.getElem_append_left hlt
          intro p hp hneq
          rw [htake, hget] at hneq
          rw [hget]
          exact hcuts r hlt p hp hneq
        · have hr_eq : r = kept.length := by omega
          subst hr_eq
          have htake : (kept ++ [hd]).take kept.length = kept := by simp
          have hget : (kept ++ [hd])[kept.length] = hd := by simp
          intro p hp hneq
          rw [htake, hget] at hneq
          rw [hget]
          simp only [List.mem_append, List.mem_cons] at hp
          rcases hp with hp_seen | rfl | hp_es
          · have hw : Walk kept p.1 p.2 :=
              walk_mono (fun f hf => (List.mem_filter.mp hf).1) (hseen p hp_seen)
            have heq_conn : connPlain n kept hd.1 p.1 = connPlain n kept hd.1 p.2 := by
              apply Bool.eq_iff_iff.mpr
              simp only [connPlain_iff]
              exact ⟨fun h => walk_trans h hw, fun h => walk_trans h (walk_symm hw)⟩
            exact absurd heq_conn hneq
          · exact testOrder_refl _
          · exact he_es p hp_es
      have hres := kruskal_invariants T es (kept ++ [hd]) (seen ++ [hd])
        hpot' hpk' hpes' hcross' hseen' hcuts'
      rw [same_list] at hres
      exact hres

private theorem pairwise_take_ge {T : Table n} {L : List (Fin n × Fin n)}
    (hpw : L.Pairwise (fun a b => testOrder (T b.1 b.2) (T a.1 a.2) = true)) :
    ∀ r (hr : r < L.length) (f : Fin n × Fin n),
      f ∈ L.take (r + 1) → testOrder (T L[r].1 L[r].2) (T f.1 f.2) = true := by
  induction L with
  | nil => intro r hr; simp at hr
  | cons a as ih =>
    obtain ⟨ha, has⟩ := List.pairwise_cons.mp hpw
    intro r hr f hf
    cases r with
    | zero =>
      simp at hf; subst hf; simp [testOrder_refl]
    | succ r =>
      simp only [List.length_cons] at hr
      simp only [List.take_succ_cons, List.mem_cons] at hf
      have hget : (a :: as)[r + 1] = as[r] := rfl
      rw [hget]
      rcases hf with rfl | hf'
      · exact ha as[r] (List.getElem_mem _)
      · exact ih has r (by omega) f hf'

/-- Completeness of O(n) report binding: every valid table `T` (`Profile.check T = true`)
admits a constructively computable `C = buildTreeCert T` with `≤ n - 1` positive edges
and `≤ n - 1` truthful bipartite cuts accepted by `checkTree T C = true`. -/
theorem tree_cert_exists {T : Table n} (ok : Profile.check T = true) :
    let C := buildTreeCert T
    checkTree T C = true ∧
    (∀ c ∈ C.cuts, ∀ u v : Fin n, c.1 u ≠ c.1 v → testOrder (T u v) c.2 = true) := by
  let sorted := sortPairsDesc T (allPairs n)
  have hsorted : sorted.Pairwise (fun a b => testOrder (T b.1 b.2) (T a.1 a.2) = true) :=
    sorted_sortPairsDesc T (allPairs n)
  have hall : ∀ p : Fin n × Fin n, p ∈ ([] : List (Fin n × Fin n)) ++ sorted := by
    intro p; simp [sorted, mem_sortPairsDesc, mem_allPairs]
  obtain ⟨hlen_pot, hpw_final, hwalk_all, hcuts_truth⟩ :=
    kruskal_invariants T sorted [] [] (by simp) List.Pairwise.nil hsorted
      (by intro _ hx; simp at hx) (by intro _ hp; simp at hp) (by intro _ hr; simp at hr)
  let final := kruskalScan n sorted []
  have hfinal_len : final.length ≤ n - 1 :=
    Nat.le_trans hlen_pot (potential_bound final)
  have hcuts_len : (prefixCuts T final).length ≤ n - 1 := by
    have h1 : (prefixCuts T final).length ≤ (List.range final.length).length :=
      List.length_filterMap_le _ _
    rw [List.length_range] at h1
    exact Nat.le_trans h1 hfinal_len
  dsimp only [buildTreeCert]
  refine ⟨?_, ?_⟩
  · simp only [checkTree, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      forall_const, decide_eq_true_eq]
    refine ⟨⟨ok, hfinal_len, hcuts_len⟩, fun i j => ⟨?_, ?_⟩⟩
    · exact reachAt_of_walk_filter (hwalk_all (i, j) (hall (i, j)))
    · by_cases hij : i = j
      · simp [cutCovers, hij]
      · have hw_full : Walk (final.take final.length) i j := by
          rw [List.take_length]
          exact walk_mono (fun f hf => (List.mem_filter.mp hf).1) (hwalk_all (i, j) (hall (i, j)))
        have hw_zero : ¬ Walk (final.take 0) i j := by
          intro h; simp at h
          cases h with
          | refl => exact hij rfl
          | stepL hmem _ => cases hmem
          | stepR hmem _ => cases hmem
        have first_hit : ∀ k, k ≤ final.length → Walk (final.take k) i j →
            ∃ r < k, ¬ Walk (final.take r) i j ∧ Walk (final.take (r + 1)) i j := by
          intro k; induction k with
          | zero => intro _ h; exact absurd h hw_zero
          | succ k ihk =>
            intro hle hwk
            by_cases hprev : Walk (final.take k) i j
            · obtain ⟨r, hlt, hnw, hw1⟩ := ihk (by omega) hprev
              exact ⟨r, by omega, hnw, hw1⟩
            · exact ⟨k, by omega, hprev, hwk⟩
        obtain ⟨r, hr_lt, hnw_r, hw_r1⟩ := first_hit final.length (Nat.le_refl _) hw_full
        have htake_snoc : final.take (r + 1) = final.take r ++ [final[r]] :=
          List.take_succ_eq_append_getElem hr_lt
        rw [htake_snoc] at hw_r1
        have hsep : connPlain n (final.take r) final[r].1 i ≠
            connPlain n (final.take r) final[r].1 j := by
          rcases walk_split_snoc hw_r1 with h0 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd h0 hnw_r
          · have hi_t : connPlain n (final.take r) final[r].1 i = true :=
              (connPlain_iff _ _ _).mpr (walk_symm h1)
            have hj_f : connPlain n (final.take r) final[r].1 j = false := by
              cases h : connPlain n (final.take r) final[r].1 j with
              | false => rfl
              | true =>
                have hwj := (connPlain_iff _ _ _).mp h
                exact absurd (walk_trans h1 hwj) hnw_r
            rw [hi_t, hj_f]; decide
          · have hj_t : connPlain n (final.take r) final[r].1 j = true :=
              (connPlain_iff _ _ _).mpr h2
            have hi_f : connPlain n (final.take r) final[r].1 i = false := by
              cases h : connPlain n (final.take r) final[r].1 i with
              | false => rfl
              | true =>
                have hwi := (connPlain_iff _ _ _).mp h
                exact absurd (walk_trans (walk_symm hwi) h2) hnw_r
            rw [hi_f, hj_t]; decide
        have hcap_le : testOrder (T final[r].1 final[r].2) (T i j) = true := by
          rw [← htake_snoc] at hw_r1
          exact walk_ultra ok (pairwise_take_ge hpw_final r hr_lt) hw_r1 hij
        simp only [cutCovers, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, bne_iff_ne]
        right
        refine ⟨(fun x => connPlain n (final.take r) final[r].1 x, T final[r].1 final[r].2), ?_, hsep, hcap_le⟩
        simp only [prefixCuts, List.mem_filterMap, List.mem_range]
        refine ⟨r, hr_lt, ?_⟩
        rw [List.getElem?_eq_getElem hr_lt]
        rfl
  · intro c hc u v hneq
    simp only [prefixCuts, List.mem_filterMap, List.mem_range] at hc
    obtain ⟨r, hr_lt, hmap⟩ := hc
    rw [List.getElem?_eq_getElem hr_lt] at hmap
    simp only [Option.map_some, Option.some.injEq] at hmap
    subst hmap
    exact hcuts_truth r hr_lt (u, v) (hall (u, v)) hneq

/-! ### Part 3: IEEE-754 `RN.Mixed` Premise & Floor Soundness for Local Voxel Indexing -/

theorem single_64 {x : Rat} (l : -64 ≤ x) (h : x ≤ 64) :
    x - 1 / 524288 ≤ RN.Mixed.single.rn x ∧ RN.Mixed.single.rn x ≤ x + 1 / 524288 := by
  apply RN.Mixed.single.half_gap (m := 0x42800000) (by decide) (by decide) _ _ (by decide +kernel)
  · intro j a b
    exact RN.Mixed.step_bound RN.Mixed.single (u := 132)
      (e := RN.expn (if j < 0 then (j + 1).natAbs else j.natAbs))
      (by unfold RN.expn; split <;> omega) (RN.step j) (by decide +kernel)
  · rwa [show RN.Mixed.single.value (-0x42800000) = -64 by decide +kernel]
  · rwa [show RN.Mixed.single.value 0x42800000 = 64 by decide +kernel]

private theorem rn_of_value (F : RN.Mixed.Format) {i : Int}
    (hl : -F.last < i) (hu : i < F.last) : F.rn (F.value i) = F.value i := by
  unfold RN.Mixed.Format.rn
  have h1 : F.value (i - 1) < F.value i := F.mono (by omega)
  have h2 : F.value i < F.value (i + 1) := F.mono (by omega)
  have f0 : F.first (F.value i) (i - 1) = false := by
    simp only [RN.Mixed.Format.first, show i - 1 + 1 = i by omega, decide_eq_false_iff_not]
    grind
  have f1 : F.first (F.value i) i = true := by
    simp only [RN.Mixed.Format.first, decide_eq_true_eq]
    grind
  rw [F.index_of_walls hl hu f0 f1]

private def quarterIdx32 (q : Nat) : Int :=
  if q == 0 then 0
  else
    let e := Nat.log2 q
    (((125 + e) * 8388608 + (q - 2 ^ e) * (2 ^ (23 - e))) : Nat)

private def quarterIdx64 (q : Nat) : Int :=
  if q == 0 then 0
  else
    let e := Nat.log2 q
    (((1021 + e) * 4503599627370496 + (q - 2 ^ e) * (2 ^ (52 - e))) : Nat)

private theorem quarter_tables_ok :
    ((List.range 256).all fun q =>
      decide (-RN.Mixed.single.last < quarterIdx32 q ∧
              quarterIdx32 q < RN.Mixed.single.last ∧
              RN.Mixed.single.value (quarterIdx32 q) = (q : Rat) / 4 ∧
              -RN.Mixed.double.last < quarterIdx64 q ∧
              quarterIdx64 q < RN.Mixed.double.last ∧
              RN.Mixed.double.value (quarterIdx64 q) = (q : Rat) / 4)) = true := by
  decide +kernel

private theorem quarter_exact (q : Nat) (hq : q < 256) :
    RN.Mixed.double.rn ((q : Rat) / 4) = (q : Rat) / 4 ∧
    RN.Mixed.single.rn ((q : Rat) / 4) = (q : Rat) / 4 := by
  have h := quarter_tables_ok
  rw [List.all_eq_true] at h
  have hq_prop := _root_.of_decide_eq_true (h q (List.mem_range.mpr hq))
  rcases hq_prop with ⟨s_lo, s_hi, s_val, d_lo, d_hi, d_val⟩
  refine ⟨?_, ?_⟩
  · rw [← d_val, rn_of_value RN.Mixed.double d_lo d_hi]
  · rw [← s_val, rn_of_value RN.Mixed.single s_lo s_hi]

/-- Local centimeter cast (`binary64` division by 100 followed by `binary32` cast). -/
def localCast32 (w : Nat) : Rat :=
  RN.Mixed.single.rn (RN.Mixed.double.rn ((w : Rat) / 100))

private theorem nat_le_rat {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  have h1 : ((a : Int) : Rat) ≤ ((b : Int) : Rat) :=
    Rat.intCast_le_intCast.mpr (Int.ofNat_le.mpr h)
  simpa only [Rat.intCast_natCast] using h1

private theorem single_scaled_integral (w : Nat) (hw : w < 6400) :
    ∃ m : Int, (m : Rat) = 4294967296 * localCast32 w := by
  by_cases hw0 : w = 0
  · subst hw0
    have ⟨hd, hs⟩ := quarter_exact 0 (by decide)
    refine ⟨0, ?_⟩
    unfold localCast32
    have h0 : ((0 : Nat) : Rat) / 100 = ((0 : Nat) : Rat) / 4 := by decide +kernel
    rw [h0, hd, hs]
    decide +kernel
  · have hpos : 1 ≤ w := by omega
    have hx_lo : (1 : Rat) / 100 ≤ (w : Rat) / 100 := by
      have : (1 : Rat) ≤ (w : Rat) := nat_le_rat hpos
      grind
    have hx_hi : (w : Rat) / 100 ≤ 512 := by
      have : (w : Rat) ≤ 6400 := nat_le_rat (Nat.le_of_lt hw)
      grind
    have hd_gap := RN.Mixed.double_512 (x := (w : Rat) / 100) (by grind) hx_hi
    have hd_lo : RN.Mixed.single.value 0x3c000000 ≤ RN.Mixed.double.rn ((w : Rat) / 100) := by
      have hv : RN.Mixed.single.value 0x3c000000 = 1 / 128 := by decide +kernel
      rw [hv]; grind
    let idx := RN.Mixed.single.index (RN.Mixed.double.rn ((w : Rat) / 100))
    have hidx_lo : (0x3c000000 : Int) ≤ idx := by
      apply Decidable.byContradiction
      intro hlt
      have hlt' : idx < 0x3c000000 := by omega
      have hbounds := RN.Mixed.single.rank_spec (RN.Mixed.double.rn ((w : Rat) / 100))
      have hlast : (0x3c000000 : Int) ≤ RN.Mixed.single.last := by decide
      have hspec := hbounds.2.2 idx hbounds.1 (by omega)
      have hmono1 : RN.Mixed.single.value idx < RN.Mixed.single.value 0x3c000000 :=
        RN.Mixed.single.mono hlt'
      have hmono2 : RN.Mixed.single.value (idx + 1) ≤ RN.Mixed.single.value 0x3c000000 := by
        by_cases heq : idx + 1 = 0x3c000000
        · rw [heq]; grind
        · have := RN.Mixed.single.mono (i := idx + 1) (j := 0x3c000000) (by omega); grind
      have htrue := hspec.mp (Int.le_refl _)
      grind
    let nNat := idx.natAbs
    have hexp : 120 ≤ RN.expn nNat := by
      unfold RN.expn
      have : 0x3c000000 ≤ nNat := by omega
      omega
    let m : Int := RN.coeff nNat * (2 : Int) ^ (RN.expn nNat - 118)
    refine ⟨m, ?_⟩
    change (m : Rat) = 4294967296 * RN.Mixed.single.value idx
    unfold RN.Mixed.Format.value RN.Mixed.single
    dsimp only
    have hq_pos : RN.q idx = RN.coeff nNat * RN.stride (RN.expn nNat) := by
      unfold RN.q RN.mag
      split
      · omega
      · rfl
    rw [hq_pos]
    unfold RN.stride
    rw [Nat.max_eq_right (by omega : 1 ≤ RN.expn nNat)]
    have hpow : (2 : Int) ^ RN.expn nNat = (2 : Int) ^ 118 * (2 : Int) ^ (RN.expn nNat - 118) := by
      rw [← Int.pow_add, show 118 + (RN.expn nNat - 118) = RN.expn nNat by omega]
    rw [hpow]
    dsimp only [m]
    have hunit : (4294967296 : Rat) * (((2 : Int) ^ 118 : Int) : Rat) * (1 / (2 : Rat) ^ 150) = 1 := by
      decide +kernel
    rw [Rat.intCast_mul, Rat.intCast_mul]
    grind

/-- Discharges all three hypotheses of `VoxelBinning.voxelFloor` directly from
`RN.Mixed.double` and `RN.Mixed.single` for every centimeter residue `w < 6400`
and every dyadic inverse width `k = 2^m` (`m ≤ 4`, i.e. `k ∈ {1, 2, 4, 8, 16}`). -/
theorem voxel_mixed_bound (w m : Nat) (hw : w < 6400) (hm : m ≤ 4) :
    let k : Int := (2 : Int) ^ m
    let z : Int := k * (w : Int)
    ∃ y : Int,
      (y : Rat) = 4294967296 * (k : Rat) * localCast32 w ∧
      (z % 100 = 0 → 100 * y = 4294967296 * z) ∧
      -26214400 ≤ 100 * y - 4294967296 * z ∧
      100 * y - 4294967296 * z ≤ 26214400 := by
  intro k z
  obtain ⟨y0, hy0⟩ := single_scaled_integral w hw
  have hw_le : (w : Rat) ≤ 6399 := nat_le_rat (by omega : w ≤ 6399)
  have hw_ge : (0 : Rat) ≤ (w : Rat) := nat_le_rat (Nat.zero_le w)
  have hd := RN.Mixed.double_512 (x := (w : Rat) / 100) (by grind) (by grind)
  have hs := single_64 (x := RN.Mixed.double.rn ((w : Rat) / 100)) (by grind) (by grind)
  have hk_pos : (0 : Int) ≤ k := Int.pow_nonneg (by decide)
  have hk_le : k ≤ 16 := by
    have hk_vals : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases hk_vals with rfl | rfl | rfl | rfl | rfl <;> decide
  have hk_rat_pos : (0 : Rat) ≤ (k : Rat) := by
    simpa using (Rat.intCast_le_intCast.mpr hk_pos)
  have hk_rat_le : (k : Rat) ≤ 16 := by
    have := Rat.intCast_le_intCast.mpr hk_le
    simpa using this
  have hcast_lhs : ((100 * (k * y0) : Int) : Rat) = 100 * ((k : Rat) * (4294967296 * localCast32 w)) := by
    rw [Rat.intCast_mul, Rat.intCast_mul, hy0]
    rfl
  have hcast_rhs : ((4294967296 * z : Int) : Rat) = 4294967296 * ((k : Rat) * (w : Rat)) := by
    dsimp only [z]
    rw [Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_natCast]
    rfl
  refine ⟨k * y0, ?_, ?_, ?_, ?_⟩
  · rw [Rat.intCast_mul, hy0]; grind
  · intro hmod
    have hdvd25 : w % 25 = 0 := by
      have hk_vals : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases hk_vals with rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [z, k] at hmod; omega)
    let q := w / 25
    have hq_lt : q < 256 := by dsimp [q]; omega
    have hw_eq : (w : Int) = 25 * (q : Int) := by dsimp [q]; omega
    have hrat_eq : (w : Rat) / 100 = (q : Rat) / 4 := by
      have h1 : (w : Rat) = 25 * (q : Rat) := by
        have := congrArg (fun t : Int => (t : Rat)) hw_eq
        rw [Rat.intCast_natCast, Rat.intCast_mul, Rat.intCast_natCast] at this
        exact this
      rw [h1]; grind
    have ⟨hdq, hsq⟩ := quarter_exact q hq_lt
    have hcast : localCast32 w = (w : Rat) / 100 := by
      unfold localCast32; rw [hrat_eq, hdq, hsq]
    apply Rat.intCast_inj.mp
    rw [hcast_lhs, hcast_rhs, hcast]
    grind
  · have herr_lo : -(1 / 524288 + 1 / 35184372088832 : Rat) ≤ localCast32 w - (w : Rat) / 100 := by
      unfold localCast32; grind
    have hrat_lo : ((-26214400 : Int) : Rat) ≤ ((100 * (k * y0) - 4294967296 * z : Int) : Rat) := by
      rw [Rat.intCast_sub, hcast_lhs, hcast_rhs]
      have hfactor : 100 * ((k : Rat) * (4294967296 * localCast32 w)) - 4294967296 * ((k : Rat) * (w : Rat)) =
          (k : Rat) * (429496729600 * (localCast32 w - (w : Rat) / 100)) := by grind
      rw [hfactor]
      have h1 : (-819201 : Rat) ≤ 429496729600 * (localCast32 w - (w : Rat) / 100) := by grind
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 hk_rat_pos
      have h3 : ((-26214400 : Int) : Rat) = -26214400 := rfl
      rw [h3]; grind
    exact Rat.intCast_le_intCast.mp hrat_lo
  · have herr_hi : localCast32 w - (w : Rat) / 100 ≤ (1 / 524288 + 1 / 35184372088832 : Rat) := by
      unfold localCast32; grind
    have hrat_hi : ((100 * (k * y0) - 4294967296 * z : Int) : Rat) ≤ ((26214400 : Int) : Rat) := by
      rw [Rat.intCast_sub, hcast_lhs, hcast_rhs]
      have hfactor : 100 * ((k : Rat) * (4294967296 * localCast32 w)) - 4294967296 * ((k : Rat) * (w : Rat)) =
          (k : Rat) * (429496729600 * (localCast32 w - (w : Rat) / 100)) := by grind
      rw [hfactor]
      have h1 : 429496729600 * (localCast32 w - (w : Rat) / 100) ≤ (819201 : Rat) := by grind
      have h2 := Rat.mul_le_mul_of_nonneg_left h1 hk_rat_pos
      have h3 : ((26214400 : Int) : Rat) = 26214400 := rfl
      rw [h3]; grind
    exact Rat.intCast_le_intCast.mp hrat_hi

/-- End-to-end IEEE-754 local centimeter-grid voxel-floor soundness combining
`voxel_mixed_bound` with `VoxelBinning.voxelFloor`. -/
theorem voxel_mixed_floor (w m : Nat) (hw : w < 6400) (hm : m ≤ 4) :
    let k : Int := (2 : Int) ^ m
    let z : Int := k * (w : Int)
    ∃ y : Int,
      (y : Rat) = 4294967296 * (k : Rat) * localCast32 w ∧
      y / 4294967296 = z / 100 := by
  intro k z
  obtain ⟨y, hy, hexact, hlo, hhi⟩ := voxel_mixed_bound w m hw hm
  exact ⟨y, hy, VoxelBinning.voxelFloor z y hexact hlo hhi⟩

end SceneCheck
