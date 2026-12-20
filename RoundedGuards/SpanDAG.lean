import SpanPhase
namespace Wiring.Phase.DAG
variable {α β : Type}

/-- One bit of the binary powering schedule reads only the previous
result and the original block. It costs a doubling and at most one join. -/
inductive Schedule where
  | zero
  | bit (prev : Schedule) (one : Bool)
def rounds : Schedule → Nat
  | .zero => 0
  | .bit u b => rounds u + 1 + b.toNat
def power (empty base : β) (join : β → β → β) : Schedule → β
  | .zero => empty
  | .bit u b =>
    let x := power empty base join u
    if b then join base (join x x) else join x x
def expand (L : List α) := power [] L (· ++ ·)
def copies (L : List α) : Nat → List α
  | 0 => []
  | n+1 => L ++ copies L n

theorem copies_add (L : List α) (n m : Nat) :
    copies L (n+m) = copies L n ++ copies L m := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [Nat.succ_add,copies,ih,copies,List.append_assoc]

def binary : Nat → Nat → Schedule
  | 0,_ => .zero
  | k+1,n => .bit (binary k (n/2)) (decide (n%2=1))

theorem binary_ok {k n : Nat} (a : n < 2^k) (L : List α) :
    expand L (binary k n) = copies L n ∧ rounds (binary k n) ≤ 2*k := by
  induction k generalizing n with
  | zero =>
    have : n=0 := by simp at a; omega
    subst n; exact ⟨rfl,Nat.le_refl _⟩
  | succ k ih =>
    rw [Nat.pow_succ] at a
    obtain ⟨h,u⟩ := ih (n:=n/2) (by omega)
    rw [binary,rounds]
    constructor
    · change power _ _ _ _ = _ at h ⊢
      simp only [power,h,← copies_add,decide_eq_true_eq]
      split
      · rename_i e
        rw [← copies]; exact congrArg _ (by omega : n/2+n/2+1=n)
      exact congrArg _ (by omega : n/2+n/2=n)
    cases decide (n%2=1) <;> simp <;> omega

inductive Plan (α : Type) where
  | empty
  | seam (a : α)
  | join (s t : Plan α)
  | share (s : Plan α) (code : Schedule)

namespace Plan
def cost : Plan α → Nat
  | .empty => 0
  | .seam _ => 1
  | .join s t => cost s + cost t + 1
  | .share s b => cost s + rounds b
def trace : Plan α → List α
  | .empty => []
  | .seam a => [a]
  | .join s t => trace s ++ trace t
  | .share s b => expand (trace s) b
def run (e : β) (single : α → β) (op : β → β → β) : Plan α → β
  | .empty => e
  | .seam a => single a
  | .join s t => op (run e single op s) (run e single op t)
  | .share s b => power e (run e single op s) op b

/-- The plan is valid for any summary satisfying the concatenation law.
Its trace theorem is independent of the choice of summary. -/
theorem run_ok (value : List α → β) (op : β → β → β)
    (append : ∀ s t, value (s++t) = op (value s) (value t)) (P : Plan α) :
    P.run (value []) (fun a => value [a]) op = value P.trace := by
  induction P with
  | empty | seam => rfl
  | join s t u v => rw [run,trace,u,v,append]
  | share s b ih =>
    rw [run,trace,ih,expand]
    induction b with
    | zero => rfl
    | bit prev one h => cases one <;> simp only [power,h,append,↓reduceIte,Bool.false_eq_true]

def direct : List α → Plan α
  | [] => .empty
  | a::s => .join (.seam a) (direct s)
theorem direct_ok (L : List α) :
    (direct L).trace = L ∧ (direct L).cost = 2*L.length := by
  induction L with
  | nil => exact ⟨rfl,rfl⟩
  | cons a s ih => simp [direct,cost,trace,ih]; omega
end Plan

def Period (p : Nat) (L : List α) :=
  ∀ i (h : p+i < L.length), L[p+i] = L[i]

theorem repeated {p n : Nat} {L : List α} (h : Period p L) (u : n*p ≤ L.length) :
    copies (L.take p) n ++ L.drop (n*p) = L := by
  induction n generalizing L with
  | zero => simp [copies]
  | succ n ih =>
    rw [Nat.succ_mul] at u
    have hp : Period p (L.drop p) := by
      intro i a; simp only [List.length_drop] at a
      rw [List.getElem_drop,List.getElem_drop]; exact h (p+i) (by omega)
    rw [Nat.succ_mul,Nat.add_comm (n*p),← List.drop_drop,copies,List.append_assoc]
    have t := ih hp (by simp; omega)
    by_cases e : n = 0
    · subst n; simp [copies]
    have w : p ≤ n*p := Nat.le_mul_of_pos_left p (by omega)
    have same : (L.drop p).take p = L.take p := by
      apply List.ext_getElem
      · simp; omega
      intro i a b
      simp only [List.length_take] at b
      rw [List.getElem_take,List.getElem_take,List.getElem_drop]; exact h i (by omega)
    rw [same] at t
    rw [t,List.take_append_drop]

def Fits (L : List α) (n : Nat) := ∃ P : Plan α, P.trace = L ∧ P.cost ≤ n

theorem grow {L : List α} {n m : Nat} (h : Fits L n) (u : n ≤ m) : Fits L m := by
  obtain ⟨p,a,b⟩ := h; exact ⟨p,a,Nat.le_trans b u⟩
theorem both {L R : List α} {n m : Nat} (h : Fits L n) (u : Fits R m) :
    Fits (L++R) (n+m+1) := by
  obtain ⟨p,a,b⟩ := h; obtain ⟨q,e,f⟩ := u
  exact ⟨.join p q,by rw [Plan.trace,a,e],by rw [Plan.cost]; omega⟩
theorem naive (L : List α) : Fits L (2*L.length) :=
  ⟨Plan.direct L,(Plan.direct_ok L).1,Nat.le_of_eq (Plan.direct_ok L).2⟩

/-- The period is tested on the actual seam sequence. Only a first
period and a residual prefix need recursive descriptions. -/
def Periodic (k : Nat) (S : List α → Prop) (L : List α) :=
  S L ∨ ∃ p, 0 < p ∧ Period p L ∧ L.length < 2^k ∧
    S (L.take p) ∧ S (L.drop (L.length/p*p))

theorem package_period {k n : Nat} {S : List α → Prop} {L : List α}
    (compile : ∀ R, S R → Fits R n) (a : Periodic k S L) :
    Fits L (2*n + 2*k + 1) := by
  rcases a with q|⟨p,b,h,l,x,y⟩
  · exact grow (compile L q) (by omega)
  obtain ⟨P,g,r⟩ := compile _ x
  obtain ⟨e,c⟩ := binary_ok (Nat.lt_of_le_of_lt (Nat.div_le_self L.length p) l) (L.take p)
  have m : Fits (copies (L.take p) (L.length/p)) (n+2*k) :=
    ⟨.share P (binary k (L.length/p)),by rw [Plan.trace,g,e],by rw [Plan.cost]; omega⟩
  have u := both m (compile _ y)
  rw [repeated h (Nat.div_mul_le_self _ _)] at u
  exact grow u (by omega)

/-- Each sub-stretch may be followed by one marked seam. -/
abbrev Blocks (α : Type) := List (List α × List α)
def stitch : Blocks α → List α
  | [] => []
  | (s,t)::r => s ++ (t ++ stitch r)
def SplitAt (S : List α → Prop) (B : Blocks α) :=
  ∀ q ∈ B, S q.1 ∧ q.2.length ≤ 1

theorem package_blocks {n : Nat} {S : List α → Prop} {B : Blocks α}
    (compile : ∀ R, S R → Fits R n) (a : SplitAt S B) :
    Fits (stitch B) (B.length * (n+4)) := by
  induction B with
  | nil => exact ⟨.empty,rfl,Nat.zero_le _⟩
  | cons pair B ih =>
    obtain ⟨s,t⟩ := pair
    have q := ih (fun _ e => a _ (List.mem_cons_of_mem _ e))
    obtain ⟨u,h⟩ := a (s,t) (by simp)
    change t.length ≤ 1 at h
    rw [stitch,List.length_cons,Nat.succ_mul]
    exact grow (both (compile s u) (both (naive t) q)) (by omega)

def Short (S : List α → Prop) (L : List α) :=
  L.length ≤ 7 ∨ ∃ B, B.length ≤ 35 ∧ SplitAt S B ∧ stitch B = L
def Levels (k : Nat) : Nat → List α → Prop
  | 0 => Periodic k (fun L => L.length ≤ 7)
  | d+1 => Periodic k (Short (Levels k d))

def budget (k : Nat) : Nat → Nat
  | 0 => 2*k+281
  | d+1 => 70*budget k d + (2*k+281)

theorem budget_bound (k d : Nat) : budget k d ≤ 2*(2*k+281)*70^d :=
  nodes (budget k) (2*k+281) (Nat.le_refl _) (fun _ => Nat.le_refl _) d

theorem package_levels {k d : Nat} {L : List α} (h : Levels k d L) :
    Fits L (budget k d) := by
  induction d generalizing L with
  | zero =>
    rw [Levels] at h; rw [budget]
    exact grow (package_period (n:=14) (fun R e => grow (naive R) (by omega)) h) (by omega)
  | succ d ih =>
    rw [Levels] at h
    have short (T : List α) (a : Short (Levels k d) T) : Fits T (35*(budget k d+4)) := by
      rcases a with e|⟨B,b,g,rfl⟩
      · exact grow (naive T) (by omega)
      exact grow (package_blocks (fun _ h => ih h) g) (Nat.mul_le_mul_right _ b)
    rw [budget]
    exact grow (package_period short h) (by omega)

/-- A seam word described by S unmarked stretches and their separating
seams. The actual recursive construction proves the factor 70, with the
direct scan as a competing bound. No node recurrence is an input. -/
theorem compress {k d : Nat} {B : Blocks α} (a : SplitAt (Levels k d) B) :
    Fits (stitch B) (min (2*(stitch B).length) (B.length*(2*(2*k+281)*70^d+4))) := by
  have h := package_blocks (fun _ g => package_levels g) a
  have t := grow h (Nat.mul_le_mul_left B.length (Nat.add_le_add_right (budget_bound _ _) 4))
  rw [Nat.min_def]; split
  · exact naive _
  exact t

theorem logarithmic {d : Nat} {B : Blocks α}
    (a : SplitAt (Levels ((stitch B).length.log2+1) d) B)
    (value : List α → β) (op : β → β → β) (append : ∀ s t, value (s++t) = op (value s) (value t)) :
    let H := (stitch B).length
    ∃ P : Plan α, P.trace = stitch B ∧
      P.cost ≤ min (2*H) (B.length*(2*(2*(H.log2+1)+281)*70^d+4)) ∧
      P.run (value []) (fun a => value [a]) op = value (stitch B) := by
  obtain ⟨P,e,h⟩ := compress a
  exact ⟨P,e,h,by rw [Plan.run_ok value op append,e]⟩


theorem first_change (f : Nat → Nat) (n : Nat) (a : f 0 ≠ f n) :
    ∃ i, i < n ∧ f i = f 0 ∧ f (i+1) ≠ f 0 := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases b : f 0 = f n
    · exact ⟨n,by omega,b.symm,Ne.symm a⟩
    obtain ⟨i,h,e,t⟩ := ih b
    exact ⟨i,by omega,e,t⟩

/-- A sequence of H seams has H+1 anchor labels. A change between
two runs contributes precisely the seam separating the two runs. -/
theorem partition_runs {S : List α → Prop} {L : List α} (f : Nat → Nat) (m : Nat)
    (mono : ∀ i j, i ≤ j → j ≤ L.length → f i ≤ f j)
    (cap : f L.length ≤ f 0 + m)
    (same : ∀ i n, i+n ≤ L.length → f i = f (i+n) → S ((L.drop i).take n)) :
    ∃ B, B.length ≤ m+1 ∧ SplitAt S B ∧ stitch B = L := by
  induction m generalizing f L with
  | zero =>
    have e := mono 0 L.length (by omega) (by omega)
    have g := same 0 L.length (by omega) (by rw [Nat.zero_add]; omega)
    simp only [List.drop_zero,List.take_length] at g
    exact ⟨[(L,[])],by simp,by simp [SplitAt,g],by simp [stitch]⟩
  | succ m ih =>
    by_cases a : f 0 = f L.length
    · have g := same 0 L.length (by omega) (by rw [Nat.zero_add]; exact a)
      simp only [List.drop_zero,List.take_length] at g
      exact ⟨[(L,[])],by simp,by simp [SplitAt,g],by simp [stitch]⟩
    obtain ⟨i,b,e,v⟩ := first_change f L.length a
    have g := same 0 i (by omega) (by rw [Nat.zero_add]; exact e.symm)
    rw [List.drop_zero] at g
    have lead := mono 0 (i+1) (by omega) (by omega)
    obtain ⟨B,u,s,r⟩ := ih (L:=L.drop (i+1)) (fun z => f (i+1+z))
      (by
        intro j k l t
        rw [List.length_drop] at t
        apply mono <;> omega)
      (by rw [List.length_drop,Nat.add_sub_of_le (by omega),Nat.add_zero]; omega)
      (by
        intro j n h eq
        rw [List.length_drop] at h
        rw [List.drop_drop]
        apply same
        · omega
        rwa [Nat.add_assoc (i+1) j n])
    refine ⟨(L.take i,[L[i]])::B,by simp; omega,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|mem
      · exact ⟨g,Nat.le_refl _⟩
      exact s x mem
    rw [stitch,r,show [L[i]] ++ L.drop (i+1) = L.drop i from (List.drop_eq_getElem_cons b).symm,
        List.take_append_drop]

theorem grid_split {S : List α → Prop} {L : List α} {h : Int} (y : Nat → Int)
    (inc : ∀ i j, i ≤ j → j ≤ L.length → y i ≤ y j)
    (pos : 0 < h) (small : y L.length - y 0 < 16*h)
    (frozen : ∀ i n, i+n ≤ L.length →
      (∀ d, h ∣ d → (y i < d ↔ y (i+n) < d) ∧ (y i = d ↔ y (i+n) = d)) →
      S ((L.drop i).take n)) : Short S L := by
  obtain ⟨f,p,q⟩ := short_span pos small
  apply Or.inr
  apply partition_runs (fun i => (f (y i)).val) 34
  · intro i j t u
    exact p _ _ (inc 0 i (by omega) (by omega)) (inc i j t u) (inc j _ u (by omega))
  · have := (f (y L.length)).isLt; omega
  intro i n u e
  exact frozen i n u (q _ _ (inc 0 i (by omega) (by omega)) (inc i _ (by omega) (by omega))
    (inc 0 _ (by omega) u) (inc _ _ u (by omega)) (Fin.ext e))

theorem base_period {L : List α} {k p : Nat} (l : L.length < 2^k)
    (b : 0 < p) (a : p ≤ 4) (h : 2*p ≤ L.length → Period p L) : Levels k 0 L := by
  rw [Levels]
  by_cases u : 2*p ≤ L.length
  · refine .inr ⟨p,b,h u,l,?_,?_⟩
    · change (L.take p).length ≤ 7
      rw [List.length_take]; omega
    change (L.drop (L.length/p*p)).length ≤ 7
    rw [List.length_drop,← Nat.mod_eq_sub_div_mul]
    have := Nat.mod_lt L.length b; omega
  exact .inl (by omega)

theorem next_period {L : List α} {k d p : Nat} (l : L.length < 2^k)
    (b : 0 < p) (h : 2*p ≤ L.length → Period p L)
    (cut : ∀ i n, i+n ≤ L.length → n < 2*p → Short (Levels k d) ((L.drop i).take n)) :
    Levels k (d+1) L := by
  rw [Levels]
  by_cases u : 2*p ≤ L.length
  · refine .inr ⟨p,b,h u,l,?_,?_⟩
    · simpa using cut 0 p (by omega) (by omega)
    let i := L.length/p*p
    have m : i ≤ L.length := Nat.div_mul_le_self _ _
    have q := Nat.mod_lt L.length b
    rw [Nat.mod_eq_sub_div_mul] at q
    have w := cut i (L.drop i).length (by rw [List.length_drop]; omega)
      (by rw [List.length_drop]; unfold i; omega)
    rwa [List.take_length] at w
  exact .inl (by simpa using cut 0 L.length (by omega) (by omega))

end Wiring.Phase.DAG
