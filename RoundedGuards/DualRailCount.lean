namespace Rail
theorem recover (k : Nat) : (2*k - (if k>0 then 1 else 0)+1)/2=k := by split <;> omega
theorem floorFails : (2*1-1)/2 ≠ (1:Nat) := by decide
-- Process vertices in path order; a present incoming edge extends a run.
inductive Path where
 | start
 | vertex (rest : Path) (edge : Bool)
def stats : Path → Nat × Nat × Nat
 | .start => (1,0,1)
 | .vertex p e => let (v,a,c) := stats p; (v+1,a+e.toNat,c+(!e).toNat)
theorem balance (p : Path) : (stats p).2.2 + (stats p).2.1 = (stats p).1 := by
 induction p with
 | start => rfl
 | vertex p e ih => 
   simp only [stats]
   generalize stats p = t at *
   obtain ⟨v,a,c⟩ := t
   cases e <;> simp at * <;> omega
theorem forest (p : Path) : (stats p).2.2 = (stats p).1 - (stats p).2.1 := by
 have := balance p; omega
-- The empty graph and disjoint unions of nonempty paths.
def total : List Path → Nat × Nat × Nat
 | [] => (0,0,0)
 | p::ps => let (v,e,c) := stats p; let (w,d,k) := total ps; (v+w,e+d,c+k)
theorem components (ps : List Path) : (total ps).2.2 = (total ps).1 - (total ps).2.1 := by
 suffices (total ps).2.2 + (total ps).2.1 = (total ps).1 by omega
 induction ps with
 | nil => rfl
 | cons p ps ih =>
   have h := balance p
   simp only [total]
   generalize stats p = t at *
   generalize total ps = u at *
   obtain ⟨v,a,c⟩ := t
   obtain ⟨w,b,d⟩ := u
   simp at *; omega
end Rail
