import RN32Proof.Network
namespace RN
def pack (y : Int) : Nat := if y < 0 then (-2*y-1).toNat else (2*y).toNat
def unpack (n : Nat) : Int := if n%2 = 0 then (n/2 : Nat) else -((n/2 : Nat) : Int)-1
theorem pack_unpack (n : Nat) : pack (unpack n) = n := by
  unfold pack unpack; split <;> split <;> omega
theorem unpack_pack (y : Int) : unpack (pack y) = y := by
  unfold unpack pack; split <;> split <;> omega
def code (m : Nat) (j : Int) (w : Nat) := 2 + ((m+1)*pack j+w)
def layer (m i : Nat) := unpack ((i-2)/(m+1))
def wordAt (m i : Nat) := (i-2)%(m+1)
def move (m : Nat) (p : Int) (i : Nat) :=
  if i < 2 then i else code m (layer m i+p) (wordAt m i)
theorem decode (m : Nat) (j : Int) (w : Nat) (hw : w < m+1) :
    layer m (code m j w) = j ∧ wordAt m (code m j w) = w := by
  simp [layer,wordAt,code,Nat.mul_add_div (Nat.succ_pos m),
    Nat.div_eq_of_lt hw,Nat.mod_eq_of_lt hw,unpack_pack]
theorem recode (m i : Nat) (h : 2 ≤ i) : code m (layer m i) (wordAt m i) = i := by
  unfold layer wordAt code
  rw [pack_unpack,Nat.div_add_mod]; omega
theorem move_code (m : Nat) (p j : Int) (w : Nat) (hw : w < m+1) :
    move m p (code m j w) = code m (j+p) w := by
  unfold move
  rw [ite_eq_right (by unfold code; omega),(decode _ _ _ hw).1,(decode _ _ _ hw).2]
theorem move_inv (m : Nat) (p : Int) (x : Nat) : move m (-p) (move m p x) = x := by
  by_cases h : x < 2
  · simp [move,h]
  · rw [show move m p x = code m (layer m x+p) (wordAt m x) by simp [move,h],
        move_code m (-p) (layer m x+p) (wordAt m x) (Nat.mod_lt (x-2) (Nat.succ_pos m)),show layer m x+p + -p = layer m x by omega,
        recode _ _ (by omega)]

def renameFrame (f : Nat → Nat) (a : Frame) : Frame := ⟨a.es.map fun (i,j) => (f i,f j),a.closed⟩
def Pull (g : Nat → Nat) (G : Graph) : Graph := fun i j => G (g i) (g j)
section
variable {f g : Nat → Nat} (gf : ∀ x, g (f x) = x) (fg : ∀ x, f (g x) = x)
include gf fg
theorem renamed (a : Frame) : relation (renameFrame f a).es = Pull g (relation a.es) := by
  funext i j; apply propext
  simp only [renameFrame,relation,List.mem_map,Pull]
  constructor
  · rintro ⟨⟨x,y⟩,m,e⟩; cases e; simpa [gf] using m
  · exact fun m => ⟨(g i,g j),m,by simp [fg]⟩
theorem pull_walk (G : Graph) (i j : Nat) : Walk (Pull g G) i j ↔ Walk G (g i) (g j) := by
  constructor
  · intro w
    induction w with
    | refl => exact .refl _
    | edge e => exact .edge e
    | symm _ ih => exact ih.symm
    | trans _ _ a b => exact a.trans b
  · have aux (x y) (w : Walk G x y) : Walk (Pull g G) (f x) (f y) := by
      induction w with
      | refl => exact .refl _
      | edge e => exact .edge (by simp [Pull,gf,e])
      | symm _ ih => exact ih.symm
      | trans _ _ a b => exact a.trans b
    intro w; simpa [fg] using aux _ _ w
omit fg in
theorem pull_inc (G : Graph) (i : Nat) : incident (Pull g G) i ↔ incident G (g i) := by
  constructor
  · rintro ⟨y,e⟩; exact ⟨g y,e⟩
  · rintro ⟨y,e⟩; exact ⟨f y,by simpa [Pull,gf] using e⟩

theorem rename_exact {G : Graph} {A : Region} {a : Frame} (h : Exact G A a) :
    Exact (Pull g G) (fun i => A (g i)) (renameFrame f a) := by
  obtain ⟨t,xs,b,n⟩ := h
  constructor
  · rw [renamed gf fg]
    constructor
    · intro i; rw [pull_inc gf,pull_inc gf,t.1]
    · intro i j u v; rw [pull_walk gf fg,pull_walk gf fg,t.2 _ _ u v]
  · refine ⟨xs.map f,?_,by simp [renameFrame,n]⟩
    constructor
    · intro x hx
      obtain ⟨i,m,rfl⟩ := List.mem_map.mp hx
      obtain ⟨a,c⟩ := b.valid i m
      rw [hidden,pull_inc gf,gf]
      exact ⟨a,fun j hj w => c _ hj (by simpa [pull_walk gf fg,gf] using w)⟩
    · rw [List.pairwise_map]
      exact b.separate.imp fun h w => h (by simpa [pull_walk gf fg,gf] using w)
    · rintro i ⟨u,v⟩
      have ht : hidden G A (g i) := by
        refine ⟨(pull_inc gf G i).mp u,?_⟩
        intro j hj w
        exact v (f j) (by simpa [gf] using hj) (by simpa [pull_walk gf fg,gf] using w)
      obtain ⟨x,m,w⟩ := b.cover _ ht
      exact ⟨f x,List.mem_map_of_mem m,by simpa [pull_walk gf fg,gf] using w⟩
end
end RN
