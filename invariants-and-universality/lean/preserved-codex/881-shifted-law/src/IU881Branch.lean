import IU881Project
/-! The leftmost branch through an internally unbounded system of words.
The decisions are separated over the model's own omega. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v : M.obj} {k n m l : N M}

def front (R O Y : M.obj) (n : N M) (w : M.obj) :=
  M.sub w n.v ∧ fit R w Y n ∧ ¬ seen M O w n

def alive (R O Y : M.obj) (n : N M) (x : M.obj) :=
  ∀ m : N M, ∃ l, m ≤ l ∧ ∃ w, front R O Y l w ∧ same n w x

def left (R O Y : M.obj) (n : N M) (x : M.obj) :=
  ∀ m : N M, ∃ l, m ≤ l ∧ ∃ w, front R O Y l w ∧ same n w x ∧ ¬ M.mem n.v w

def canonical (R O Y : M.obj) (n : N M) (x : M.obj) :=
  alive R O Y n x ∧ ∀ i, i < n → (M.mem i.v x ↔ ¬ left R O Y i x)

theorem frontD (R O Y : M.obj) (a : Num A i) (b : V A f) :
    D A (fun z => front R O Y (i z) (f z)) := by
  unfold front fit edge; repeat' first | with_reducible apply seenD | fs881

theorem canD (R O Y : M.obj) (a : Num A i) (b : V A f) :
    D A (fun z => canonical R O Y (i z) (f z)) := by
  unfold canonical alive left same; repeat' first | with_reducible apply frontD | fs881

theorem move_left {x y : M.obj} (s : same n x y) (p : left R O Y n x) :
    left R O Y n y := by
  intro m
  obtain ⟨l,h,w,f,b,t⟩ := p m
  exact ⟨l,h,w,f,b.chain s,t⟩

theorem left_iff {x y : M.obj} (R O Y : M.obj) (s : same n x y) :
    left R O Y n x ↔ left R O Y n y :=
  ⟨move_left s,move_left s.rev⟩

theorem same_next {x y : M.obj} (s : same n x y) (e : M.mem n.v x ↔ M.mem n.v y) :
    same (S n) x y := by
  intro i hi
  rcases ltS.mp hi with rfl|u
  · exact e
  · exact s _ u

theorem continue_path {x y : M.obj} (c : canonical R O Y n x)
    (s : same n x y) (t : M.mem n.v y ↔ ¬ left R O Y n x) :
    canonical R O Y (S n) y := by
  constructor
  · intro m
    by_cases h : left R O Y n x
    · obtain ⟨l,le,w,f,b,u⟩ := h m
      exact ⟨l,le,w,f,same_next (b.chain s) (iff_of_false u (fun a => t.mp a h))⟩
    obtain ⟨a,ha⟩ := Classical.not_forall.mp h
    obtain ⟨l,le,w,f,b⟩ := c.1 (plus m a)
    have hw : M.mem n.v w := by
      apply Classical.byContradiction; intro e
      exact ha ⟨l,ll (leQ _ _) le,w,f,b,e⟩
    exact ⟨l,ll (leP _ _) le,w,f,same_next (b.chain s) (iff_of_true hw (t.mpr h))⟩
  · intro i hi
    rcases ltS.mp hi with rfl|u
    · exact t.trans (not_congr (left_iff R O Y s))
    exact (s i u).symm.trans ((c.2 i u).trans
      (not_congr (left_iff R O Y (s.mono (le_of_lt u)))))

theorem canonical_exists (h : ∀ l : N M, ∃ w, front R O Y l w) (n : N M) :
    ∃ x, canonical R O Y n x := by
  apply D.ind (r:=fun i => ∃ x, canonical R O Y i x) _ _ _ n
  · apply D.ex; apply canD <;> sets881
  · refine ⟨M.empty,fun m => ?_,fun i hi => (lt0 i hi).elim⟩
    obtain ⟨w,f⟩ := h m
    exact ⟨m,refl m,w,f,fun i hi => (lt0 i hi).elim⟩
  · rintro i ⟨x,c⟩
    by_cases p : left R O Y i x
    · refine ⟨pre i x,continue_path c (pre_same i x).rev ?_⟩
      exact iff_of_false (fun a => ir i ((pre_ext i x).1 _ a)) (fun u => u p)
    refine ⟨tag M x i.v,continue_path c ?_ ?_⟩
    · intro j hj
      rw [tag_mem,or_iff_left (show j.v ≠ i.v from fun e => ne_of_lt hj (N.ext e))]
    · exact iff_of_true (tag_mem.mpr (.inr rfl)) p

theorem can_unique {x y : M.obj} (c : canonical R O Y m x) (d : canonical R O Y n y)
    (hm : k ≤ m) (hn : k ≤ n) : same k x y := by
  apply D.ind (r:=fun i => i ≤ m → i ≤ n → same i x y) _ _ _ k hm hn
  · unfold same; sets881
  · exact fun _ _ i hi => (lt0 i hi).elim
  · intro i ih a b
    have u := Sle.mp a
    have v := Sle.mp b
    have s := ih (le_of_lt u) (le_of_lt v)
    exact same_next s ((c.2 i u).trans
      ((not_congr (left_iff R O Y s)).trans (d.2 i v).symm))

def path (M : Model.{u}) (R O Y : M.obj) :=
  cut M M.omega fun t => ∃ x, canonical R O Y (S (asN M t)) x ∧ M.mem t x

theorem path_mem (M : Model.{u}) (R O Y t : M.obj) :
    M.mem t (path M R O Y) ↔ M.mem t M.omega ∧
    ∃ x, canonical R O Y (S (asN M t)) x ∧ M.mem t x := by
  apply mem_cut; apply D.ex; apply D.and; · apply canD <;> sets881
  sets881

theorem path_live (h : ∀ l : N M, ∃ w, front R O Y l w) (n : N M) :
    alive R O Y n (path M R O Y) := by
  obtain ⟨x,c⟩ := canonical_exists h n
  intro m
  obtain ⟨l,u,w,f,s⟩ := c.1 m
  refine ⟨l,u,w,f,s.chain (fun i hi => ?_)⟩
  rw [path_mem,and_iff_right i.ok,asN_v]
  constructor
  · intro t
    obtain ⟨y,d⟩ := canonical_exists h (S i)
    exact ⟨y,d,(can_unique c d (Sle.mpr hi) (refl _ ) _ (next i)).mp t⟩
  · rintro ⟨y,d,t⟩
    exact (can_unique c d (Sle.mpr hi) (refl _) _ (next i)).mpr t

end IU881.Shift
