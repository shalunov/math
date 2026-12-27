import IU225Refine
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Shuffle
open IU225.Avoid IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

variable {a l w g c d : M.obj} {b n j i t : N M}
variable {Γ : Type u} {A : Ctx M Γ}

def reach (M : Model.{u}) (g : M.obj) (n : N M) :=
  iter 0 (fun i z => S (plus z (val M g i))) n
theorem reach_spec (g : M.obj) (n : N M) : Wide M g n (reach M g n) := by
  apply D.ind (r:=fun i => Wide M g i (reach M g i)) _ _ _ n
  · unfold Wide reach; fx
  · exact ⟨zle _,fun i h => (lt0 _ h).elim⟩
  · intro i h
    have k : reach M g (S i) = S (plus (reach M g i) (val M g i)) :=
      iter_succ _ (s:=fun j z => S (plus z (val M g j))) (by intro C D j k u v; fd) _
    rw [k]
    refine ⟨monoS (ll h.1 (leP _ _)),fun j hj => ltS.mpr ?_⟩
    rcases ltS.mp hj with rfl|z
    · exact leQ _ _
    · exact ll (.inr (h.2 _ z)) (leP _ _)

def size (M : Model.{u}) (l w : M.obj) (i : N M) :=
  powTwo (cut (val M w i) (val M l i))
def first (M : Model.{u}) (l w : M.obj) (j : N M) :=
  iter 0 (fun i z => plus z (size M l w i)) j
theorem firstZ (l w : M.obj) : first M l w 0 = 0 :=
  iter_zero _ (s:=fun i z => plus z (size M l w i))
    (by intro C D i j h k; unfold size powTwo; fx)
theorem firstS (l w : M.obj) (i : N M) :
    first M l w (S i) = plus (first M l w i) (size M l w i) :=
  iter_succ _ (s:=fun i z => plus z (size M l w i))
    (by intro C D i j h k; unfold size powTwo; fx) _

theorem positive (i : N M) : 0 < powTwo i := by
  apply D.ind (r:=fun i => 0 < powTwo i) _ _ _ i
  · unfold powTwo; fx
  · rw [power0]; exact IU823FO.next 0
  · intro j h; rw [powerS]; exact tll h (leP _ _)
theorem rises (l w : M.obj) (i : N M) : i ≤ first M l w i := by
  apply D.ind (r:=fun i => i ≤ first M l w i) _ (zle _) _ i
  · unfold first size powTwo; fx
  · intro j h; rw [firstS]
    have k := strictR (first M l w j) (positive (cut (val M w j) (val M l j)))
    rw [p0] at k
    exact Sle.mpr (llt h k)
theorem before (l w : M.obj) (h : i ≤ j) : first M l w i ≤ first M l w j := by
  apply D.ind (r:=fun j => i ≤ j → first M l w i ≤ first M l w j) _ _ _ j h
  · unfold first size powTwo; fx
  · intro t; rw [anti t (zle _)]; exact refl _
  · intro m ih a
    rcases a with rfl|u
    · exact refl _
    rw [firstS]; exact ll (ih (ltS.mp u)) (leP _ _)

def tile (M : Model.{u}) (l w : M.obj) (j t : N M) := plus (first M l w j) t
theorem earlier (h : i < j) (k : t < size M l w i) :
    tile M l w i t < first M l w j :=
  tll (strictR _ k) (ll (.inl (firstS _ _ i).symm) (before l w (Sle.mpr h)))

theorem tile_unique {u : N M} (h : t < size M l w i) (k : u < size M l w j)
    (e : tile M l w i t = tile M l w j u) : i = j ∧ t = u := by
  rcases total i j with (rfl|a)|a
  · exact ⟨rfl,cancel e⟩
  · exact (nlt (ll (leP (first M l w j) u) (.inl e.symm)) (earlier a h)).elim
  · exact (nlt (ll (leP (first M l w i) t) (.inl e)) (earlier a k)).elim
theorem tile_exists (l w : M.obj) (n : N M) {z : N M} (h : z < first M l w n) :
    ∃ i t, i < n ∧ t < size M l w i ∧ z = tile M l w i t := by
  apply D.ind (r:=fun n => z < first M l w n →
    ∃ i t, i < n ∧ t < size M l w i ∧ z = tile M l w i t) _ _ _ n h
  · unfold tile first size powTwo; fx
  · rw [firstZ]; exact fun e => (lt0 _ e).elim
  intro i ih e
  rw [firstS] at e
  rcases split_sum _ _ _ e with r|⟨t,k,q⟩
  · obtain ⟨u,v,h,k,q⟩ := ih r
    exact ⟨u,v,trans h (IU823FO.next _),k,q⟩
  · exact ⟨i,t,IU823FO.next _,k,q⟩

/-- Splitting a single test into two equal halves repeatedly,
including when the cylinder is disabled. -/
theorem blockCost (a : M.obj) (j e : N M) :
    ∀ l z : N M, plus l e ≤ b →
    (∀ t, t < powTwo e → val M d (plus z t) = plus l e ∧
        (Has c (plus z t) ↔ Has a j)) →
    cost c d b (plus z (powTwo e)) =
      if Has a j then plus (cost c d b z) (powTwo (cut b l)) else cost c d b z := by
  apply D.ind (r:=fun e => ∀ l z : N M, plus l e ≤ b →
    (∀ t, t < powTwo e → val M d (plus z t) = plus l e ∧
        (Has c (plus z t) ↔ Has a j)) →
    cost c d b (plus z (powTwo e)) =
      if Has a j then plus (cost c d b z) (powTwo (cut b l)) else cost c d b z) _ _ _ e
  · unfold cost Has powTwo; fx
  · intro l z _ h
    rw [power0] at h ⊢
    have q := h _ (IU823FO.next 0)
    simp only [p0] at q
    rw [show plus z 1 = S z from (ps z 0).trans (congrArg S (p0 z)),costS,q.1]
    by_cases v : Has a j
    · rw [ite_eq_left v,ite_eq_left (q.2.mpr v)]
    · rw [ite_eq_right v,ite_eq_right (mt q.2.mp v)]
  intro i ih l z u h
  have v : plus (S l) i = plus l (S i) := by rw [sp,ps]
  have a0 : plus (S l) i ≤ b := by rwa [v]
  have g := ih (S l) z a0 (fun t k => by
    rw [v]; exact h _ (by rw [powerS]; exact tll k (leP _ _)))
  have q := ih (S l) (plus z (powTwo i)) a0 (fun t k => by
    rw [v,IU863.assoc]; exact h _ (by rw [powerS]; exact strictR _ k))
  rw [powerS,twice,← IU863.assoc,q,g]
  split
  · rw [IU863.assoc]
    exact congrArg _ (pay (Sle.mp (ll (leP _ _) a0)))
  · rfl

def Packed (M : Model.{u}) (a l w c d : M.obj) :=
  ∀ j t, t < size M l w j →
    val M d (tile M l w j t) = val M w j ∧ (Has c (tile M l w j t) ↔ Has a j)

theorem exactCost (p : Packed M a l w c d) (h : ∀ j, val M l j ≤ val M w j)
    (u : ∀ j, j < n → val M w j ≤ b) :
    cost c d b (first M l w n) = cost a l b n := by
  apply D.ind (r:=fun n => (∀ j, j < n → val M w j ≤ b) →
    cost c d b (first M l w n) = cost a l b n) _ _ _ n u
  · unfold cost first size Has powTwo; fx
  · intro _; rw [firstZ,costZ,costZ]
  intro i ih k
  have e : plus (val M l i) (cut (val M w i) (val M l i)) = val M w i :=
    (comm _ _).trans (IU863.rem_spec (h _))
  have q := blockCost (M:=M) (b:=b) (c:=c) (d:=d) a i
    (cut (val M w i) (val M l i)) (val M l i) (first M l w i)
    (by rw [e]; exact k i (IU823FO.next _)) (fun t v => by rw [e]; exact p _ _ v)
  rw [firstS,costS,← ih (fun j hj => k _ (trans hj (IU823FO.next _)))]
  exact q
end IU225.Shuffle
