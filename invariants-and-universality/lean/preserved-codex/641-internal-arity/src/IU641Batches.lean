import IU641KeepingFO
import IU641PairRange
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


/-- The finite outputs of the fixed simultaneous thinning algorithm,
specialized to the shared-head tests and dependencies [0,j]. This uses
internal arrays of finite prefixes. No limit function occurs in the tests. -/
structure Batches (M : Model.{u}) (R P m : M.obj) : Prop where
  width : ∀ n, n ≤ val M m n
  grow : ∀ n, val M m n < val M m (S n)
  preserve : ∀ n x, M.mem x (grid M) →
    Square M (center M P n x) (center M P (S n) x) (val M m n)
  known : ∀ n x y, M.mem x (grid M) → M.mem y (grid M) → Square M x y n →
    Square M (center M P n x) (center M P n y) (val M m n)
  tail : ∀ n j, j < n → ∀ x y, M.mem x (grid M) → M.mem y (grid M) →
    (∀ r, r ≤ j → (digit M x r n ↔ digit M y r n)) →
    ∀ d, val M m n ≤ d → d < val M m (S n) →
      (digit M (center M P (S n) x) j d ↔ digit M (center M P (S n) y) j d)
  record : ∀ n j, j ≤ n → ∃ d, val M m n ≤ d ∧ d < val M m (S n) ∧
    ∀ x, M.mem x (grid M) → (digit M (center M P (S n) x) j d ↔ digit M x j n)
  secure : ∀ n k t, cp k t ≤ n → ∀ x y, M.mem x (grid M) → M.mem y (grid M) →
    ¬ (digit M x k n ↔ digit M y k n) →
    ∀ u v, M.mem u (grid M) → M.mem v (grid M) →
      Square M (center M P (S n) x) u (val M m (S n)) →
      Square M (center M P (S n) y) v (val M m (S n)) →
      M.mem (M.ordered u (splice M u v k)) (chartOpen M R k t)

variable {R P m x y : M.obj}

theorem Batches.later (a : Batches M R P m) (hx : M.mem x (grid M)) {n t : N M}
    (e : n ≤ t) : Square M (center M P n x) (center M P t x) (val M m n) := by
  revert e
  apply D.ind (r:=fun t => n ≤ t → Square M (center M P n x) (center M P t x) (val M m n)) _ _ _ t
  · unfold Square digit center arr; fo
  · intro h; rw [anti h (zle _)]; exact fun _ _ _ _ => Iff.rfl
  intro i ih h
  rcases h with rfl|h
  · exact fun _ _ _ _ => Iff.rfl
  have b := bmono a.grow (ltS.mp h)
  exact fun r d l g => (ih (ltS.mp h) r d l g).trans (a.preserve i _ hx r d (tll l b) (tll g b))

theorem Batches.fixed (a : Batches M R P m) (hx : M.mem x (grid M)) (n : N M) :
    Square M (center M P n x) (diagonal M P x) (val M m n) := by
  intro r d hr hd
  rw [diagonal_bit]
  rcases total n (S (plus r d)) with h|h
  · exact a.later hx h r d hr hd
  · exact (a.later hx (le_of_lt h) r d (tll (ltS.mpr (leP _ _)) (a.width _))
      (tll (ltS.mpr (leQ _ _)) (a.width _))).symm

theorem Batches.reflect (a : Batches M R P m) (hx : M.mem x (grid M))
    (hy : M.mem y (grid M)) (j : N M)
    (e : E0 M (read M (diagonal M P x) j.v) (read M (diagonal M P y) j.v)) :
    E0 M (read M x j.v) (read M y j.v) := by
  obtain ⟨b,h⟩ := e
  refine ⟨plus j b,?_⟩
  intro n l
  have q := ll (leP j b) l
  obtain ⟨d,f,g,t⟩ := a.record n j q
  have hj := tll (ltS.mpr q) (a.width (S n))
  have u := h d (ll (ll (leQ j b) l) (ll (a.width n) f))
  exact (t _ hx).symm.trans ((a.fixed hx _ _ _ hj g).trans
    (u.trans ((a.fixed hy _ _ _ hj g).symm.trans (t _ hy))))

theorem Batches.triangular (a : Batches M R P m) (hx : M.mem x (grid M))
    (hy : M.mem y (grid M)) (j : N M)
    (h : ∀ r : N M, r ≤ j → E0 M (read M x r.v) (read M y r.v)) :
    E0 M (read M (diagonal M P x) j.v) (read M (diagonal M P y) j.v) := by
  let p (i b : N M) := ∀ n, b ≤ n → (digit M x i n ↔ digit M y i n)
  obtain ⟨l,u⟩ := boundN (p:=p) (by intro Δ C i b e f; unfold p digit; fo)
    (S j) (fun i e => h i (ltS.mp e))
  let n := plus (S j) l
  refine ⟨val M m n,?_⟩
  intro d e
  obtain ⟨b,f,g⟩ := first_exists (p:=fun b => d < val M m (S b)) (by fo)
    ⟨d,tll (next _) (a.width _)⟩
  have low : n ≤ b := (total _ _).elim id (fun r => (nlt (ll (bmono a.grow (Sle.mpr r)) e) f).elim)
  have l' : val M m b ≤ d := by
    rcases casesN b with rfl|⟨i,rfl⟩
    · exact ll (bmono a.grow (zle _)) e
    exact (total _ _).elim id (fun r => (g _ (next _) r).elim)
  have jb := Sle.mp (ll (leP (S j) l) low)
  have hj := tll (trans jb (next _)) (a.width _)
  apply (a.fixed hx _ _ _ hj f).symm.trans
  refine Iff.trans (a.tail b j jb x y hx hy ?_ d l' f) (a.fixed hy _ _ _ hj f)
  intro i hi
  obtain ⟨v,q,s⟩ := u _ (ltS.mpr hi)
  exact s _ (ll q (ll (leQ _ _) low))

theorem Batches.finish (a : Batches M R P m) :
    ∃ F, Triangle M (tests M R) F ∧ ContinuousOnGrid M F := by
  obtain ⟨F,h,e⟩ := make_graph (X:=grid M) (diagonalV P (V.root M))
    (fun x _ => diagonal_grid M P x)
  refine ⟨F,⟨h,?_⟩,?_⟩
  · intro x y hx hy
    rw [e _ hx,e _ hy]
    refine ⟨⟨fun q j => a.reflect hx hy _ (q j),
      fun q j => a.triangular hx hy j (fun r _ => q r)⟩,a.triangular hx hy,?_⟩
    intro k s t
    obtain ⟨n,l,g⟩ := s (cp k t)
    rw [tests_at]
    exact a.secure n k t l x y hx hy g _ _ (diagonal_grid _ _ _) (diagonal_grid _ _ _)
      (a.fixed hx _) (a.fixed hy _)
  · intro x hx n
    refine ⟨n,?_⟩
    intro y hy g
    rw [e _ hx,e _ hy]
    intro r d hr hd
    have u := tll hr (a.width n)
    have v := tll hd (a.width n)
    exact (a.fixed hx _ _ _ u v).symm.trans
      ((a.known n x y hx hy g _ _ u v).trans (a.fixed hy _ _ _ u v))

end IU641.FO
