import IU641Realize
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def center (M : Model.{u}) (P : M.obj) (n : N M) (x : M.obj) :=
  read M (arr M P n) x

def TailFrom (M : Model.{u}) (k : N M) (x y : M.obj) :=
  ∀ r, k ≤ r → read M x r.v = read M y r.v

def RelativeSquare (M : Model.{u}) (n i : N M) (x y : M.obj) :=
  ∀ r d, i < r → r < n → d < n → (digit M x r d ↔ digit M y r d)

/-- Internally indexed finite squares. Only cells and their centers are
mentioned, never the eventual continuous embedding. The last three tests
are the link, bound and separation tests at a finite stage. -/
structure Squares (M : Model.{u}) (F P m k s : M.obj) : Prop where
  width : ∀ n, n ≤ val M m n
  grow : ∀ n, val M m n ≤ val M m (S n)
  inc : ∀ i j, i < j → val M s i < val M s j
  gridCenter : ∀ n x, M.mem x (grid M) → M.mem (center M P n x) (grid M)
  refine : ∀ n x, M.mem x (grid M) →
    Square M (center M P n x) (center M P (S n) x) (val M m n)
  known : ∀ n x y, M.mem x (grid M) → M.mem y (grid M) → Square M x y n →
    center M P n x = center M P n y
  link : ∀ n i, i < n → ∀ x y, M.mem x (grid M) → M.mem y (grid M) →
    RelativeSquare M n i x y → TailFrom M (val M k i) (center M P n x) (center M P n y)
  bound : ∀ n i, i < n → ∀ x y, M.mem x (grid M) → M.mem y (grid M) →
    TailFrom M (val M k i) (center M P n x) (center M P n y) →
    TailFrom M (S (val M s i)) (read M F (center M P n x)) (read M F (center M P n y))
  split : ∀ n i d, i < n → d < n → ∀ x y, M.mem x (grid M) → M.mem y (grid M) →
    ¬ (digit M x i d ↔ digit M y i d) →
    ∀ u v, M.mem u (grid M) → M.mem v (grid M) →
      Square M (center M P n x) u (val M m n) → Square M (center M P n y) v (val M m n) →
      read M (read M F u) (val M s i).v ≠ read M (read M F v) (val M s i).v

def diagonalRow (M : Model.{u}) (P x : M.obj) (r : N M) :=
  pick M.empty fun b => ∀ z, M.mem z b ↔ M.mem z M.omega ∧
    digit M (center M P (S (plus r (asN M z))) x) r (asN M z)

def diagonal (M : Model.{u}) (P x : M.obj) :=
  pick M.empty (IsSeq (diagonalRow M P x))

theorem diagonalRowV (P : M.obj) {x : Γ → M.obj} {r : Γ → N M} (hx : V A x) (hr : Num A r) :
    V A (fun a => diagonalRow M P (x a) (r a)) := by
  unfold diagonalRow
  apply V.pick (V.const _)
  unfold digit center arr
  fd

theorem diagonalV (P : M.obj) {x : Γ → M.obj} (hx : V A x) :
    V A (fun a => diagonal M P (x a)) := by
  unfold diagonal
  apply V.pick (V.const _)
  unfold IsSeq
  repeat' first | with_reducible apply diagonalRowV | fo1

theorem diagonalRow_spec (M : Model.{u}) (P x : M.obj) (r : N M) (z : M.obj) :
    M.mem z (diagonalRow M P x r) ↔ M.mem z M.omega ∧
      digit M (center M P (S (plus r (asN M z))) x) r (asN M z) := by
  apply pick_set
  apply sep
  unfold digit center arr
  fd

theorem diagonal_seq (M : Model.{u}) (P x : M.obj) : IsSeq (diagonalRow M P x) (diagonal M P x) := by
  apply pick_set
  apply seq_exists
  apply diagonalRowV <;> fo

theorem diagonal_grid (M : Model.{u}) (P x : M.obj) : M.mem (diagonal M P x) (grid M) := by
  have e := diagonal_seq M P x
  apply (space_spec _ _ _).mpr
  refine ⟨fun z => (e _).trans (by simp only [seq_read e]),?_⟩
  intro r
  rw [seq_read e]
  exact (M.power_spec _ _).mpr fun _ h => ((diagonalRow_spec _ _ _ _ _).mp h).1

theorem diagonal_bit (M : Model.{u}) (P x : M.obj) (r d : N M) :
    digit M (diagonal M P x) r d ↔ digit M (center M P (S (plus r d)) x) r d := by
  rw [digit,seq_read (diagonal_seq _ _ _),diagonalRow_spec,and_iff_right d.ok,asN_v]

variable {F P m k s x y : M.obj}

theorem Squares.later (a : Squares M F P m k s) (hx : M.mem x (grid M)) {n t : N M}
    (e : n ≤ t) : Square M (center M P n x) (center M P t x) (val M m n) := by
  have z : n ≤ t → val M m n ≤ val M m t ∧
      Square M (center M P n x) (center M P t x) (val M m n) := by
    apply D.ind (r:=fun l => n ≤ l → val M m n ≤ val M m l ∧
      Square M (center M P n x) (center M P l x) (val M m n)) _ _ _ t
    · unfold Square digit center arr; fo
    · intro h; rw [anti h (zle _)]; exact ⟨refl _,fun _ _ _ _ => Iff.rfl⟩
    intro i ih h
    rcases h with rfl|h
    · exact ⟨refl _,fun _ _ _ _ => Iff.rfl⟩
    obtain ⟨u,v⟩ := ih (ltS.mp h)
    exact ⟨ll u (a.grow _),fun r d l g => (v r d l g).trans
      (a.refine _ _ hx r d (tll l u) (tll g u))⟩
  exact (z e).2

theorem Squares.cell (a : Squares M F P m k s) (hx : M.mem x (grid M)) (n : N M) :
    Square M (center M P n x) (diagonal M P x) (val M m n) := by
  intro r d hr hd
  rw [diagonal_bit]
  rcases total n (S (plus r d)) with h|h
  · exact a.later hx h r d hr hd
  · exact (a.later hx (le_of_lt h) r d (tll (ltS.mpr (leP _ _)) (a.width _))
      (tll (ltS.mpr (leQ _ _)) (a.width _))).symm

theorem Squares.continuous (a : Squares M F P m k s) (hx : M.mem x (grid M))
    (hy : M.mem y (grid M)) {n : N M} (g : Square M x y n) :
    Square M (diagonal M P x) (diagonal M P y) n := by
  intro r d h l
  have b := a.cell hx n r d (tll h (a.width _)) (tll l (a.width _))
  rw [a.known _ _ _ hx hy g] at b
  exact b.symm.trans (a.cell hy n _ _ (tll h (a.width _)) (tll l (a.width _)))

end IU641.FO
