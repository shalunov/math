import IU641Batches
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def GridTests (M : Model.{u}) (U D : M.obj) :=
  M.sub U (grid M) ∧
  (∀ n, M.sub (arr M D n) (grid M) ∧
    (∀ x, M.mem x (arr M D n) → ∃ a, ∀ y, M.mem y (grid M) → Square M x y a → M.mem y (arr M D n)) ∧
    (∀ x, M.mem x (grid M) → ∀ a, ∃ y, M.mem y (arr M D n) ∧ Square M x y a)) ∧
  ∀ x, M.mem x (grid M) → (∀ n, M.mem x (arr M D n)) → M.mem x U

def LiftData (M : Model.{u}) (I U D f : M.obj) :=
  GridTests M U D ∧ GraphOn M f U (grid M) ∧
  (∀ x, M.mem x U → cls1 M (read M f x) = read M I (cls1 M x)) ∧
  ∀ x, M.mem x U → ∀ n, ∃ m, ∀ y, M.mem y U → Square M x y m →
    Square M (read M f x) (read M f y) n

/-- Finite simultaneous thinning with singleton dependencies and no
marker. The recorded bit can be from the activation prefix or a later
stage. All bounds and coding maps are in the original model. -/
structure Singletons (M : Model.{u}) (D P m : M.obj) : Prop where
  width : ∀ n, n ≤ val M m n
  grow : ∀ n, val M m n < val M m (S n)
  preserve : ∀ n x, M.mem x (grid M) →
    Square M (center M P n x) (center M P (S n) x) (val M m n)
  known : ∀ n x y, M.mem x (grid M) → M.mem y (grid M) → Square M x y n →
    Square M (center M P n x) (center M P n y) (val M m n)
  localRow : ∀ n, ∀ r : N M, ∀ x y, M.mem x (grid M) → M.mem y (grid M) →
    read M x r.v = read M y r.v →
      read M (center M P n x) r.v = read M (center M P n y) r.v
  recorded : ∀ r i, ∃ n d, r < val M m n ∧ d < val M m n ∧
    ∀ x, M.mem x (grid M) → (digit M (center M P n x) r d ↔ digit M x r i)
  secure : ∀ n x, M.mem x (grid M) → ∀ y, M.mem y (grid M) →
    Square M (center M P (S n) x) y (val M m (S n)) → M.mem y (arr M D n)

variable {D P m x y : M.obj}

theorem Singletons.fixed (a : Singletons M D P m) (hx : M.mem x (grid M)) (n : N M) :
    Square M (center M P n x) (diagonal M P x) (val M m n) := by
  have later (i t : N M) : i ≤ t →
      Square M (center M P i x) (center M P t x) (val M m i) := by
    apply IU823FO.D.ind (r:=fun t => i ≤ t → Square M (center M P i x) (center M P t x) (val M m i)) _ _ _ t
    · unfold Square digit center arr; fo
    · intro h; rw [anti h (zle _)]; exact fun _ _ _ _ => Iff.rfl
    intro j ih h
    rcases h with rfl|h
    · exact fun _ _ _ _ => Iff.rfl
    have b := bmono a.grow (ltS.mp h)
    exact fun r d l g => (ih (ltS.mp h) r d l g).trans (a.preserve j _ hx r d (tll l b) (tll g b))
  intro r d hr hd
  rw [diagonal_bit]
  rcases total n (S (plus r d)) with h|h
  · exact later _ _ h r d hr hd
  · exact (later _ _ (le_of_lt h) r d (tll (ltS.mpr (leP _ _)) (a.width _))
      (tll (ltS.mpr (leQ _ _)) (a.width _))).symm

theorem Singletons.row_iff (a : Singletons M D P m) (hx : M.mem x (grid M))
    (hy : M.mem y (grid M)) (r : N M) :
    read M (diagonal M P x) r.v = read M (diagonal M P y) r.v ↔ read M x r.v = read M y r.v := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro ne
    obtain ⟨i,q⟩ := real_disagreement (((space_spec _ _ _).mp hx).2 _) (((space_spec _ _ _).mp hy).2 _) ne
    obtain ⟨n,d,u,v,b⟩ := a.recorded r i
    have p := (b x hx).symm.trans (a.fixed hx n r d u v)
    have g := (b y hy).symm.trans (a.fixed hy n r d u v)
    unfold digit at p g
    rw [e] at p
    exact q (p.trans g.symm)
  · intro e
    apply Classical.byContradiction
    intro ne
    obtain ⟨d,q⟩ := real_disagreement
      (((space_spec _ _ _).mp (diagonal_grid M P x)).2 r)
      (((space_spec _ _ _).mp (diagonal_grid M P y)).2 r) ne
    apply q
    change digit M (diagonal M P x) r d ↔ digit M (diagonal M P y) r d
    rw [diagonal_bit,diagonal_bit,digit,digit,a.localRow _ r _ _ hx hy e]

theorem Singletons.square (a : Singletons M D P m) (hx : M.mem x (grid M))
    (hy : M.mem y (grid M)) {n : N M} (e : Square M x y n) :
    Square M (diagonal M P x) (diagonal M P y) n := by
  intro r d hr hd
  have u := tll hr (a.width n)
  have v := tll hd (a.width n)
  exact (a.fixed hx _ _ _ u v).symm.trans
    ((a.known n _ _ hx hy e _ _ u v).trans (a.fixed hy _ _ _ u v))

theorem cls1_eq {x y : M.obj} (hy : M.mem y (grid M)) :
    cls1 M x = cls1 M y ↔ E1 M x y := by
  constructor
  · intro e
    have t := (cls1_spec M y y).mpr ⟨hy,0,fun _ _ => rfl⟩
    rw [← e] at t
    exact ((cls1_spec _ _ _).mp t).2
  · rintro ⟨n,h⟩
    apply M.ext
    intro z
    rw [cls1_spec,cls1_spec]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨m,g⟩
      exact ⟨plus n m,fun i hi => (h i (ll (leP _ _) hi)).symm.trans (g i (ll (leQ _ _) hi))⟩
    · rintro ⟨m,g⟩
      exact ⟨plus n m,fun i hi => (h i (ll (leP _ _) hi)).trans (g i (ll (leQ _ _) hi))⟩

def Reduction1 (M : Model.{u}) (F : M.obj) :=
  GraphOn M F (grid M) (grid M) ∧ ContinuousOnGrid M F ∧
    ∀ x y, M.mem x (grid M) → M.mem y (grid M) →
      (E1 M (read M F x) (read M F y) ↔ E1 M x y)

theorem lift_reduction {B I U f : M.obj} (i : Bijection M I (X1 M) B)
    (g : LiftData M I U D f) (a : Singletons M D P m) :
    ∃ F, Reduction1 M F ∧ ∀ x, M.mem x (grid M) → M.mem (cls1 M (read M F x)) B := by
  obtain ⟨t,h,eq,c⟩ := g
  have into (x) (hx : M.mem x (grid M)) : M.mem (diagonal M P x) U :=
    t.2.2 _ (diagonal_grid _ _ _) fun n => a.secure n x hx _ (diagonal_grid _ _ _) (a.fixed hx _)
  have q (x) := (X1_spec M _).mpr ⟨_,diagonal_grid M P x,rfl⟩
  obtain ⟨F,gf,e⟩ := make_graph ((V.const f).rd (diagonalV P (V.root M)))
    (fun x hx => h.2 _ (into _ hx))
  have z (x) (hx : M.mem x (grid M)) :
      cls1 M (read M F x) = read M I (cls1 M (diagonal M P x)) := by
    rw [e _ hx,eq _ (into _ hx)]
  refine ⟨F,⟨gf,?_,?_⟩,?_⟩
  · intro x hx n
    obtain ⟨b,r⟩ := c _ (into _ hx) n
    refine ⟨b,?_⟩
    intro y hy p
    rw [e _ hx,e _ hy]
    exact r _ (into _ hy) (a.square hx hy p)
  · intro x y hx hy
    have j : read M I (cls1 M (diagonal M P x)) = read M I (cls1 M (diagonal M P y)) ↔
        cls1 M (diagonal M P x) = cls1 M (diagonal M P y) :=
      ⟨bij_inj i (q x) (q y),congrArg (read M I)⟩
    rw [← cls1_eq (gf.2 _ hy),z _ hx,z _ hy,j,cls1_eq (diagonal_grid M P y)]
    exact exists_congr fun n => forall_congr' fun r => imp_congr_right fun _ => a.row_iff hx hy r
  · intro x hx
    rw [z _ hx]
    exact (bij_val i (q x)).1

end IU641.FO
