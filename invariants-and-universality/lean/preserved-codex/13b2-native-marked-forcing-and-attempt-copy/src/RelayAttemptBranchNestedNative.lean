import RelayAttemptBranchOrderNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem actual_attempt_branch_nested {O E J π Q R μ s : M.obj}
    (r : ∀ X, M.mem X R → ActualAttemptNode M M.omega M.empty O E J π Q X)
    (m : ∀ X Y, M.mem X R → M.mem Y R → (M.atPair μ X Y ↔ ActualAttemptExtends M X Y))
    (sm : M.Map s M.omega R) (b : ∀ n, M.mem n M.omega →
      M.atPair μ (M.app s (M.succ n)) (M.app s n)) :
    ∀ j, M.mem j M.omega → ∀ i, M.mem i j →
      ActualAttemptExtends M (M.app s j) (M.app s i) := by
  have rel : ∀ j, M.mem j M.omega → ∀ i, M.mem i j →
      ∀ X Y, M.atPair s j X → M.atPair s i Y → M.atPair μ X Y := by
    refine M.induct (push s (M.env μ)) (fun q =>
      ∀ i, M.mem i (q 0) → ∀ X Y, M.atPair (q 1) (q 0) X →
        M.atPair (q 1) i Y → M.atPair (q 2) X Y) (by sets16410) ?_ ?_
    · intro i i0
      exact False.elim ((M.laws.empty_spec i) i0)
    · intro k kw ih i ik X Y x y
      change M.mem i (M.succ k) at ik
      have lw := M.laws.infinity.1.2 _ kw
      have yr := (pair_domain sm y).2
      have xr := (pair_domain sm x).2
      have kr := (sm.2 _ kw).1
      have step : M.atPair μ X (M.app s k) := (map_at sm x) ▸ b k kw
      rcases (M.mem_succ _ _).mp ik with lt|rk
      · have prev := ih i lt _ _ (sm.2 _ kw).2 y
        exact (m _ _ xr yr).mpr (actual_attempt_extension_transitive M.omega_ord
          (r _ yr) (r _ kr) (r _ xr) ((m _ _ kr yr).mp prev) ((m _ _ xr kr).mp step))
      · subst i
        exact (map_at sm y) ▸ step
  intro j jw i ij
  have iw := M.omega_ord.1 _ jw _ ij
  exact (m _ _ (sm.2 _ jw).1 (sm.2 _ iw).1).mp (rel _ jw _ ij _ _ (sm.2 _ jw).2 (sm.2 _ iw).2)

end IU13B2.Dyadic.InternalTree.Loom
