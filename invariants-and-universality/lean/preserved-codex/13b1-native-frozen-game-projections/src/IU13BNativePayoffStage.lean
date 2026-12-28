import IU13BLOutcomes
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel

namespace IU13B.ModelBT.Wadge.Projective
universe u
variable {M : ZFCModel.{u}} {e u v a b f e' u' v' a' b' f' n : M.obj}

/-- The original game Stage is an actual finite-cylinder test on the
five binary tapes and the first n+1 values of its Baire enumeration.
No agreement is assumed beyond the stage's printed read boundary. -/
theorem native_stage_prefix (hn : M.mem n M.omega)
    (fm : M.Map f M.omega M.omega) (f'm : M.Map f' M.omega M.omega)
    (es : same M n e e') (us : same M n u u') (vs : same M n v v')
    (as' : same M n a a') (bs : same M n b b')
    (fs : ∀ i, M.mem i (M.succ n) → M.app f i = M.app f' i) :
    Stage M e u v a b f n ↔ Stage M e' u' v' a' b' f' n := by
  have step {f f' : M.obj} (fm : M.Map f M.omega M.omega) (f'm : M.Map f' M.omega M.omega)
      (fs : ∀ i, M.mem i (M.succ n) → M.app f i = M.app f' i)
      (i z : M.obj) (hi : M.mem i (M.succ n)) :
      M.atPair f i z ↔ M.atPair f' i z := by
    have iw := M.omega_ord.1 _ (M.laws.infinity.1.2 _ hn) _ hi
    constructor
    · intro p
      exact ((fs i hi).symm.trans (map_at fm p)) ▸ (f'm.2 _ iw).2
    · intro p
      exact ((fs i hi).trans (map_at f'm p)) ▸ (fm.2 _ iw).2
  have fw i z (hi : M.mem i n) := step fm f'm fs i z ((M.mem_succ _ _).mpr (.inl hi))
  have ftop z := step fm f'm fs n z ((M.mem_succ _ _).mpr (.inr rfl))
  unfold Stage
  apply and_congr (exists_congr fun z => and_congr (ftop z) Iff.rfl)
  apply and_congr
  · apply forall_congr'; intro i
    apply forall_congr'; intro j
    apply forall_congr'; intro s
    apply forall_congr'; intro t
    apply imp_congr_right; intro hi
    apply imp_congr_right; intro hj
    exact imp_congr (fw _ _ hi) (imp_congr (fw _ _ hj) Iff.rfl)
  apply and_congr
  · apply forall_congr'; intro i
    apply forall_congr'; intro z
    apply imp_congr_right; intro hi
    apply imp_congr_right; intro hz
    exact imp_congr (fw _ _ hi) (and_congr (es _ hz)
      (and_congr (iff_congr (as' _ hi) (us _ hz)) (iff_congr (bs _ hi) (vs _ hz))))
  apply forall_congr'; intro z
  apply imp_congr_right; intro hz
  exact imp_congr (es _ hz) (exists_congr fun i => and_congr_right (fw _ _))

end IU13B.ModelBT.Wadge.Projective
