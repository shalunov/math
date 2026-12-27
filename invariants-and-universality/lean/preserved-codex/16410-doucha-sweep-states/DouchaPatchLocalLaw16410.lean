import DouchaTapeRevalidation16410

/-! Preserve the original local balance laws and word tags through one
fixed right patch (left uses the checked inverse instance). -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 38000000
set_option maxRecDepth 12000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric
variable {M : ZFCModel.{0}}

theorem patch_tagged_factor_word {L R U : GroupCode M}
    {f g n i a w p w' p' tags : M.obj}
    (IL : LiteralInclusion L U f) (IR : LiteralInclusion R U g)
    (aL : M.mem a L.carrier) (aR : M.mem a R.carrier)
    (W : TaggedFactorWord M L.carrier R.carrier U.carrier n w tags)
    (P : RightWordPatch M U n i a w p w' p') :
    TaggedFactorWord M L.carrier R.carrier U.carrier n w' tags :=
  ⟨P.word,W.tagsMap,fun t tn => (W.factor t tn).imp
    (fun e => ⟨e.1,(patch_word_membership IL aL W.words P tn).mpr e.2⟩)
    (fun e => ⟨e.1,(patch_word_membership IR aR W.words P tn).mpr e.2⟩)⟩

theorem patch_original_zero_base {B U : GroupCode M}
    {f n i a w p w' p' flags : M.obj}
    (I : LiteralInclusion B U f) (aB : M.mem a B.carrier)
    (W : M.Map w n U.carrier) (P : RightWordPatch M U n i a w p w' p')
    (old : ∀ t, M.mem t n → (M.app flags t = M.empty ↔ M.mem (M.app w t) B.carrier)) :
    ∀ t, M.mem t n → (M.app flags t = M.empty ↔ M.mem (M.app w' t) B.carrier) :=
  fun t tn => (old t tn).trans (patch_word_membership I aB W P tn).symm

/-- Geometry, path tables, component balance and neighboring labels
are the very same inputs. The only claims depending on word values
are re-proved by subgroup membership preservation/reflection. -/
theorem patch_eval_local_law {B L R U : GroupCode M}
    {f g h n i a w p w' p' flags N space parent depth paths lo hi val : M.obj}
    (IB : LiteralInclusion B U f) (IL : LiteralInclusion L U g) (IR : LiteralInclusion R U h)
    (aB : M.mem a B.carrier) (aL : M.mem a L.carrier) (aR : M.mem a R.carrier)
    (hn : M.mem n M.omega) (W : M.Map w n U.carrier)
    (T : InternalEvalTreeCode M U B.carrier n p N space parent depth paths lo hi val)
    (P : RightWordPatch M U n i a w p w' p')
    (old : EvalLocalLaw M B.carrier L.carrier R.carrier n w flags N depth paths lo hi) :
    EvalLocalLaw M B.carrier L.carrier R.carrier n w' flags N depth paths lo hi := by
  refine ⟨old.geometry,?_,?_,old.components,old.neighbors⟩
  · intro t tn ne
    have F := old.endpoints t tn ne
    have loN := collapse_cut_below hn (T.hiMap.2 _ tn).1 (T.nonempty_nonroot _ tn ne)
    refine ⟨fun old' => F.1 ((patch_word_membership IB aB W P loN).mp old'),?_⟩
    intro j hj alt
    have jN := insertion_predecessor_row hn (hj ▸ (T.hiMap.2 _ tn).1)
    exact F.2 j hj ((patch_word_membership IB aB W P jN).mp alt)
  · intro t tn
    exact (old.factor t tn).imp
      (fun arm j r => (patch_word_membership IL aL W P (insertion_residue_row hn T tn r)).mpr (arm j r))
      (fun arm j r => (patch_word_membership IR aR W P (insertion_residue_row hn T tn r)).mpr (arm j r))

end IU16410.DouchaMixed

