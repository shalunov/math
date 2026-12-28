import IU13BNativeMSFrozenRejectingTree

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom
open IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Skipped
variable {M : ZFCModel.{0}}

theorem original_numeric_rejects_iff_actual_word_branch
    {F π i q q₀ S T A I z B D L K x a Q : M.obj}
    (grid : Grid M π) (iw : M.mem i M.omega) (pair : Pairing M q)
    (word : words M F) (book : Codebook M A I z B D) (root : M.mem x A)
    (ar : real M a)
    (numeric : ∀ r b, real M r → M.Map b M.omega M.omega →
      (NumericFrozenTest M q₀ S false r b ↔ FrozenTest M A I z B D L K x false r b))
    (table : ∀ n u s, M.mem n M.omega → M.sub u n → M.Map s n M.omega →
      (M.atPair T (M.ordered n u) s ↔
        NORPrefix M M.omega A L K I z B D n u s ∧ SignedPrefix M I z x s false))
    (qwords : PassingWords M F π i q T M.omega M.empty a M.empty M.empty Q) :
    NumericRejects M π i q₀ S a ↔ PassBranch M Q := by
  refine Iff.trans ?_ (original_frozen_rejects_iff_actual_word_branch
    grid iw pair word book root ar table qwords)
  refine exists_congr (fun w => exists_congr (fun b => exists_congr (fun r =>
    and_congr_right (fun _ => and_congr_right (fun bm => and_congr_right (fun put => ?_))))))
  exact numeric _ _ ((M.laws.power_spec _ _).mpr (fun j h => ((put j).mp h).1)) bm

end IU13B1.NativeProjection
