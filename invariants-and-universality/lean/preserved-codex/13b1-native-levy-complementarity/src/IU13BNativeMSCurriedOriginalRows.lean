import IU13BNativeMSCandidateBankRows

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode
open IU13B1.Large
variable {M : ZFCModel.{0}}

theorem actual_curry_same_original_rows
    {I P K H Y N CY CN : M.obj}
    (prod : M.Product I M.omega P) (keys : M.Product M.omega (M.power M.omega) K)
    (hm : M.Map H M.omega M.omega)
    (shape : ∀ x, M.mem x I → ∃ z a, x = M.ordered z a)
    (ym : M.Map Y K CY) (nm : M.Map N K CN) :
    ∃ J F VY VN FY FN, M.Map F I J ∧ M.Map FY I VY ∧ M.Map FN I VN ∧
      (∀ x, M.mem x I → M.Map (M.app F x) M.omega K) ∧
      (∀ x, M.mem x I → M.Map (M.app FY x) M.omega CY) ∧
      (∀ x, M.mem x I → M.Map (M.app FN x) M.omega CN) ∧
      (∀ x j, M.mem x I → M.mem j M.omega →
        M.app (M.app FY x) j = M.app Y (M.app (M.app F x) j) ∧
        M.app (M.app FN x) j = M.app N (M.app (M.app F x) j)) ∧
      ∀ z a j, M.mem (M.ordered z a) I → M.mem j M.omega →
        ∃ u, ExactBitPrefix M (M.app H j) a u ∧
          M.app (M.app F (M.ordered z a)) j = M.ordered j u := by
  obtain ⟨G,gm,gRead⟩ := actual_candidate_prefix_key_map prod keys hm shape
  obtain ⟨Y',ym',yRead⟩ := internal_map_compose gm ym
  obtain ⟨N',nm',nRead⟩ := internal_map_compose gm nm
  obtain ⟨J,F,fm,fRead⟩ := actual_model_curry prod gm
  obtain ⟨VY,FY,fym,fyRead⟩ := actual_model_curry prod ym'
  obtain ⟨VN,FN,fnm,fnRead⟩ := actual_model_curry prod nm'
  refine ⟨J,F,VY,VN,FY,FN,fm,fym,fnm,(fun x h => (fRead x h).1),
    (fun x h => (fyRead x h).1),(fun x h => (fnRead x h).1),?_,?_⟩
  · intro x j h w
    have xp := (prod _).mpr ⟨x,j,h,w,rfl⟩
    exact ⟨((fyRead x h).2 j w).trans ((yRead _ xp).trans
      (congrArg (M.app Y) ((fRead x h).2 j w).symm)),
      ((fnRead x h).2 j w).trans ((nRead _ xp).trans
      (congrArg (M.app N) ((fRead x h).2 j w).symm))⟩
  · intro z a j h w
    obtain ⟨u,p,e⟩ := gRead _ _ _ h w
    exact ⟨u,p,((fRead _ h).2 _ w).trans e⟩

end IU13B1.NativeProjection
