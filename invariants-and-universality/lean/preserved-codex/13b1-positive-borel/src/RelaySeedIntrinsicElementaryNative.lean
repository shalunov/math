import RelaySeedLosElementaryNative

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem intrinsic_seed_transitive_elementary {D F H A : M.obj}
    (uf : SeedUltra M D F) (complete : SeedOmegaIntersection M D F)
    (stock : ∀ f, M.mem f H ↔ M.Map f D A) (tr : M.isTrans A) (a0 : ∃ a, M.mem a A) :
    ∃ T q j, M.Map q H T ∧ M.Onto q H T ∧ M.isTrans T ∧ Elementary M A T j ∧
      (∀ f a, M.mem a A → SeedConstant M D A f a → M.app j a = M.app q f) ∧
      ∀ f g, M.mem f H → M.mem g H →
        (M.app q f = M.app q g ↔ modSeed M D F f g true) ∧
        (M.mem (M.app q f) (M.app q g) ↔ modSeed M D F f g false) := by
  obtain ⟨T,q,qm,qo,tt,read⟩ := intrinsic_bounded_seed_transitive uf complete stock tr a0
  obtain ⟨j,jj,val⟩ := intrinsic_seed_diagonal_elementary uf a0 stock qm qo (by
    intro f g c fh gh
    cases c
    · exact (read _ _ fh gh).2
    · exact (read _ _ fh gh).1)
  exact ⟨T,q,j,qm,qo,tt,jj,val,read⟩

end IU13B2.Dyadic.InternalTree.Loom
