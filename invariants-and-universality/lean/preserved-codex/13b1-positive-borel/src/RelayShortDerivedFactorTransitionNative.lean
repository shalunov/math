import RelayShortPositionTransferNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

theorem actual_derived_seed_pull_measure {κ H Y j U V P s t F F' : M.obj}
    (h : Inaccessible M κ) (v : levels M κ H)
    (el : Elementary M (M.app H κ) Y j) (ty : M.isTrans Y)
    (ux : M.mem U (M.app H κ)) (vx : M.mem V (M.app H κ)) (px : M.mem P (M.app H κ))
    (pm : M.Map P V U) (tt : M.mem t (M.app j V))
    (ts : M.app (M.app j P) t = s)
    (F₀ : SeedSection M j U s F) (F₁ : SeedSection M j V t F') :
    SeedPullMeasure M U V F F' P := by
  have tx := v.trans h.1.1 (at_top _ _)
  have pm' := elementary_literal_map_image el tx ty vx ux px pm
  intro B B' bb pre
  have bX := rank_subset_mem v ux bb
  have sub' : M.sub B' V := fun x xb => ((pre _).mp xb).1
  have bX' := rank_subset_mem v vx sub'
  have src x : M.mem x B' ↔ M.mem x V ∧ ∃ a, M.atPair P x a ∧ M.mem a B :=
    (pre _).trans (and_congr_right fun xv =>
      ⟨fun h => ⟨_,(pm.2 _ xv).2,h⟩,fun ⟨a,xa,ab⟩ => Eq.mp (congrArg (fun y => M.mem y B) (map_at pm xa).symm) ab⟩)
  have moved := original_copied_full_tuple_test el tx ty vx px bX bX' src
  have iff : M.mem t (M.app j B') ↔ M.mem s (M.app j B) :=
    (moved _).trans ⟨fun ⟨_,a,ta,ab⟩ => (ts.symm.trans (map_at pm' ta)).symm ▸ ab,
      fun sb => ⟨tt,_,(pm'.2 _ tt).2,ts.symm ▸ sb⟩⟩
  exact (F₀ B).trans ((and_iff_right bb).trans
    (iff.symm.trans ((and_iff_right sub').symm.trans (F₁ B').symm)))

theorem actual_short_derived_elementary_transition {κ H Y j U V P s t F F' A H₀ H₁ T T' q q' : M.obj}
    (h : Inaccessible M κ) (v : levels M κ H)
    (el : Elementary M (M.app H κ) Y j) (ty : M.isTrans Y)
    (ux : M.mem U (M.app H κ)) (vx : M.mem V (M.app H κ)) (px : M.mem P (M.app H κ))
    (pm : M.Map P V U) (tt : M.mem t (M.app j V)) (ts : M.app (M.app j P) t = s)
    (sf : SeedSection M j U s F) (tf : SeedSection M j V t F')
    (uf : SeedUltra M U F) (uf' : SeedUltra M V F') (a0 : ∃ a, M.mem a A)
    (I : ExactSeedQuotient M U F A H₀ T q) (I' : ExactSeedQuotient M V F' A H₁ T' q') :
    ∃ k, Elementary M T T' k ∧
      ∀ f g, M.mem f H₀ → M.mem g H₁ → SeedPullFunc M P f g →
        M.app k (M.app q f) = M.app q' g := by
  exact intrinsic_seed_factor_elementary I I' uf uf' a0 pm
    (actual_derived_seed_pull_measure h v el ty ux vx px pm tt ts sf tf)

end IU13B2.Dyadic.InternalTree.Loom.RankSets
