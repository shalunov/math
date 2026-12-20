module

public import SKFockResolveBound
public import SKFockOperatorGate
public import Mathlib.Analysis.Normed.Algebra.Spectrum

@[expose] public section

namespace SKFock

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Actual two-sided bounded inverse with range equal to the partial operator's domain. -/
structure CompactRealResolvent (A : E →ₗ.[ℝ] E) where
  R : ℝ
  R_pos : 0 < R
  inverse : E →L[ℝ] E
  intoDomain : E → A.domain
  inverse_coe : ∀ x, (intoDomain x : E) = inverse x
  right_inverse : ∀ x, A (intoDomain x) + R • (intoDomain x : E) = x
  left_inverse : ∀ y : A.domain, inverse (A y + R • (y : E)) = (y : E)
  compact : IsCompactOperator inverse

theorem CompactRealResolvent.injective {A : E →ₗ.[ℝ] E} (S : CompactRealResolvent A) :
    Function.Injective S.inverse := by
  intro u v h
  have he : S.intoDomain u = S.intoDomain v := Subtype.ext (by simpa only [S.inverse_coe] using h)
  rw [← S.right_inverse u, ← S.right_inverse v, he]

theorem CompactRealResolvent.symmetric {A : E →ₗ.[ℝ] E}
    (S : CompactRealResolvent A) (hA : A.IsFormalAdjoint A) :
    S.inverse.toLinearMap.IsSymmetric :=
  inverse_real_shift_symmetric A hA S.R S.inverse S.intoDomain S.inverse_coe S.right_inverse

theorem CompactRealResolvent.original_mode {A : E →ₗ.[ℝ] E} (S : CompactRealResolvent A)
    (μ : ℝ) (hμ : μ ≠ 0) (u : E) (hu : S.inverse u = μ • u) :
    ∃ y : A.domain, (y : E) = u ∧ A y = (μ⁻¹ - S.R) • u :=
  inverse_mode_is_original_mode A S.R S.inverse S.intoDomain S.inverse_coe S.right_inverse
    μ hμ u hu

theorem CompactRealResolvent.complete_nonzero_modes [CompleteSpace E] {A : E →ₗ.[ℝ] E}
    (S : CompactRealResolvent A) (hA : A.IsFormalAdjoint A) :
    (⨆ μ : {μ : ℝ // μ ≠ 0}, Module.End.eigenspace S.inverse.toLinearMap (μ : ℝ))ᗮ = ⊥ := by
  classical
  have h0 : Module.End.eigenspace S.inverse.toLinearMap (0 : ℝ) = ⊥ := by
    rw [Module.End.eigenspace_zero, LinearMap.ker_eq_bot]
    exact S.injective
  have he : (⨆ μ : {μ : ℝ // μ ≠ 0}, Module.End.eigenspace S.inverse.toLinearMap (μ : ℝ)) =
      ⨆ μ : ℝ, Module.End.eigenspace S.inverse.toLinearMap μ := by
    apply le_antisymm
    · exact iSup_le fun μ => le_iSup (fun x : ℝ => Module.End.eigenspace S.inverse.toLinearMap x) μ
    · apply iSup_le
      intro μ
      by_cases hμ : μ = 0
      · rw [hμ, h0]
        exact bot_le
      · exact le_iSup (fun x : {μ : ℝ // μ ≠ 0} => Module.End.eigenspace S.inverse.toLinearMap x)
          ⟨μ, hμ⟩
  rw [he]
  exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot S.compact (S.symmetric hA)

variable {L : Type*} [Fintype L] [DecidableEq L]

noncomputable def coupledPlus (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ) (R : ℝ) :
    bathDomain Ω →ₗ[ℝ] Fock L :=
  bathPlus Ω R + perturbation Ω hΩ Γ g

theorem coupledPlus_original (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (R : ℝ) (y : bathDomain Ω) : coupledPlus Ω hΩ Γ g R y =
        coupled Ω hΩ Γ g y + R • (y : Fock L) := by
  change (bathAction Ω y + R • (y : Fock L)) + perturbation Ω hΩ Γ g y =
    (bathAction Ω y + perturbation Ω hΩ Γ g y) + R • (y : Fock L)
  abel

theorem coupledPlus_free_factor (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j) (Γ : ℝ) (g : L → ℝ)
    (R : ℝ) (hR : 0 < R) (x : Fock L) :
    coupledPlus Ω hΩ Γ g R (freeIntoDomain Ω hΩ R hR x) =
      (1 + relativeMap Ω hΩ Γ g R hR) x := by
  simp [coupledPlus, bathPlus_free]

theorem original_compact_resolvent_at_small_shift (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (Γ : ℝ) (g : L → ℝ) (R : ℝ) (hR : 0 < R) (hsmall : relativeSize Ω Γ g R < 1) :
    Nonempty (CompactRealResolvent (coupled Ω hΩ Γ g)) := by
  let T := relativeMap Ω hΩ Γ g R hR
  have hn : ‖T‖ < 1 := lt_of_le_of_lt (relativeMap_norm Ω hΩ Γ g R hR) hsmall
  obtain ⟨U, hU⟩ : IsUnit (1 + T) := by
    simpa only [sub_neg_eq_add] using
      isUnit_one_sub_of_norm_lt_one (x := -T) (by simpa only [norm_neg] using hn)
  let F := freeResolvent Ω hΩ R hR
  let K := F.comp (↑U⁻¹ : Fock L →L[ℝ] Fock L)
  let lift := fun x => freeIntoDomain Ω hΩ R hR ((↑U⁻¹ : Fock L →L[ℝ] Fock L) x)
  have hh₁ (x : Fock L) : (↑U : Fock L →L[ℝ] Fock L) ((↑U⁻¹ : Fock L →L[ℝ] Fock L) x) = x := by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using
      DFunLike.congr_fun (Units.mul_inv U) x
  have hh₂ (x : Fock L) : (↑U⁻¹ : Fock L →L[ℝ] Fock L) ((↑U : Fock L →L[ℝ] Fock L) x) = x := by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using
      DFunLike.congr_fun (Units.inv_mul U) x
  have hAu (x : Fock L) : coupledPlus Ω hΩ Γ g R (lift x) = x := by
    change coupledPlus Ω hΩ Γ g R
      (freeIntoDomain Ω hΩ R hR ((↑U⁻¹ : Fock L →L[ℝ] Fock L) x)) = x
    rw [coupledPlus_free_factor, ← hU]
    exact hh₁ x
  have hleft (y : bathDomain Ω) : K (coupledPlus Ω hΩ Γ g R y) = (y : Fock L) := by
    have hfac : coupledPlus Ω hΩ Γ g R y =
        (↑U : Fock L →L[ℝ] Fock L) (bathPlus Ω R y) := by
      rw [hU, ← coupledPlus_free_factor, free_bathPlus]
    change F ((↑U⁻¹ : Fock L →L[ℝ] Fock L) (coupledPlus Ω hΩ Γ g R y)) = _
    rw [hfac, hh₂, show F = freeResolvent Ω hΩ R hR from rfl, ← freeIntoDomain_coe, free_bathPlus]
  refine ⟨⟨R, hR, K, lift, fun _ => rfl, ?_, ?_,
    (free_resolvent_compact Ω hΩ R hR).comp_clm _⟩⟩
  · intro x
    exact (coupledPlus_original Ω hΩ Γ g R (lift x)).symm.trans (hAu x)
  · intro y
    exact (congrArg K (coupledPlus_original Ω hΩ Γ g R y).symm).trans (hleft y)

theorem original_compact_resolvent (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (Γ : ℝ) (g : L → ℝ) : Nonempty (CompactRealResolvent (coupled Ω hΩ Γ g)) := by
  obtain ⟨R, hR, hsmall⟩ := exists_real_small_shift Ω Γ g
  exact original_compact_resolvent_at_small_shift Ω hΩ Γ g R hR hsmall

theorem original_selfAdjoint (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (Γ : ℝ) (g : L → ℝ) : IsSelfAdjoint (coupled Ω hΩ Γ g) := by
  obtain ⟨S⟩ := original_compact_resolvent Ω hΩ Γ g
  exact selfAdjoint_of_surjective_real_shift _ (bath_domain_dense Ω) (coupled_symmetric Ω hΩ Γ g)
    S.R (fun x => ⟨S.intoDomain x, S.right_inverse x⟩)

end SKFock

#print axioms SKFock.CompactRealResolvent.complete_nonzero_modes
#print axioms SKFock.original_compact_resolvent_at_small_shift
#print axioms SKFock.original_compact_resolvent
#print axioms SKFock.original_selfAdjoint
