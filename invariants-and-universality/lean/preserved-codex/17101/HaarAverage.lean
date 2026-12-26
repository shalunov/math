import HostCategory
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

open MeasureTheory InnerProductSpace

namespace IU17101

/-- The Haar average of the rank-one operators on the orbit of a vector is compact,
symmetric and equivariant. Its null space is orthogonal to the original vector. -/
theorem haar_average (G : MG) [CompactSpace G] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ρ : G →* (E →L[ℝ] E))
    (hiso : ∀ g y, ‖ρ g y‖ = ‖y‖) (hc : ∀ y, Continuous fun g => ρ g y) (v : E) :
    ∃ T : E →L[ℝ] E, IsCompactOperator T ∧ T.IsSymmetric ∧
      (∀ g y, T (ρ g y) = ρ g (T y)) ∧ ∀ y, T y = 0 → inner ℝ v y = 0 := by
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let R (g : G) : E →L[ℝ] E := rankOne ℝ (ρ g v) (ρ g v)
  have hR : Continuous R :=
    ((rankOne ℝ : E →L[ℝ] E →L[ℝ] E →L[ℝ] E).continuous.comp (hc v)).clm_apply (hc v)
  have hRi : Integrable R μ := hR.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hyi (y : E) : Integrable (fun g => R g y) μ :=
    (hR.clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let T : E →L[ℝ] E := ∫ g, R g ∂μ
  have hTy (y : E) : T y = ∫ g, R g y ∂μ := ContinuousLinearMap.integral_apply hRi y
  have hin (x y : E) : inner ℝ x (T y) = ∫ g, inner ℝ x (R g y) ∂μ := by
    rw [hTy]
    exact ((innerSL ℝ x).integral_comp_comm (hyi y)).symm
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · let S := compactOperator (RingHom.id ℝ) E E
    have hs : IsClosed (S : Set (E →L[ℝ] E)) :=
      isClosed_setOfPred_isCompactOperator (σ₁₂ := RingHom.id ℝ) (M₁ := E) (M₂ := E)
    let _ : CompleteSpace S := hs.completeSpace_coe
    have hcompact (g : G) : R g ∈ S :=
      (isCompactOperator_of_locallyCompactSpace_rng
        (ContinuousLinearMap.toSpanSingleton ℝ (ρ g v))).comp_clm (innerSL ℝ (ρ g v))
    let U (g : G) : S := ⟨R g, hcompact g⟩
    have hu : Continuous U := hR.subtype_mk _
    have hui : Integrable U μ := hu.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have heq : T = S.subtypeL (∫ g, U g ∂μ) := by
      exact ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) S.subtypeL hui
    change T ∈ S
    rw [heq]
    exact (∫ g, U g ∂μ).property
  · intro x y
    change inner ℝ (T x) y = inner ℝ x (T y)
    rw [real_inner_comm, hin, hin]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun g =>
      (real_inner_comm _ _).trans (isSymmetric_rankOne_self (𝕜 := ℝ) (ρ g v) x y)
  · intro g y
    rw [hTy, hTy, ← (ρ g).integral_comp_comm (hyi y),
      ← integral_mul_left_eq_self (fun z => R z (ρ g y)) g]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun a => ?_
    have hinner (u w : E) : inner ℝ (ρ g u) (ρ g w) = inner ℝ u w :=
      (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) (ρ g)).mp (hiso g) u w
    simp only [R, rankOne_apply, map_mul, mul_apply_eq_comp, hinner, map_smul]
  · intro y hy
    have hzero : (∫ g, (inner ℝ (ρ g v) y) ^ 2 ∂μ) = 0 := by
      have hz := (hin y y).symm
      rw [hy, inner_zero_right] at hz
      refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)) hz
      simp only [R, rankOne_apply, inner_smul_right, real_inner_comm (ρ g v) y, sq]
    have hfun : Continuous (fun g => (inner ℝ (ρ g v) y) ^ 2) :=
      ((hc v).inner continuous_const).pow 2
    have hae := (integral_eq_zero_iff_of_nonneg (fun g => sq_nonneg _)
      (hfun.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hzero
    have hident := congrFun (Measure.eq_of_ae_eq hae hfun continuous_zero) (1 : G)
    simpa using hident

end IU17101
