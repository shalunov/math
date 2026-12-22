module
public import ECCountAngleDensity16
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Function ENNReal
namespace EAC.ResultI.Weighted15
variable {m:ℕ}
abbrev Axes (m:ℕ):=Fin m×Bool
def mixedAxis (e:Axes m)(k:ℂ)(χ:ℂ→Vec m)(G:ℂ→ℂ)(z:ℂ):ℂ:=anglePair e.1 (axisPhase e.2) k (χ z) (G z)
def jacVal (F:ℂ→ℂ)(z:ℂ):ℝ≥0∞:=ENNReal.ofReal |(fderiv ℝ F z).det|
theorem angle_integral {I:Type}[Countable I](χ:I→ℂ→Vec m)(G:I→ℂ→ℂ)(Ω s:I→Set ℂ)
    (op:∀i,IsOpen (Ω i))(ms:∀i,MeasurableSet (s i))(sub:∀i,s i⊆Ω i)
    (L:I→ℂ→Vec m→L[ℝ]ℝ)(K:ℝ)(Kp:0≤K)(bnd:∀i,∀z∈s i,‖L i z‖≤K)
    (k:ℂ)(sg:∀i,∀z∈s i,DifferentiableAt ℂ (G i) z)(sc:∀i,∀z∈s i,DifferentiableAt ℝ (χ i) z)
    (nz:∀i,∀z∈s i,k*G i z∈Complex.slitPlane)
    (sm:∀e:Axes m,∀i,ContDiffOn ℝ 1 (mixedAxis e k (χ i) (G i)) (Ω i)):
    (∑'i,∫⁻z in s i,ENNReal.ofReal (angleDensity (L i z) (χ i) (G i) z))≤
    ENNReal.ofReal K * ∑e:Axes m,∑'i,∫⁻z in s i,jacVal (mixedAxis e k (χ i) (G i)) z:=by
  classical
  let J:=fun e i=>jacVal (mixedAxis e k (χ i) (G i))
  have mj(e i):AEMeasurable (J e i) (volume.restrict (s i)):=by
    apply ContinuousOn.aemeasurable _ (ms i)
    apply ContinuousOn.mono _ (sub i)
    exact ENNReal.continuous_ofReal.comp_continuousOn (continuous_abs.comp_continuousOn
      (ContinuousLinearMap.continuous_det.comp_continuousOn ((sm e i).continuousOn_fderiv_of_isOpen (op i) le_rfl)))
  rw [←Summable.tsum_finsetSum (fun _ _=>ENNReal.summable),←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum;intro i
  change _≤ENNReal.ofReal K*∑e:Axes m,∫⁻z in s i,J e i z
  rw [←lintegral_finsetSum' _ (fun e _=>mj e i),←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' (ms i);intro z hz
  let j:=fun e:Axes m=>|(fderiv ℝ (mixedAxis e k (χ i) (G i)) z).det|
  have h:angleDensity (L i z) (χ i) (G i) z ≤ K * ∑e:Axes m,j e:=by
    apply (angle_density_bound (L i z) (sc i z hz) (sg i z hz) (nz i z hz)).trans
    rw [Fintype.sum_prod_type];exact mul_le_mul_of_nonneg_right (bnd i z hz) (Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _)))
  have v:=ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul Kp,ENNReal.ofReal_sum_of_nonneg (fun e _=>abs_nonneg _)] at v
  exact v
end EAC.ResultI.Weighted15
end
