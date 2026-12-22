module
public import WeightedAngularFlux15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace EAC.ResultI.Weighted15

/-- Geometric shell measures before any common density has been chosen. The
entries in order are E,C-positive,C-negative,F,U-positive,U-negative. -/
theorem shell_measure_zero (σ:Fin 6→Measure ℝ) [∀i,IsFiniteMeasure (σ i)] (β e:ℝ) (bp:0<β)
    (support:∀i,σ i (Ioi 0)=0) (flat:σ 4 (Iio e)=0)
    (pos:∀(q:ℚ) (s:Set ℝ),MeasurableSet s→0≤
      (q:ℝ)^2*(σ 0).real s+2*q*((σ 1).real s-(σ 2).real s)+(σ 3).real s)
    (st₁:∀g,ShellTest g→angularPair (σ 4) (σ 5) g=
      β*(∫x,g x ∂σ 0)+(∫x,deriv g x ∂σ 0)-angularPair (σ 1) (σ 2) (deriv g))
    (st₂:∀g,ShellTest g→β*angularPair (σ 1) (σ 2) g+angularPair (σ 1) (σ 2) (deriv g)+
      (∫x,g x ∂σ 3)-(∫x,deriv g x ∂σ 3)=0): σ 3=0:=by
  let μ:=Measure.sum σ
  letI : IsFiniteMeasure μ:=inferInstanceAs (IsFiniteMeasure (Measure.sum σ))
  have dom (i):σ i≪μ:=by
    apply Measure.absolutelyContinuous_of_le
    exact Measure.le_sum _ i
  have su:∀ᵐ y ∂μ,y≤0:=by
    apply ae_iff.mpr
    change μ {y:ℝ|¬y≤0}=0
    simp only [not_le]
    change Measure.sum σ (Ioi 0)=0
    rw [Measure.sum_apply _ measurableSet_Ioi];simp [support]
  let E:=angularRN (σ 0) μ
  let C:=fun y=>angularRN (σ 1) μ y-angularRN (σ 2) μ y
  let F:=angularRN (σ 3) μ
  let U:=fun y=>angularRN (σ 4) μ y-angularRN (σ 5) μ y
  have ri i:=angular_rn_integrable (σ i) μ
  apply angular_rn_zero_measure (σ 3) μ (dom 3)
  apply shell_energy_zero bp E C F U (ri 0) ((ri 1).sub (ri 2)) (ri 3) ((ri 4).sub (ri 5)) su
    (angular_rn_psd μ _ _ _ _ (dom 0) (dom 1) (dom 2) (dom 3) pos)
  · filter_upwards [angular_rn_null (σ 4) μ (dom 4) measurableSet_Iio flat] with y hy
    intro ye;dsimp [U];rw [hy ye];exact sub_nonpos.mpr ENNReal.toReal_nonneg
  · intro g tg
    have wp:=(shell_test_products su tg (ri 4)).1
    have wn:=(shell_test_products su tg (ri 5)).1
    exact (angular_test_pair _ _ _ (dom 4) (dom 5) g wp wn).trans ((st₁ g tg).trans
      (angular_flux_integrals μ _ _ _ _ (dom 0) (dom 1) (dom 2) (dom 3) su β g tg).1.symm)
  · intro g tg
    exact (angular_flux_integrals μ _ _ _ _ (dom 0) (dom 1) (dom 2) (dom 3) su β g tg).2.trans (st₂ g tg)
end EAC.ResultI.Weighted15
end
