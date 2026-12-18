module

public import Paper3.LapLimit
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {m : Measure Loop} [IsFiniteMeasure m] {r : ℝ}
def unitLaw (m : Measure Loop) := ENNReal.ofReal (m.real Set.univ)⁻¹ • m

theorem unit_prob (hm : 0 < m.real Set.univ) : IsProbabilityMeasure (unitLaw m) := by
  constructor
  rw [unitLaw,Measure.smul_apply,smul_eq_mul]
  conv_lhs => rhs; rw [← ENNReal.ofReal_toReal (measure_ne_top m Set.univ)]
  rw [← Measure.real_def,← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hm.ne',
    ENNReal.ofReal_one]

omit [IsFiniteMeasure m] in
theorem unit_avg (m : Measure Loop) (f : Loop → ℝ) :
    (∫ x, f x ∂unitLaw m) = avg m f := by
  rw [unitLaw,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul,avg,div_eq_mul_inv,mul_comm]

omit [IsFiniteMeasure m] in
theorem unit_int (hm : 0 < m.real Set.univ) (f : Loop → ℝ) :
    Integrable f (unitLaw m) ↔ Integrable f m :=
  integrable_smul_measure (ENNReal.ofReal_pos.mpr (inv_pos.mpr hm)).ne' ENNReal.ofReal_ne_top

theorem unit_ball (hm : 0 < m.real Set.univ) (r : ℝ) (n : ℕ) :
    blBall (unitLaw m) code r n = blBall m code r n := by
  have := unit_prob hm
  have he (f : Loop → ℝ) : avg (unitLaw m) f = avg m f := by
    rw [avg,probReal_univ,div_one,unit_avg]
  simp only [blBall,he]

theorem unit_pi (hm : 0 < m.real Set.univ) (n : ℕ) :
    law (unitLaw m) n = (ENNReal.ofReal (m.real Set.univ)⁻¹)^n • law m n := by
  have := unit_prob hm
  apply Measure.pi_eq
  intro s _
  simp only [law,Measure.smul_apply,smul_eq_mul,Measure.pi_pi,unitLaw,
    prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

theorem bare_moment (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (p : ℕ) (E : Set (Paths n)) :
    (∫ g, piece β Γ g E ∂disorder n p) = integralZ (bare β Γ) p β E := by
  have := bare_fin hβ hΓ
  refine (annealed_restricted ((law (bare β Γ) n).restrict E) p hβ).trans ?_
  apply integral_congr_ae
  filter_upwards with w
  rw [weight,cov_overlap]
  congr 1
  ring

theorem normalized_moment (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (p : ℕ) (r : ℝ) (n : ℕ) :
    (∫ g, piece β Γ g (blBall (bare β Γ) code r n) ∂disorder n p) =
    Real.cosh (β*Γ)^n * region (unitLaw (bare β Γ)) p β r n := by
  have := bare_fin hβ hΓ
  rw [bare_moment hβ hΓ,region,unit_ball (bare_pos hβ hΓ),integralZ,integralZ,unit_pi (bare_pos hβ hΓ),
    Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_pow,bare_real hβ hΓ,
    ENNReal.toReal_ofReal (inv_pos.mpr (Real.cosh_pos _)).le,smul_eq_mul,inv_pow,
    mul_inv_cancel_left₀ (pow_ne_zero _ (Real.cosh_pos _).ne')]
end Paper3.Lap
