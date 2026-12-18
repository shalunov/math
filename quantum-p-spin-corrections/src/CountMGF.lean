module

public import Paper3.Product
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic
@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FiniteOrderHelper.JumpVariance
open Paper3
noncomputable def J (w : Loop) : ℝ := ((2*w.2.1 : ℕ) : ℝ)
noncomputable def μ (β Γ : ℝ) : Measure Loop :=
  ENNReal.ofReal ((Real.cosh (β*Γ))⁻¹) • bare β Γ

theorem J_meas : Measurable J := by
  exact (measurable_of_countable (fun k : ℕ => ((2*k : ℕ) : ℝ))).comp measurable_snd.fst

theorem free_prob {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) : IsProbabilityMeasure (μ β Γ) := by
  constructor
  unfold μ
  rw [Measure.smul_apply,bare_mass hβ hΓ,smul_eq_mul,←ENNReal.ofReal_mul (by positivity)]
  simp [(Real.cosh_pos _).ne']

theorem raw_count_mgf {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (v : ℝ) :
    mgf J (bare β Γ) v = Real.cosh ((β*Γ)*Real.exp v) := by
  have hw := (even_exp (β*Γ*Real.exp v)).summable
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (v*J x))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (J_meas.const_mul v))
  have calcL : (∫⁻ x, ENNReal.ofReal (Real.exp (v*J x)) ∂bare β Γ) =
      ENNReal.ofReal (Real.cosh ((β*Γ)*Real.exp v)) := by
    unfold bare
    rw [lintegral_sum_measure, ← (even_exp (β*Γ*Real.exp v)).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (by intro k; positivity) hw]
    apply tsum_congr
    intro k
    rw [lintegral_smul_measure,lintegral_add_measure,lintegral_map hm (encode_meas _ _),
      lintegral_map hm (encode_meas _ _)]
    simp only [J,encode,lintegral_const,cube_mass hβ,smul_eq_mul]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [mul_comm v,Real.exp_nat_mul,mul_pow,mul_pow]
    ring
  unfold mgf
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (Real.continuous_exp.measurable.comp (J_meas.const_mul v)).aestronglyMeasurable,calcL,
      ENNReal.toReal_ofReal (Real.cosh_pos _).le]

theorem count_mgf {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (v : ℝ) :
    mgf J (μ β Γ) v = Real.cosh ((β*Γ)*Real.exp v) / Real.cosh (β*Γ) := by
  unfold μ
  rw [mgf_smul_measure,raw_count_mgf hβ hΓ,ENNReal.toReal_ofReal (by positivity)]
  ring
end FiniteOrderHelper.JumpVariance
#print axioms FiniteOrderHelper.JumpVariance.count_mgf
