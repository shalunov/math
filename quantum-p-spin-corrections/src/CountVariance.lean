module

public import CountMGF
@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
namespace FiniteOrderHelper.JumpVariance
open Paper3
lemma mgf_diff (b x : ℝ) :
    HasDerivAt (fun u => Real.cosh (b*Real.exp u)/Real.cosh b)
     (Real.sinh (b*Real.exp x)*(b*Real.exp x)/Real.cosh b) x :=
  (((Real.hasDerivAt_cosh _).comp x ((Real.hasDerivAt_exp x).const_mul b)).div_const _)

lemma mgf_diff2 (b x : ℝ) :
    HasDerivAt (fun u => Real.sinh (b*Real.exp u)*(b*Real.exp u)/Real.cosh b)
      ((Real.cosh (b*Real.exp x)*(b*Real.exp x)*(b*Real.exp x) +
        Real.sinh (b*Real.exp x)*(b*Real.exp x))/Real.cosh b) x :=
  ((((Real.hasDerivAt_sinh _).comp x ((Real.hasDerivAt_exp x).const_mul b)).mul
      ((Real.hasDerivAt_exp x).const_mul b)).div_const _)

theorem actual_jump_variance {β Γ : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) :
    variance J (μ β Γ) = (β*Γ)*Real.tanh (β*Γ) + (β*Γ)^2/Real.cosh (β*Γ)^2 := by
  letI := free_prob hβ hΓ
  let b := β*Γ
  have he (v : ℝ) : 0 < mgf J (μ β Γ) v := by
    rw [count_mgf hβ hΓ]; exact div_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hdom : integrableExpSet J (μ β Γ) = Set.univ :=
    Set.eq_univ_of_forall (fun v => mgf_pos_iff.mp (he v))
  have h0 : 0 ∈ interior (integrableExpSet J (μ β Γ)) := by simp [hdom]
  have hLp : MemLp J 2 (μ β Γ) := memLp_of_mem_interior_integrableExpSet h0 2
  have hf : mgf J (μ β Γ) = fun x => Real.cosh (b*Real.exp x) / Real.cosh b :=
    funext (count_mgf hβ hΓ)
  have hd : deriv (mgf J (μ β Γ)) =
     fun x => Real.sinh (b*Real.exp x)*(b*Real.exp x)/Real.cosh b := by
    rw [hf]
    exact funext fun x => (mgf_diff b x).deriv
  rw [variance_eq_sub hLp, ← iteratedDeriv_mgf_zero h0 2, ← deriv_mgf_zero h0,
      iteratedDeriv_succ,iteratedDeriv_one,hd,(mgf_diff2 b 0).deriv]
  change _ = b*Real.tanh b+b^2/Real.cosh b^2
  rw [Real.tanh_eq_sinh_div_cosh]
  simp only [Real.exp_zero,mul_one]
  have hc := (Real.cosh_pos b).ne'
  field_simp [hc]
  linear_combination b^2 * Real.cosh_sq_sub_sinh_sq b
end FiniteOrderHelper.JumpVariance
#print axioms FiniteOrderHelper.JumpVariance.actual_jump_variance
