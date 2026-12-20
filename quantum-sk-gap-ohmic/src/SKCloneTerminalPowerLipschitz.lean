module
public import SKCloneTerminalFullLaw

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK.ScalarCascade

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {M A : Ω→ℝ}

def cloneNormalizedMoment (μ : Measure Ω) (M A : Ω→ℝ) (s : ℝ) (k : ℕ) (y : ℝ) : ℝ :=
  terminalMoment μ M A s k y / terminalMass μ M A s y

theorem clone_normalized_moment_cap (hM : Measurable M) (hA : Measurable A)
    (hcap : ∀ p,|M p|≤1) {B : ℝ} (hB : ∀ p,|A p|≤B) (s : ℝ) (k : ℕ) (y : ℝ) :
    |cloneNormalizedMoment μ M A s k y|≤1 := by
  have hp := terminal_positive (μ:=μ) hM hA hcap hB s y
  unfold cloneNormalizedMoment
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul,terminalMoment,terminalMass]
  apply abs_integral_le_integral_abs.trans
  refine integral_mono (terminal_moment_int hM hA hcap hB s y k).abs
      (terminal_param_integrable hM hA hcap hB s y) fun p=>?_
  rw [abs_mul,Real.abs_exp]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (terminal_powers_cap hcap p k)

theorem clone_normalized_moment_deriv (hM : Measurable M) (hA : Measurable A)
    (hcap : ∀ p,|M p|≤1) {B : ℝ} (hB : ∀ p,|A p|≤B) (s : ℝ) (k : ℕ) (y : ℝ) :
    HasDerivAt (cloneNormalizedMoment μ M A s k)
      (cloneNormalizedMoment μ M A s (k+1) y -
       cloneNormalizedMoment μ M A s k y * cloneNormalizedMoment μ M A s 1 y) y := by
  have hz := terminal_positive (μ:=μ) hM hA hcap hB s y
  have hD := terminal_moment_deriv (μ:=μ) hM hA hcap hB s y 0
  rw [show terminalMoment μ M A s 0=terminalMass μ M A s from
    funext (fun z=>terminalMoment_zero s z)] at hD
  have hC := (terminal_moment_deriv (μ:=μ) hM hA hcap hB s y k).div hD hz.ne'
  have hEq :
      (terminalMoment μ M A s (k+1) y*terminalMass μ M A s y -
        terminalMoment μ M A s k y*terminalMoment μ M A s 1 y) / terminalMass μ M A s y^2 =
      cloneNormalizedMoment μ M A s (k+1) y -
        cloneNormalizedMoment μ M A s k y*cloneNormalizedMoment μ M A s 1 y := by
    unfold cloneNormalizedMoment
    field_simp [hz.ne']
  rw [hEq] at hC
  exact hC

theorem clone_normalized_moment_lipschitz (hM : Measurable M) (hA : Measurable A)
    (hcap : ∀ p,|M p|≤1) {B : ℝ} (hB : ∀ p,|A p|≤B) (s : ℝ) (k : ℕ) :
    LipschitzWith 2 (cloneNormalizedMoment μ M A s k) := by
  apply lipschitzWith_of_nnnorm_deriv_le
  · intro y
    exact (clone_normalized_moment_deriv hM hA hcap hB s k y).differentiableAt
  · intro y
    change |deriv (cloneNormalizedMoment μ M A s k) y|≤(2:ℝ)
    rw [(clone_normalized_moment_deriv hM hA hcap hB s k y).deriv,sub_eq_add_neg]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg,abs_mul]
    have h₁ := clone_normalized_moment_cap (μ:=μ) hM hA hcap hB s (k+1) y
    have h₂ := clone_normalized_moment_cap (μ:=μ) hM hA hcap hB s k y
    have h₃ := clone_normalized_moment_cap (μ:=μ) hM hA hcap hB s 1 y
    have h₄ := mul_le_mul h₂ h₃ (abs_nonneg _) (zero_le_one' ℝ)
    linarith only [h₁,h₄]

theorem clone_normalized_moment_actual (hM : Measurable M) (hA : Measurable A)
    (s : ℝ) (k : ℕ) (y : ℝ) :
    (∫ p,(M p)^k ∂cloneTerminalKernel μ M A s hM hA y) =
      cloneNormalizedMoment μ M A s k y := by
  change (∫ p,(M p)^k ∂μ.tilted (cloneTerminalAction M A s y))=_
  rw [integral_tilted]
  unfold cloneNormalizedMoment terminalMoment terminalMass cloneTerminalAction
  rw [← integral_div]
  apply integral_congr_ae
  exact ae_of_all _ (fun p=>by simp [smul_eq_mul,div_eq_mul_inv,mul_right_comm])

end SK.ScalarCascade

namespace SK

theorem clone_original_terminal_powers_lipschitz {Γ β : ℝ}
    (hΓ : 0≤Γ) (hβ : 0<β) (X : Kern) (s : ℝ) (k : ℕ) :
    LipschitzWith 2 (fun y=>∫ p,(timeMean β (0:Fin 1) p)^k
      ∂cloneOriginalTerminalKernel hΓ hβ X s y) := by
  have := free_prob hΓ hβ 1
  obtain ⟨B,hB⟩ := (local_tilt_tame β X 1).2
  change LipschitzWith 2 (fun y=>∫ p,(timeMean β (0:Fin 1) p)^k
    ∂ScalarCascade.cloneTerminalKernel (freeLoops 1 Γ β) (timeMean β (0:Fin 1))
      (localMark β X) (β^2*s) (mean_tame β (0:Fin 1)).1 (local_tilt_tame β X 1).1 y)
  simp_rw [ScalarCascade.clone_normalized_moment_actual]
  exact ScalarCascade.clone_normalized_moment_lipschitz (mean_tame β (0:Fin 1)).1
    (local_tilt_tame β X 1).1 (mean_abs β (0:Fin 1)) hB (β^2*s) k

end SK
end
end
#print axioms SK.clone_original_terminal_powers_lipschitz
