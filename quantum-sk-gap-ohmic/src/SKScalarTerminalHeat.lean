module
public import SKGaussLaplaceSlope
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
namespace SK.ScalarCascade

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def terminalMass (μ : Measure Ω) (M A : Ω→ℝ) (s x : ℝ) : ℝ :=
  ∫ p, Real.exp (x*M p + A p - s*(M p)^2/2) ∂μ

def terminalValue (μ : Measure Ω) (M A : Ω→ℝ) (s x : ℝ) : ℝ :=
  Real.log (terminalMass μ M A s x)

theorem terminal_param_integrable {M A : Ω→ℝ} (hM : Measurable M)
    (hA : Measurable A) (hcap : ∀ p, |M p|≤1) {B : ℝ}
    (hB : ∀ p, |A p|≤B) (s x : ℝ) :
    Integrable (fun p=>Real.exp (x*M p + A p - s*(M p)^2/2)) μ := by
  refine Integrable.of_bound
    (show Measurable (fun p=>Real.exp (x*M p + A p - s*(M p)^2/2)) from by fun_prop).aestronglyMeasurable
    (Real.exp (|x|+B+|s| /2)) (Eventually.of_forall fun p=>?_ )
  rw [Real.norm_eq_abs,Real.abs_exp,Real.exp_le_exp]
  have h1 := ((le_abs_self (x*M p)).trans_eq (abs_mul x (M p))).trans
    (mul_le_of_le_one_right (abs_nonneg _) (hcap p))
  have h2 := (le_abs_self (A p)).trans (hB p)
  have h3 : |s| *(M p)^2≤ |s| := by
    have hp := pow_le_pow_left₀ (abs_nonneg _) (hcap p) 2
    rw [sq_abs,one_pow] at hp
    exact mul_le_of_le_one_right (abs_nonneg _) hp
  have h4 : -(s*(M p)^2) ≤ |s| *(M p)^2 :=
    by rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs s) (sq_nonneg _)
  linarith

theorem terminal_positive {M A : Ω→ℝ} (hM : Measurable M)
    (hA : Measurable A) (hcap : ∀ p, |M p|≤1) {B : ℝ}
    (hB : ∀ p, |A p|≤B) (s x : ℝ) : 0<terminalMass μ M A s x := by
  unfold terminalMass
  apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _=>
      (Real.exp_pos _).le) (terminal_param_integrable hM hA hcap hB s x)).2
  rw [show Function.support (fun p=>Real.exp (x*M p + A p - s*(M p)^2/2))=univ from
    Set.eq_univ_of_forall fun _=> (Real.exp_pos _).ne',measure_univ]
  exact zero_lt_one

/-- Exact mass-one extension of the printed scalar recursion.
    Here s=β²T and variance v=β²(T−q), hence s−v=β²q.
    The variance may be zero, including coincident endpoints. -/
theorem mass_one_terminal_heat {M A : Ω→ℝ} (hM : Measurable M)
    (hA : Measurable A) (hcap : ∀ p, |M p|≤1) {B : ℝ}
    (hB : ∀ p, |A p|≤B) (s x : ℝ) (v : ℝ≥0) :
    (∫ y, terminalMass μ M A s y ∂gaussianReal x v) =
      terminalMass μ M A (s-(v:ℝ)) x := by
  let F := fun (y:ℝ) (p:Ω)=>Real.exp (y*M p+A p-s*(M p)^2/2)
  have hf : Measurable (Function.uncurry F) := by unfold Function.uncurry F; fun_prop
  have hi : Integrable (Function.uncurry F) ((gaussianReal x v).prod μ) := by
    refine ((exp_abs_const_integrable (B+|s| /2) 1 zero_le_one x v).comp_fst μ).mono'
      hf.aestronglyMeasurable (Eventually.of_forall fun z=>?_ )
    change ‖Real.exp (z.1*M z.2 + A z.2 - s*(M z.2)^2/2)‖ ≤
      Real.exp (B+|s| /2+1* |z.1|)
    rw [Real.norm_eq_abs,Real.abs_exp,Real.exp_le_exp,one_mul]
    have h1 := ((le_abs_self (z.1*M z.2)).trans_eq (abs_mul z.1 (M z.2))).trans
      (mul_le_of_le_one_right (abs_nonneg _) (hcap z.2))
    have h2 := (le_abs_self (A z.2)).trans (hB z.2)
    have h3 : |s| *(M z.2)^2≤ |s| := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) (hcap z.2) 2
      rw [sq_abs,one_pow] at hp
      exact mul_le_of_le_one_right (abs_nonneg _) hp
    have h4 : -(s*(M z.2)^2) ≤ |s| *(M z.2)^2 := by
      rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs s) (sq_nonneg _)
    linarith
  change (∫ y, (∫ p,F y p ∂μ) ∂gaussianReal x v) =
    ∫ p, Real.exp (x*M p+A p-(s-(v:ℝ))*(M p)^2/2) ∂μ
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with p
  have eq : (fun y=>F y p) =
      fun y=>Real.exp (A p-s*(M p)^2/2) * Real.exp (M p*y) := by
    funext y
    rw [← Real.exp_add]
    unfold F
    congr 1
    ring
  rw [eq,integral_const_mul]
  have hmgf := congrFun (mgf_fun_id_gaussianReal (μ:=x) (v:=v)) (M p)
  change (∫ y, Real.exp (M p*y) ∂gaussianReal x v) =
    Real.exp (x*M p+(v:ℝ)*(M p)^2/2) at hmgf
  rw [hmgf,← Real.exp_add]
  congr 1
  ring

theorem mass_one_terminal_value {M A : Ω→ℝ} (hM : Measurable M)
    (hA : Measurable A) (hcap : ∀ p, |M p|≤1) {B : ℝ}
    (hB : ∀ p, |A p|≤B) (s x : ℝ) (v : ℝ≥0) :
    Real.log (∫ y, Real.exp (terminalValue μ M A s y) ∂gaussianReal x v) =
      terminalValue μ M A (s-(v:ℝ)) x := by
  have eq (y : ℝ) : Real.exp (terminalValue μ M A s y) = terminalMass μ M A s y :=
    Real.exp_log (terminal_positive hM hA hcap hB s y)
  simp_rw [eq]
  exact congrArg Real.log (mass_one_terminal_heat hM hA hcap hB s x v)

end SK.ScalarCascade
end
end
#print axioms SK.ScalarCascade.mass_one_terminal_heat
#print axioms SK.ScalarCascade.mass_one_terminal_value
