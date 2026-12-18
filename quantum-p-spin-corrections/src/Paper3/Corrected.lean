module

public import Paper3.Replica
@[expose] public section

noncomputable section
open MeasureTheory Finset
namespace Paper3
variable {n p : ℕ}
theorem occ_meas (L : ℝ) (x : Spin n) : Measurable (fun ω => occupation L ω x) := by
  have h : Measurable (fun z : Paths n × ℝ => if state z.1 z.2 = x then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_eq_fun measurable_state measurable_const)
      measurable_const measurable_const
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Set.Icc (0:ℝ) L))).measurable

theorem diagonal_meas (n p : ℕ) (L : ℝ) :
    Measurable (fun ω : Paths n => actionCov p L ω ω) := by
  simp only [cov_overlap]
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  exact ((occ_meas _ _).mul (occ_meas _ _)).mul measurable_const

def correctedPair (n p : ℕ) (L : ℝ) (z : Paths n × Couplings n p) :=
  Real.exp (action L z.2 z.1 - actionCov p L z.1 z.1/2)
def correctedZ (μ : Measure (Paths n)) (L : ℝ) (g : Couplings n p) :=
  ∫ ω, correctedPair n p L (ω,g) ∂μ

theorem corrected_leaf (p : ℕ) (L : ℝ) (ω : Paths n) :
    (∫ g, correctedPair n p L (ω,g) ∂disorder n p) = 1 := by
  simp only [correctedPair,Real.exp_sub,integral_div,cov_half]
  exact div_self (Real.exp_pos _).ne'

theorem corrected_meas (n p : ℕ) (L : ℝ) : Measurable (correctedPair n p L) := by
  have he : correctedPair n p L = fun z =>
      rewardPair n p L z / Real.exp (actionCov p L z.1 z.1/2) := by
    funext z; simp [correctedPair,rewardPair,Real.exp_sub]
  rw [he]
  exact (joint_exp _ _ _).div (((diagonal_meas n p L).comp measurable_fst).div_const _).exp

variable (μ : Measure (Paths n)) [IsFiniteMeasure μ]

theorem corrected_first (p : ℕ) (L : ℝ) :
    Integrable (correctedZ μ L) (disorder n p) ∧
    (∫ g, correctedZ μ L g ∂disorder n p) = μ.real Set.univ := by
  have hi : Integrable (correctedPair n p L) (μ.prod (disorder n p)) := by
    apply (integrable_prod_iff (corrected_meas n p L).aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ fun ω => Integrable.of_integral_ne_zero
        (by rw [corrected_leaf]; exact one_ne_zero)
    · have hh (z : Paths n × Couplings n p) : ‖correctedPair n p L z‖ = correctedPair n p L z :=
        Real.norm_of_nonneg (Real.exp_pos _).le
      simp only [hh,corrected_leaf]
      exact integrable_const _
  refine ⟨hi.integral_prod_right,((integral_prod_symm _ hi).symm.trans (integral_prod _ hi)).trans ?_⟩
  simp only [corrected_leaf,integral_const,smul_eq_mul,mul_one]

theorem corrected_sandwich (g : Couplings n p) {L : ℝ} (hL : 0 ≤ L) :
    Real.exp (-((n:ℝ)/4*L^2)) * pathTrace μ L g ≤ correctedZ μ L g ∧
    correctedZ μ L g ≤ pathTrace μ L g := by
  have h x : correctedPair n p L (x,g) ≤ Real.exp (action L g x) :=
    Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (cov_bounds p hL x).1 (by norm_num)))
  have hi : Integrable (fun x => correctedPair n p L (x,g)) μ := by
    apply (trace_leaf μ g hL).mono'
    · exact ((corrected_meas n p L).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    · apply ae_of_all
      intro x; unfold correctedPair; rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact h x
  refine ⟨?_,integral_mono hi (trace_leaf μ g hL) h⟩
  unfold pathTrace
  rw [← integral_const_mul]
  apply integral_mono ((trace_leaf μ g hL).const_mul _) hi
  intro ω
  dsimp only [correctedPair]
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [(cov_bounds p hL ω).2]

theorem corrected_log_int (hm : 0 < μ.real Set.univ) (p : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    Integrable (fun g => Real.log (correctedZ μ L g)) (disorder n p) := by
  let C := (n:ℝ)/4*L^2
  apply ((logTrace_int μ hm p hL).norm.add (integrable_const C)).mono'
  · exact (corrected_meas n p L).stronglyMeasurable.integral_prod_left'.measurable.log.aestronglyMeasurable
  · apply ae_of_all
    intro g
    obtain ⟨ha,hb⟩ := corrected_sandwich μ g hL
    have hlo := Real.log_le_log (mul_pos (Real.exp_pos _) (trace_positive μ hm g hL)) ha
    have hup := Real.log_le_log
      (lt_of_lt_of_le (mul_pos (Real.exp_pos _) (trace_positive μ hm g hL)) ha) hb
    rw [Real.log_mul (Real.exp_pos _).ne' (trace_positive μ hm g hL).ne',Real.log_exp] at hlo
    have hs : 0 ≤ C := by unfold C; positivity
    simp only [Pi.add_apply,Real.norm_eq_abs,logTrace]
    unfold C at *
    exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log (pathTrace μ L g))],
      by linarith [le_abs_self (Real.log (pathTrace μ L g))]⟩

/-- A bounded one-site tilt of the free law can be included in ν.
The empirical linear term is the sum of its one-site terms. -/
def correctedLog (ν : Measure Loop) (p : ℕ) (L : ℝ) (n : ℕ) :=
  ∫ g, Real.log (correctedZ (Measure.pi (fun _ : Fin n => ν)) L g) ∂disorder n p

/-- First open comparison. A proposition, never assumed by the checked proofs. -/
def CorrectedSuperadditivity : Prop :=
  ∀ (ν : Measure Loop) [IsFiniteMeasure ν], 0 < ν.real Set.univ →
  ∀ (p : ℕ), 2 ≤ p → Even p → ∀ (L : ℝ), 0 < L →
  ∀ r t : ℕ, 0 < r → 0 < t →
    correctedLog ν p L r + correctedLog ν p L t ≤ correctedLog ν p L (r+t)
end Paper3
