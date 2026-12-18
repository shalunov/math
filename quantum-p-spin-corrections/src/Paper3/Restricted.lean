module

public import Paper3.Tensor
@[expose] public section

noncomputable section
open MeasureTheory Finset
namespace Paper3
variable {n p : ℕ}
def radial (n p : ℕ) := Real.sqrt ((n:ℝ)/2 / (n:ℝ)^p)
theorem coeff_abs (x : Spin n) (w : Word n p) : |coeff x w| = radial n p := by
  have h (i : Fin n) : |spin x i| = 1 := by unfold spin; split <;> norm_num
  simp [coeff,radial,monomial,abs_mul,abs_prod,h]; positivity
theorem single_change (w : Word n p) (g : Couplings n p) (u v : ℝ) (x : Spin n) :
    |U (Function.update g w u) x - U (Function.update g w v) x| = |radial n p * (u-v)| := by
  rw [U,U,← sum_sub_distrib,sum_eq_single w]
  · rw [Function.update_self,Function.update_self,← mul_sub,abs_mul,coeff_abs,abs_mul,abs_of_nonneg (show 0 ≤ radial n p by unfold radial; positivity)]
  · intro j _ hj; simp [Function.update_of_ne hj]
  · simp

theorem action_change {L : ℝ} (hL : 0 ≤ L) (w : Word n p) (g : Couplings n p)
    (u v : ℝ) (ω : Paths n) :
    |action L (Function.update g w u) ω - action L (Function.update g w v) ω| ≤
    |L * radial n p * (u-v)| := by
  rw [action_visits,action_visits,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  simp_rw [← mul_sub, abs_mul,abs_of_nonneg (occupation_nonneg _ _ _),single_change]
  rw [← sum_mul,occupation_total hL,mul_assoc,abs_mul,abs_of_nonneg hL]

variable (μ : Measure (Paths n)) [IsFiniteMeasure μ]
theorem trace_leaf (g : Couplings n p) {L : ℝ} (hL : 0 ≤ L) :
    Integrable (fun ω => Real.exp (action L g ω)) μ := by
  apply Integrable.of_bound (measurable_action g L).exp.aestronglyMeasurable (Real.exp (‖U g‖*L))
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs,Real.abs_exp,Real.exp_le_exp]
  exact (le_abs_self _).trans (action_bound g ω hL)

theorem trace_sandwich (g : Couplings n p) {L : ℝ} (hL : 0 ≤ L) :
    μ.real Set.univ * Real.exp (-(‖U g‖*L)) ≤ pathTrace μ L g ∧
    pathTrace μ L g ≤ μ.real Set.univ * Real.exp (‖U g‖*L) := by
  unfold pathTrace
  have hconst (r : ℝ) : μ.real Set.univ * r = ∫ _x, r ∂μ := by rw [integral_const,smul_eq_mul]
  rw [hconst,hconst]
  exact ⟨integral_mono (integrable_const _) (trace_leaf μ g hL) fun ω =>
    Real.exp_le_exp.mpr (abs_le.mp (action_bound g ω hL)).1,
    integral_mono (trace_leaf μ g hL) (integrable_const _) fun ω =>
    Real.exp_le_exp.mpr (abs_le.mp (action_bound g ω hL)).2⟩

theorem trace_positive (hm : 0 < μ.real Set.univ) (g : Couplings n p) {L : ℝ} (hL : 0 ≤ L) :
    0 < pathTrace μ L g :=
  lt_of_lt_of_le (mul_pos hm (Real.exp_pos _)) (trace_sandwich μ g hL).1

def logTrace (μ : Measure (Paths n)) (L : ℝ) (g : Couplings n p) := Real.log (pathTrace μ L g)
theorem logTrace_meas (p : ℕ) (L : ℝ) : Measurable (logTrace (p:=p) μ L) :=
  (joint_exp n p L).stronglyMeasurable.integral_prod_left'.measurable.log

theorem logTrace_int (hm : 0 < μ.real Set.univ) (p : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    Integrable (logTrace μ L) (disorder n p) := by
  have hsum := integrable_finsetSum univ (fun x _ => (U_integrable (p:=p) (n:=n) x).norm)
  apply ((integrable_const |Real.log (μ.real Set.univ)|).add (hsum.mul_const L)).mono'
    (logTrace_meas μ p L).aestronglyMeasurable
  apply ae_of_all
  intro g
  obtain ⟨ha,hb⟩ := trace_sandwich μ g hL
  have hlo := Real.log_le_log (mul_pos hm (Real.exp_pos _)) ha
  have hup := Real.log_le_log (trace_positive μ hm g hL) hb
  rw [Real.log_mul hm.ne' (Real.exp_pos _).ne',Real.log_exp] at hlo hup
  have hn : ‖U g‖ ≤ ∑ x, ‖U g x‖ := by
    apply (pi_norm_le_iff_of_nonneg (sum_nonneg fun x _ => norm_nonneg (U g x))).mpr
    intro x; exact single_le_sum (fun j _ => norm_nonneg (U g j)) (mem_univ x)
  have hh := mul_le_mul_of_nonneg_right hn hL
  simp only [logTrace,Real.norm_eq_abs,Pi.add_apply] at *
  exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log (μ.real Set.univ))],
    by linarith [le_abs_self (Real.log (μ.real Set.univ))]⟩

theorem logTrace_coord (hm : 0 < μ.real Set.univ) (p : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    Conc.coord (logTrace (p:=p) μ L) (L*radial n p) := by
  intro w g u v
  have hs (a b : ℝ) : logTrace μ L (Function.update g w a) - logTrace μ L (Function.update g w b)
      ≤ |L * radial n p * (a-b)| := by
    let C := |L * radial n p * (a-b)|
    have h : pathTrace μ L (Function.update g w a) ≤
        Real.exp C * pathTrace μ L (Function.update g w b) := by
      unfold pathTrace
      rw [← integral_const_mul]
      apply integral_mono (trace_leaf μ _ hL) ((trace_leaf μ _ hL).const_mul _)
      intro ω
      dsimp only
      rw [← Real.exp_add,Real.exp_le_exp]
      exact sub_le_iff_le_add.mp (abs_le.mp (action_change hL w g a b ω)).2
    have hl := Real.log_le_log (trace_positive μ hm _ hL) h
    rw [Real.log_mul (Real.exp_pos _).ne' (trace_positive μ hm _ hL).ne',Real.log_exp] at hl
    exact sub_le_iff_le_add.mpr hl
  have h := hs v u
  rw [abs_mul,abs_sub_comm v u,← abs_mul] at h
  apply abs_le.mpr
  exact ⟨by dsimp only; linarith,hs u v⟩

theorem restricted_mgf (hm : 0 < μ.real Set.univ) (hn : 0 < n) (p : ℕ) {L : ℝ}
    (hL : 0 ≤ L) (s : ℝ) :
    let A := ∫ g, logTrace μ L g ∂disorder n p
    let F := fun g : Couplings n p => Real.exp (s * (logTrace μ L g - A))
    Integrable F (disorder n p) ∧
    (∫ g, F g ∂disorder n p) ≤ Real.exp (n * s^2 * L^2 / 2) := by
  have h := Conc.centered (logTrace_meas μ p L) (logTrace_int μ hm p hL)
    (logTrace_coord μ hm p hL) s
  have he : (Fintype.card (Word n p) : ℝ) * (s*(L*radial n p))^2 = n*s^2*L^2/2 := by
    rw [mul_pow,mul_pow,radial,Real.sq_sqrt (by positivity)]
    simp only [Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    field_simp
  rw [he] at h
  exact h
end Paper3
