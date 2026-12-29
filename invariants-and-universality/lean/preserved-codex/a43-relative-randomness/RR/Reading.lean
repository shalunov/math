import RR.Cells
open MeasureTheory Set Filter
open scoped Classical ENNReal
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.JPCube (fairHaar)
open RR.Transport RR.Enum RR.Cells
namespace RR.Process
noncomputable section
variable {I : Type} [Fintype I] {m : ℕ} [NeZero m] (P : Process I m)

def question (k : ℕ) : Set Record := {A | k ∈ A}
theorem open_question (k : ℕ) : Positive (question k) :=
  fun _ h => ⟨{k},by simpa [question] using h,fun _ u => u (by simp)⟩

def likelihood (k : ℕ) (v : Tape) := (P.law v).real (question k)
theorem likelihood_meas (k : ℕ) : Measurable (P.likelihood k) :=
  (P.law_meas (open_question k).meas).ennreal_toReal
theorem likelihood_bound (k : ℕ) (v : Tape) : P.likelihood k v ∈ Set.Icc (0:ℝ) 1 :=
  ⟨measureReal_nonneg,(measureReal_mono (subset_univ _)).trans (by simp)⟩
theorem likelihood_int (k : ℕ) : Integrable (P.likelihood k) fairHaar := by
  apply (integrable_const (1:ℝ)).mono' (P.likelihood_meas k).aestronglyMeasurable
  filter_upwards with v
  rw [Real.norm_eq_abs,abs_of_nonneg (P.likelihood_bound k v).1]
  exact (P.likelihood_bound k v).2
theorem likelihood_good {v : Tape} (u : v ∉ P.B) (k : ℕ) :
    P.likelihood k v = if k ∈ P.H v then 1 else 0 := by
  rw [likelihood,P.law_on_good _ u,Measure.real,Measure.dirac_apply' _ (open_question k).meas]
  by_cases t : k ∈ P.H v <;> simp [question,t]

def mass (k : ℕ) (S : Set Tape) := ∫ v in S, P.likelihood k v ∂fairHaar
def yes (k : ℕ) := {v | v ∉ P.B ∧ k ∈ P.H v}
def no (k : ℕ) := {v | v ∉ P.B ∧ k ∉ P.H v}

omit [NeZero m] in
theorem yes_meas (k : ℕ) : MeasurableSet (P.yes k) :=
  P.bad.compl.inter ((open_question k).meas.preimage P.obs)
omit [NeZero m] in
theorem no_meas (k : ℕ) : MeasurableSet (P.no k) :=
  P.bad.compl.inter ((open_question k).meas.preimage P.obs).compl

theorem mass_lower (k : ℕ) (S : Set Tape) :
    fairHaar.real (P.yes k ∩ S) ≤ P.mass k S := by
  have h : ∫ v in S, (P.yes k).indicator (fun _ => (1:ℝ)) v ∂fairHaar =
      fairHaar.real (P.yes k ∩ S) := by
    rw [integral_indicator (P.yes_meas k),Measure.restrict_restrict (P.yes_meas k)]
    simp
  rw [← h,mass]
  apply integral_mono ((integrable_const _).indicator (P.yes_meas k)) (P.likelihood_int k).integrableOn
  intro v
  by_cases t : v ∈ P.yes k
  · rw [indicator_of_mem t,P.likelihood_good t.1,ite_eq_left t.2]
  rw [indicator_of_notMem t]
  exact (P.likelihood_bound k v).1

theorem mass_upper (k : ℕ) (S : Set Tape) :
    fairHaar.real (P.no k ∩ S) ≤ fairHaar.real S - P.mass k S := by
  have b : ∫ v in S, (1:ℝ) ∂fairHaar = fairHaar.real S := by simp
  have h : ∫ v in S, (P.no k).indicator (fun _ => (1:ℝ)) v ∂fairHaar =
      fairHaar.real (P.no k ∩ S) := by
    rw [integral_indicator (P.no_meas k),Measure.restrict_restrict (P.no_meas k)]
    simp
  rw [← h,← b,mass,← integral_sub (integrable_const _) (P.likelihood_int k).integrableOn]
  apply integral_mono ((integrable_const _).indicator (P.no_meas k))
    ((integrable_const _).sub (P.likelihood_int k).integrableOn)
  intro v
  change _ ≤ 1 - P.likelihood k v
  by_cases t : v ∈ P.no k
  · rw [indicator_of_mem t,P.likelihood_good t.1,ite_eq_right t.2,sub_zero]
  rw [indicator_of_notMem t]
  exact sub_nonneg.mpr (P.likelihood_bound k v).2

def risk (k : ℕ) := ((2:ℝ)⁻¹)^(k+4)
def test (k : ℕ) (S : Set Tape) := (1-risk k)*fairHaar.real S < P.mass k S

theorem risk_ok (k : ℕ) : 0 < risk k ∧ risk k ≤ 1 :=
  ⟨by unfold risk; positivity,pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem correct_ae (k : ℕ) : ∀ᵐ v ∂fairHaar, v ∈ P.yes k → v ∈ accept (P.test k) := by
  apply true_ae _ (P.yes_meas k) (sub_nonneg.mpr (risk_ok k).2)
    (sub_lt_self _ (risk_ok k).1)
  exact fun _ _ h => (P.mass_lower _ _).trans (le_of_not_gt h)

theorem false_cost (k : ℕ) :
    fairHaar.real (P.no k ∩ accept (P.test k)) ≤ risk k := by
  apply false_bound _ (P.no_meas k) (risk_ok k).1.le
  intro n v t
  unfold test at t
  exact (P.mass_upper _ _).trans (by linarith)

theorem suspect_finite :
    ∀ᵐ v ∂fairHaar, {k | v ∈ P.no k ∩ accept (P.test k)}.Finite := by
  apply ae_finite_setOfPred_mem (s:=fun k => P.no k ∩ accept (P.test k))
  have t (k : ℕ) : fairHaar (P.no k ∩ accept (P.test k)) ≤ ENNReal.ofReal (risk k) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (P.false_cost k)
  apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum t)
  simp only [risk,ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹),
    ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2),ENNReal.ofReal_ofNat ]
  simp only [pow_add,
    ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two]
  finiteness

end
end RR.Process
