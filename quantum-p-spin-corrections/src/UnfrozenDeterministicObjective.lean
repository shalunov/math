module

public import UnfrozenGaussianClip
public import UnfrozenLowerLoss
public import Paper3.Profiles

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
namespace Paper3.UnfrozenLower
variable {n p : ℕ}


def sampleMinoritySum (L : ℝ) (w : Paths n) : ℝ := ∑ i, h L (w i)
def sampleDisagreeSum (w : Paths n) (z : ℝ × ℝ) : ℝ :=
  ∑ i, disagree (w i) z

theorem pair_eq_disagree (w : Loop) (z : ℝ × ℝ) :
    Thermo.pair w z = 1-2*disagree w z := by
  unfold Thermo.pair Thermo.pm disagree
  cases value w z.1 <;> cases value w z.2 <;> norm_num

theorem sampleDisagree_bounds (w : Paths n) (z : ℝ × ℝ) :
    0 ≤ sampleDisagreeSum w z ∧ sampleDisagreeSum w z ≤ n := by
  unfold sampleDisagreeSum
  refine ⟨Finset.sum_nonneg fun i _ => ?_,?_⟩
  · unfold disagree; split <;> norm_num
  · calc
      _ ≤ ∑ _i : Fin n, (1:ℝ) := Finset.sum_le_sum fun i _ => by unfold disagree; split <;> norm_num
      _ = _ := by simp

theorem q_eq_sampleDisAgree (hn : 0 < n) (w : Paths n) (z : ℝ × ℝ) :
    Thermo.q w z = 1-2*(sampleDisagreeSum w z/n) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold Thermo.q Thermo.total sampleDisagreeSum
  simp_rw [pair_eq_disagree,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp
  field_simp

theorem area_real (L : ℝ) (hL : 0 ≤ L) : (area L).real univ = L^2 := by
  unfold area
  rw [Measure.real,← Set.univ_prod_univ,Measure.prod_prod,ENNReal.toReal_mul]
  change (time L).real univ * (time L).real univ = _
  rw [time_mass hL,pow_two]

theorem sampleDisagree_int (w : Paths n) (L : ℝ) :
    Integrable (sampleDisagreeSum w) (area L) := by
  have hm (i : Fin n) : Measurable (disagree (w i)) :=
    disagree_meas.comp (f := fun z : ℝ × ℝ => (w i, z)) (measurable_const.prodMk measurable_id)
  apply Integrable.of_bound (Finset.measurable_sum _ (fun i _ => hm i)).aestronglyMeasurable (n:ℝ)
  refine .of_forall fun z => ?_
  obtain ⟨h0,h1⟩ := sampleDisagree_bounds w z
  change ‖sampleDisagreeSum w z‖ ≤ _
  rwa [Real.norm_eq_abs,abs_of_nonneg h0]

theorem sampleDisagree_integral {L : ℝ} (hL : 0 ≤ L) (w : Paths n) :
    (∫ z, sampleDisagreeSum w z ∂area L) = ∑ i, 2*(h L (w i)*(L-h L (w i))) := by
  have hi (i : Fin n) : Integrable (disagree (w i)) (area L) := by
    apply Integrable.of_bound (disagree_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    exact .of_forall fun z => by change ‖disagree (w i) z‖ ≤ 1; unfold disagree; split <;> norm_num
  unfold sampleDisagreeSum
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => disagreement_identity hL (w i)

/-- Deterministic self-variance lower bound; no LLN, no parity assumption. -/
theorem selfvar_lower_deterministic (hn : 0 < n) (p : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (w : Paths n) :
    (n:ℝ)*L^2/4 - p*L*sampleMinoritySum L w ≤ oneActionVar p L w / 2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf : Integrable (fun z => 1 - (2*(p:ℝ)/n) * sampleDisagreeSum w z) (area L) :=
    (integrable_const _).sub ((sampleDisagree_int w L).const_mul _)
  have he : Integrable (fun z => Thermo.q w z ^ p) (area L) := (Thermo.q_power w p).int _
  have hint := integral_mono hf he (fun z => by
    change 1-(2*(p:ℝ)/n)*sampleDisagreeSum w z ≤ Thermo.q w z ^ p
    rw [q_eq_sampleDisAgree hn w z]
    obtain ⟨h0,h1⟩ := sampleDisagree_bounds w z
    have hb := loss_point p (div_nonneg h0 hn'.le) ((div_le_one hn').2 h1)
    ring_nf at hb ⊢
    linarith)
  rw [integral_sub (integrable_const _) ((sampleDisagree_int w L).const_mul _),
    integral_const,smul_eq_mul,mul_one,area_real L hL,integral_const_mul,
    sampleDisagree_integral hL] at hint
  have hsum : (∑ i : Fin n, 2*(h L (w i)*(L-h L (w i)))) ≤ 2*L*sampleMinoritySum L w := by
    unfold sampleMinoritySum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (h L (w i))]
  have h' := mul_le_mul_of_nonneg_left hint (show 0 ≤ (n:ℝ)/4 by positivity)
  have h'' := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (p:ℝ)/2 by positivity)
  unfold oneActionVar
  rw [Thermo.cov_integral]
  change _ ≤ (n:ℝ)/4 * ∫ z, Thermo.q w z^p ∂area L
  have Eqc : (n:ℝ)/4 * (2*(p:ℝ)/n) = (p:ℝ)/2 := by field_simp; ring
  rw [mul_sub,← mul_assoc,Eqc] at h'
  nlinarith

theorem log_short_density {p L G : ℝ} (hp : 0 < p) (w : Loop) (hw : w.2.1 ≤ 1) :
    Real.log (dens p L G w) = -(p*L)*h L w - Real.log (normFactor p L G) := by
  unfold dens weight
  rw [if_pos hw,Real.log_div (Real.exp_pos _).ne' (normFactor_pos hp).ne',Real.log_exp]

def logTrialDensity (p L G : ℝ) (w : Paths n) : ℝ :=
  ∑ i, Real.log (dens p L G (w i))

theorem log_sample_short_density {p L G : ℝ} (hp : 0 < p) (w : Paths n)
    (hw : ∀ i, (w i).2.1 ≤ 1) :
    logTrialDensity p L G w = -(p*L)*sampleMinoritySum L w - n*Real.log (normFactor p L G) := by
  unfold logTrialDensity sampleMinoritySum
  simp_rw [log_short_density hp _ (hw _)]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

def explicitLower (p : ℕ) (L G : ℝ) := L^2/4 + Real.log (normFactor p L G)

/-- Each supported path individually meets the variational witness threshold. -/
theorem deterministicLowerObjective (hn : 0 < n) (hp : 0 < p) {L G : ℝ} (hL : 0 ≤ L)
    (w : Paths n) (hw : ∀ i, (w i).2.1 ≤ 1) :
    (n:ℝ)*explicitLower p L G ≤ oneActionVar p L w/2-logTrialDensity p L G w := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  rw [log_sample_short_density hp' w hw]
  unfold explicitLower
  linarith [selfvar_lower_deterministic hn p hL w]

#print axioms selfvar_lower_deterministic
#print axioms log_sample_short_density
#print axioms deterministicLowerObjective
end Paper3.UnfrozenLower
