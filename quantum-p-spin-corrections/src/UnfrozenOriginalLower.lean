module

public import UnfrozenTrialAssembly
public import UnfrozenDeterministicObjective
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
namespace Paper3.UnfrozenLower
set_option maxHeartbeats 1800000
variable {n p : ℕ}

def densProduct (p L G : ℝ) (w : Paths n) : ℝ :=
  ∏ i, dens p L G (w i)

theorem densProduct_meas (p L G : ℝ) :
    Measurable (densProduct (n:=n) p L G) :=
  Finset.measurable_prod _ fun i _ => (dens_meas p L G).comp (measurable_pi_apply i)

theorem densProduct_bounds {p L G : ℝ} (hp : 0 < p) (hL : 0 ≤ L) (w : Paths n) :
    0 ≤ densProduct p L G w ∧ densProduct p L G w ≤ 1 := by
  exact ⟨Finset.prod_nonneg (fun i _ => (dens_bounds (G:=G) hp hL (w i)).1),
    Finset.prod_le_one₀ (fun i _ => (dens_bounds (G:=G) hp hL (w i)).1)
      (fun i _ => (dens_bounds (G:=G) hp hL (w i)).2)⟩

theorem trial_vector_exact_density {p L G : ℝ} (hp : 0 < p) (hL : 0 < L) (hG : 0 ≤ G) :
    trialVector n p L G = (bareN n L G).withDensity (fun w => ENNReal.ofReal (densProduct p L G w)) := by
  have := trial_law_probability hp hL hG
  have : IsFiniteMeasure (bare L G) := ⟨by rw [bare_mass hL.le hG]; exact ENNReal.ofReal_lt_top⟩
  unfold trialVector
  apply Measure.pi_eq
  intro s hs
  have hsm : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hsm,bareN,Measure.restrict_pi_pi]
  have hi : Integrable (densProduct (n:=n) p L G)
      (Measure.pi (fun i => (bare L G).restrict (s i))) := by
    apply Integrable.of_bound (densProduct_meas p L G).aestronglyMeasurable 1
    exact .of_forall fun w => by
      obtain ⟨h0,h1⟩ := densProduct_bounds (G:=G) hp hL.le w
      rwa [Real.norm_eq_abs,abs_of_nonneg h0]
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun w => (densProduct_bounds (G:=G) hp hL.le w).1)]
  unfold densProduct
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n => dens p L G)]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg
    (fun w => (dens_bounds (G:=G) hp hL.le w).1))]
  apply Finset.prod_congr rfl
  intro i _
  unfold actualTrialLaw
  rw [withDensity_apply _ (hs i),← ofReal_integral_eq_lintegral_ofReal
    ((integrable_dens hp hL.le hG).mono_measure Measure.restrict_le_self)
    (.of_forall fun w => (dens_bounds (G:=G) hp hL.le w).1)]

theorem positive_density_of_short {p L G : ℝ} (hp : 0 < p) (w : Loop) (hw : w.2.1 ≤ 1) :
    0 < dens p L G w := by
  unfold dens weight
  rw [if_pos hw]
  exact div_pos (Real.exp_pos _) (normFactor_pos hp)

theorem short_densProduct_eq {p L G : ℝ} (hp : 0 < p) (w : Paths n)
    (hw : ∀ i, (w i).2.1 ≤ 1) :
    densProduct p L G w = Real.exp (logTrialDensity p L G w) := by
  unfold logTrialDensity densProduct
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ => (Real.exp_log (positive_density_of_short hp (w i) (hw i))).symm

def exactTypicalSet (n p : ℕ) (L G B : ℝ) : Set (Paths n) :=
  {w | (∀ i, (w i).2.1 ≤ 1) ∧
       (n:ℝ)*B ≤ oneActionVar p L w/2 - logTrialDensity p L G w}

theorem exactTypicalSet_meas (n p : ℕ) (L G B : ℝ) :
    MeasurableSet (exactTypicalSet n p L G B) := by
  have hw : MeasurableSet {w : Paths n | ∀ i, (w i).2.1 ≤ 1} := by
    rw [show {w : Paths n | ∀ i, (w i).2.1 ≤ 1} = ⋂ i : Fin n, {w : Paths n | (w i).2.1 ≤ 1} by
      ext w; simp]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (measurable_snd.fst.comp (measurable_pi_apply i)) measurable_const
  have he : Measurable (logTrialDensity (n:=n) p L G) :=
    Finset.measurable_sum _ fun i _ => ((dens_meas p L G).comp (measurable_pi_apply i)).log
  exact hw.inter (measurableSet_le measurable_const
    (((measurable_selfVar p L).div_const _).sub he))

/-- Exact change of measure on the physical typical set. No lower transfer assumption. -/
theorem trialWitness_le_physical {p : ℕ} {L G δ B : ℝ} (hp : 0 < p)
    (hL : 0 < L) (hG : 0 ≤ G) (g : Couplings n p) :
    trialWitness p L G δ (exactTypicalSet n p L G B) g ≤
      Real.exp (-(n:ℝ)*B) * Z L G g := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have := trialVector_probability hp' hL hG n
  have : IsFiniteMeasure (bareN n L G) := ⟨by rw [bareN_mass _ hL.le hG]; exact ENNReal.ofReal_lt_top⟩
  let A := exactTypicalSet n p L G B
  let C := Real.exp (-(n:ℝ)*B)
  have hA : MeasurableSet A := exactTypicalSet_meas n p L G B
  have hC : 0 ≤ C := Real.exp_nonneg _
  have hh (w : Paths n) : 0 ≤ densProduct (p:ℝ) L G w := (densProduct_bounds (G:=G) hp' hL.le w).1
  have hi : Integrable (fun w => densProduct (p:ℝ) L G w * clipWeight L δ w g) (bareN n L G) := by
    apply Integrable.of_bound ((densProduct_meas p L G).mul
      ((clip_joint_meas L δ).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      (uniformClip n L δ)
    refine .of_forall fun w => ?_
    change ‖densProduct (p:ℝ) L G w * clipWeight L δ w g‖ ≤ _
    have hw := uniform_clip_bounds hL.le δ w g
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hh w) hw.1)]
    exact (mul_le_of_le_one_left hw.1 (densProduct_bounds (G:=G) hp' hL.le w).2).trans hw.2
  change (∫ w in A, clipWeight L δ w g ∂trialVector n p L G) ≤ C * Z L G g
  rw [trial_vector_exact_density hp' hL hG,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (densProduct_meas p L G).ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top) _ hA]
  simp_rw [smul_eq_mul,ENNReal.toReal_ofReal (hh _)]
  have hc := (reward_integrable g hL.le hG).const_mul C
  refine (setIntegral_mono_on hi.integrableOn hc.integrableOn hA (fun w hw => ?_)).trans ?_
  · change densProduct (p:ℝ) L G w * clipWeight L δ w g ≤ C * Real.exp (action L g w)
    have hab : (∀ i, (w i).2.1 ≤ 1) ∧ ((n:ℝ)*B ≤ oneActionVar p L w/2 - logTrialDensity p L G w) := hw
    rw [short_densProduct_eq hp' w hab.1]
    unfold clipWeight
    split
    next _ =>
      rw [← Real.exp_add]
      unfold C
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith [hab.2]
    next _ => rw [mul_zero]; exact mul_nonneg hC (Real.exp_nonneg _)
  · have h := integral_mono_measure (μ:=(bareN n L G).restrict A) Measure.restrict_le_self
      (.of_forall fun w : Paths n => mul_nonneg hC (Real.exp_nonneg (action L g w))) hc
    refine h.trans_eq ?_
    rw [integral_const_mul,Paper3.feynman_kac g hL.le hG]

#print axioms trial_vector_exact_density
#print axioms trialWitness_le_physical

theorem every_short_good (hn : 0 < n) (hp : 0 < p) {L G : ℝ} (hL : 0 ≤ L)
    (w : Paths n) (hw : ∀ i, (w i).2.1 ≤ 1) :
    w ∈ exactTypicalSet n p L G (explicitLower p L G) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  refine ⟨hw,?_⟩
  rw [log_sample_short_density hp' w hw]
  unfold explicitLower
  linarith [selfvar_lower_deterministic hn p hL w]

theorem actual_good_mass (hn : 0 < n) (hp : 0 < p) {L G : ℝ} (hL : 0 < L) (hG : 0 ≤ G) :
    (trialVector n p L G).real (exactTypicalSet n p L G (explicitLower p L G)) = 1 := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have := trialVector_probability hp' hL hG n
  have ha := (trial_vector_support n hp' hL hG).mono fun w hw => every_short_good hn hp (G:=G) hL.le w hw
  rw [Measure.real,(mem_ae_iff_prob_eq_one (exactTypicalSet_meas n p L G _)).mp ha,
    ENNReal.toReal_one]

#print axioms every_short_good
#print axioms actual_good_mass

/-- Actual fixed-p physical distinct-index lower pressure, with only the source's
    checked strict-margin guard as an input. -/
theorem explicit_lower_original_fx {p : ℕ} {L G δ : ℝ}
    (hp : 0 < p) (hL : 0 < L) (hG : 0 ≤ G) (hδ : 0 < δ)
    (hguard : ∀ r ∈ Icc (0:ℝ) 1, ∀ k, 0 ≤ k → k ≤ L^2*r^p/2 →
      High.cap L k δ ≤ High.rate r) :
    explicitLower p L G ≤ liminf (fun n => Distinct.pressure n p L G) atTop := by
  apply quenched_trial_to_original_pressure p hL hG
  intro ε hε
  let B := explicitLower p L G
  let A (n : ℕ) : Set (Paths n) := exactTypicalSet n p L G B
  let W (n : ℕ) : Couplings n p → ℝ := trialWitness p L G δ (A n)
  refine ⟨W,?_⟩
  have hdec : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ)*δ^2/L^2)) atTop (𝓝 0) := by
    have hd : 0 < δ^2/L^2 := by positivity
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hd)
    exact ht.congr (fun n => by dsimp; ring_nf)
  have hinc : Tendsto (fun n : ℕ => Real.exp ((n:ℝ)*ε)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hε)
  filter_upwards [eventually_gt_atTop 0,hdec.eventually (eventually_lt_nhds (show 0 < 1/2 by norm_num)),
    hinc.eventually (eventually_ge_atTop (4:ℝ))] with n hn hd he
  have hm : Measurable (W n) := trialWitness_meas hp hL hG _
  have hB (g : Couplings n p) := trialWitness_bounds hp (δ:=δ) hL hG (A n) g
  have hi : Integrable (W n) (disorder n p) :=
    Integrable.of_bound hm.aestronglyMeasurable (uniformClip n L δ)
      (.of_forall fun g => by rw [Real.norm_eq_abs,abs_of_nonneg (hB g).1]; exact (hB g).2)
  have hj : Integrable (fun g => (W n g)^2) (disorder n p) := by
    apply Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable ((uniformClip n L δ)^2)
    refine .of_forall fun g => ?_
    change ‖(W n g)^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hB g).1 (hB g).2 _
  refine ⟨hm,hi,hj,?_,trialWitness_second hp hn hL hG hδ.le _ hguard,?_⟩
  · have h₁ := trialWitness_first hp hL hG hδ.le (A n)
    change 1/2 ≤ ∫ g, trialWitness p L G δ (A n) g ∂disorder n p
    rw [show (trialVector n p L G).real (A n) = 1 from actual_good_mass hn hp hL hG,mul_one] at h₁
    exact le_trans (by linarith) h₁
  · intro g hg
    have h := trialWitness_le_physical hp (B:=B) (δ:=δ) hL hG g
    change W n g ≤ Real.exp (-(n:ℝ)*B) * Z L G g at h
    have hZ := mul_le_mul_of_nonneg_left h (Real.exp_nonneg ((n:ℝ)*B))
    rw [← mul_assoc,← Real.exp_add,show (n:ℝ)*B + -(n:ℝ)*B = 0 by ring,Real.exp_zero,one_mul] at hZ
    have hsample : Real.exp ((n:ℝ)*(B-ε)) ≤ Z L G g := by
      calc
        _ = Real.exp ((n:ℝ)*B) / Real.exp ((n:ℝ)*ε) := by
          rw [← Real.exp_sub]; congr 1; ring
        _ ≤ Real.exp ((n:ℝ)*B)/4 :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) (by norm_num) he
        _ ≤ Real.exp ((n:ℝ)*B) * W n g := by
          rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (by simpa using hg) (Real.exp_nonneg _)
        _ ≤ _ := hZ
    have hlog := Real.log_le_log (Real.exp_pos _) hsample
    rw [Real.log_exp] at hlog
    change B-ε ≤ Real.log (Z L G g)/(n:ℝ)
    exact (le_div_iff₀ (by positivity)).2 (by linarith)

theorem strictOriginalLower_fixed_orders {L G : ℝ} (hL : 0 < L) (hG : 0 ≤ G)
    (hm : L < 2*Paper3.a) :
    ∀ᶠ p : ℕ in atTop, explicitLower p L G ≤ liminf (fun n => Distinct.pressure n p L G) atTop := by
  obtain ⟨δ,hδ,hg⟩ := High.auxiliary hL hm
  filter_upwards [eventually_gt_atTop 0,hg] with p hp hg'
  exact explicit_lower_original_fx hp hL hG hδ (fun r hr u h0 hu => (hg' r hr u h0 hu).1)

theorem strictOriginalLower_gamma_sq {L G : ℝ} (hL : 0 < L) (hG : 0 ≤ G)
    (hm : L < 2*Paper3.a) :
    ∀ ε > (0:ℝ), ∀ᶠ p : ℕ in atTop,
      G^2-ε ≤ p*((liminf (fun n => Distinct.pressure n p L G) atTop)-L^2/4) := by
  intro ε hε
  have h := (UnfrozenTwoFlip.scaled_log_limit hL G).eventually
    (eventually_gt_nhds (sub_lt_self _ hε))
  filter_upwards [strictOriginalLower_fixed_orders hL hG hm,h] with p hp hs
  change G^2-ε < p*Real.log (normFactor p L G) at hs
  exact hs.le.trans (mul_le_mul_of_nonneg_left (by unfold explicitLower at hp; linarith) (by positivity))

#print axioms explicit_lower_original_fx
#print axioms strictOriginalLower_fixed_orders
#print axioms strictOriginalLower_gamma_sq

end Paper3.UnfrozenLower
