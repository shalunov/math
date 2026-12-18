module

public import UnfrozenPaleyTransfer
public import UnfrozenFubiniAdapters
public import Paper3.Profiles

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
namespace Paper3.UnfrozenLower
set_option maxHeartbeats 400000
variable {n p : ℕ}

def trialVector (n : ℕ) (p L G : ℝ) : Measure (Paths n) :=
  Measure.pi (fun _ : Fin n => actualTrialLaw p L G)
def clocksVector (n : ℕ) (p L G : ℝ) : Measure (Fin n → Clocks) :=
  Measure.pi (fun _ : Fin n => trialClockLaw p L G)

theorem trialVector_probability {p L G : ℝ} (hp : 0 < p) (hL : 0 < L) (hG : 0 ≤ G) (n : ℕ) :
    IsProbabilityMeasure (trialVector n p L G) := by
  have := trial_law_probability hp hL hG
  unfold trialVector
  infer_instance

theorem clocksVector_probability {p L G : ℝ} (hp : 0 < p) (hL : 0 < L) (hG : 0 ≤ G) (n : ℕ) :
    IsProbabilityMeasure (clocksVector n p L G) := by
  have := trial_clock_probability hp hL hG
  unfold clocksVector
  infer_instance

theorem trial_clock_support (p L G : ℝ) :
    ∀ᵐ u ∂trialClockLaw p L G, u.1 ≤ 1 := by
  unfold trialClockLaw
  have hm : Measurable (fun u : Clocks => ENNReal.ofReal (dens p L G (false,u))) :=
    ((dens_meas p L G).comp measurable_prodMk_left).ennreal_ofReal
  rw [ae_withDensity_iff hm]
  refine .of_forall fun u hz => ?_
  by_contra h
  apply hz
  simp [dens,weight,h]

theorem trial_vector_support (n : ℕ) {p L G : ℝ} (hp : 0 < p) (hL : 0 < L) (hG : 0 ≤ G) :
    ∀ᵐ w ∂trialVector n p L G, ∀ i, (w i).2.1 ≤ 1 := by
  have := trial_law_probability hp hL hG
  have h : ∀ᵐ w ∂actualTrialLaw p L G, w.2.1 ≤ 1 := by
    unfold actualTrialLaw
    rw [ae_withDensity_iff ((dens_meas p L G).ennreal_ofReal)]
    refine .of_forall fun w hz => ?_
    by_contra h
    apply hz
    simp [dens,weight,h]
  rw [ae_all_iff]
  exact fun i => (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n => actualTrialLaw p L G) (i:=i)).eventually h

theorem clocks_vector_support (n : ℕ) {p L G : ℝ} (hp : 0 < p) (hL : 0 < L) (hG : 0 ≤ G) :
    ∀ᵐ u ∂clocksVector n p L G, ∀ i, (u i).1 ≤ 1 := by
  have := trial_clock_probability hp hL hG
  rw [ae_all_iff]
  exact fun i => (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin n => trialClockLaw p L G) (i:=i)).eventually
    (trial_clock_support p L G)

theorem measurable_occ (L : ℝ) (s : Spin n) : Measurable (fun w : Paths n => occupation L w s) := by
  have h : Measurable (fun z : Paths n × ℝ => if state z.1 z.2 = s then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_eq_fun measurable_state measurable_const) measurable_const measurable_const
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=time L)).measurable

theorem measurable_feature (p : ℕ) (L : ℝ) (i : Word n p) :
    Measurable (fun w : Paths n => feature p L w i) :=
  Finset.measurable_sum _ fun s _ => (measurable_occ L s).mul_const _

theorem measurable_action_joint (L : ℝ) :
    Measurable (fun z : Paths n × Couplings n p => action L z.2 z.1) := by
  simp_rw [action_linear]
  exact Finset.measurable_sum _ fun i _ => ((measurable_feature p L i).comp measurable_fst).mul
    ((measurable_pi_apply i).comp measurable_snd)

theorem measurable_selfVar (p : ℕ) (L : ℝ) :
    Measurable (oneActionVar (n:=n) p L) := by
  exact Finset.measurable_sum _ fun i _ => (measurable_feature p L i).mul (measurable_feature p L i)

theorem clip_joint_meas (L δ : ℝ) :
    Measurable (fun z : Paths n × Couplings n p => clipWeight L δ z.1 z.2) := by
  let f := fun z : Paths n × Couplings n p => action L z.2 z.1
  let v := fun z : Paths n × Couplings n p => oneActionVar p L z.1
  have hv : Measurable v := (measurable_selfVar p L).comp measurable_fst
  have hf : Measurable f := measurable_action_joint L
  exact Measurable.ite (measurableSet_le hf (hv.add_const _)) ((hf.sub (hv.div_const _)).exp)
    measurable_const

def uniformClip (n : ℕ) (L δ : ℝ) := Real.exp ((n:ℝ)/4 * L^2 + n*δ)

theorem uniform_clip_bounds {L : ℝ} (hL : 0 ≤ L) (δ : ℝ) (w : Paths n) (g : Couplings n p) :
    0 ≤ clipWeight L δ w g ∧ clipWeight L δ w g ≤ uniformClip n L δ := by
  refine ⟨(clipWeight_bounds L δ w g).1,(clipWeight_bounds L δ w g).2.trans ?_⟩
  apply Real.exp_le_exp.mpr
  have hh := (cov_bounds p hL w).2
  unfold oneActionVar
  linarith

def clipKernel (n p : ℕ) (L δ : ℝ) : Paths n × Couplings n p → ℝ :=
  fun z => clipWeight L δ z.1 z.2

theorem pack_trial_preserving {p L G : ℝ} (hp : 0 < p) (hL : 0 < L) (hG : 0 ≤ G)
    (n : ℕ) : MeasurePreserving
      (MeasurableEquiv.arrowProdEquivProdArrow Bool Clocks (Fin n)).symm
      ((fairVector n).prod (clocksVector n p L G)) (trialVector n p L G) :=
  (trial_vector_factors hp hL hG n).symm


/-- No separate partial measurability elaboration is needed: the nonintegrable
    branch of the Bochner integral is zero, while the integrable branch admits Fubini. -/
theorem average_from_product_nonnegUpper {S X Y : Type*}
    [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : Measure S) (e : X × Y ≃ᵐ S) (he : MeasurePreserving e (μ.prod ν) ρ)
    (F : S → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hcond : ∀ᵐ y ∂ν, (∫ x, F (e (x,y)) ∂μ) ≤ B) :
    (∫ w, F w ∂ρ) ≤ B := by
  by_cases hi : Integrable F ρ
  · have hInt := he.integrable_comp_of_integrable hi
    rw [← he.integral_comp' F]
    change (∫ z, (F ∘ e) z ∂μ.prod ν) ≤ B
    rw [integral_prod_symm _ hInt]
    have hc := integral_mono_ae hInt.swap.integral_prod_left (integrable_const B) hcond
    rwa [integral_const,probReal_univ,one_smul] at hc
  · rwa [integral_undef hi]

theorem integrated_conditional_for_clocks (hn : 0 < n) {L δ : ℝ}
    (hL : 0 < L) (hδ : 0 ≤ δ)
    (hguard : ∀ r ∈ Icc (0:ℝ) 1, ∀ k, 0 ≤ k → k ≤ L^2*r^p/2 →
      High.cap L k δ ≤ High.rate r)
    (w : Paths n) (hw : ∀ i, (w i).2.1 ≤ 1)
    (v : Fin n → Clocks) (hv : ∀ i, (v i).1 ≤ 1) :
    (∫ c, pairKernelAvg (disorder n p) (clipKernel n p L δ) w (pack v c) ∂fairVector n) ≤ momentPoly n := by
  have hpack : pack (fun i => (w i).2) (fun i => (w i).1) = w := by funext i; exact Prod.eta _
  have hc := physical_conditional_bound hn hL hδ (fun i => (w i).2) v (fun i => (w i).1)
    hw hv hguard
  rw [hpack] at hc
  exact hc

theorem integrated_second_for_path (hn : 0 < n) {L G δ : ℝ}
    (hL : 0 < L) (hG : 0 ≤ G) (hδ : 0 ≤ δ) (hp : 0 < p)
    (hguard : ∀ r ∈ Icc (0:ℝ) 1, ∀ k, 0 ≤ k → k ≤ L^2*r^p/2 →
      High.cap L k δ ≤ High.rate r)
    (w : Paths n) (hw : ∀ i, (w i).2.1 ≤ 1) :
    (∫ v, pairKernelAvg (disorder n p) (clipKernel n p L δ) w v
      ∂trialVector n p L G) ≤ momentPoly n := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have := clocksVector_probability hp' hL hG n
  have h := (clocks_vector_support n hp' hL hG).mono
    (fun v hv => integrated_conditional_for_clocks hn hL hδ hguard w hw v hv)
  exact average_from_product_nonnegUpper (fairVector n) (clocksVector n p L G)
    (trialVector n p L G) _ (pack_trial_preserving hp' hL hG n) _
    (momentPoly n) (momentPoly_pos n).le h

def trialWitness (p : ℕ) (L G δ : ℝ) (A : Set (Paths n)) (g : Couplings n p) : ℝ :=
  witnessIntegral (trialVector n p L G) (clipKernel n p L δ) A g

theorem trialWitness_meas {p : ℕ} {L G δ : ℝ} (hp : 0 < p)
    (hL : 0 < L) (hG : 0 ≤ G) (A : Set (Paths n)) :
    Measurable (trialWitness p L G δ A) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have := trialVector_probability hp' hL hG n
  exact witnessIntegral_meas _ _ _ (clip_joint_meas L δ)

theorem trialWitness_bounds {p : ℕ} {L G δ : ℝ} (hp : 0 < p)
    (hL : 0 < L) (hG : 0 ≤ G) (A : Set (Paths n)) (g : Couplings n p) :
    0 ≤ trialWitness p L G δ A g ∧ trialWitness p L G δ A g ≤ uniformClip n L δ := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have := trialVector_probability hp' hL hG n
  exact witnessIntegral_bounds _ _ A (clip_joint_meas L δ) _ (Real.exp_nonneg _)
    (fun z => uniform_clip_bounds hL.le δ z.1 z.2) g

theorem trialWitness_first {p : ℕ} {L G δ : ℝ} (hp : 0 < p)
    (hL : 0 < L) (hG : 0 ≤ G) (hδ : 0 ≤ δ) (A : Set (Paths n)) :
    (1-Real.exp (-(n:ℝ)*δ^2/L^2)) * (trialVector n p L G).real A ≤
      (∫ g, trialWitness p L G δ A g ∂disorder n p) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have := trialVector_probability hp' hL hG n
  exact witnessIntegral_first _ _ _ A (clip_joint_meas L δ) _ _
    (fun z => uniform_clip_bounds hL.le δ z.1 z.2) (clipped_weight_mean_lower hL hδ)

theorem trialWitness_second {p : ℕ} {L G δ : ℝ} (hp : 0 < p) (hn : 0 < n)
    (hL : 0 < L) (hG : 0 ≤ G) (hδ : 0 ≤ δ) (A : Set (Paths n))
    (hguard : ∀ r ∈ Icc (0:ℝ) 1, ∀ k, 0 ≤ k → k ≤ L^2*r^p/2 →
      High.cap L k δ ≤ High.rate r) :
    (∫ g, (trialWitness p L G δ A g)^2 ∂disorder n p) ≤ momentPoly n := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have := trialVector_probability hp' hL hG n
  exact witnessIntegral_second _ _ (clipKernel n p L δ) A (clip_joint_meas L δ) _ _ (Real.exp_nonneg _)
    (fun z => uniform_clip_bounds hL.le δ z.1 z.2)
    ((trial_vector_support n hp' hL hG).mono fun w hw =>
      integrated_second_for_path hn hL hG hδ hp hguard w hw)

#print axioms trial_vector_support
#print axioms integrated_second_for_path
#print axioms trialWitness_first
#print axioms trialWitness_second
end Paper3.UnfrozenLower
