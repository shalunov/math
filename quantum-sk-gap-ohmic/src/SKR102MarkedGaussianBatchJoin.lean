module

public import SKR102MarkedGaussianFieldWeight
public import SKR102ActualMarkedRetainedLimit

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators BoundedContinuousFunction
namespace SK
open ScalarCascade

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000
variable {Γ β : ℝ} {d m L : ℕ} {N : ℕ→ℕ} {v : ℕ→Kern}
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
variable {Y : P→GramPoint→ℝ} {Λ : JointPanels}
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}

/- Same-mark substitution in the original Pass 15 SKGEvaluated finite recording
   interface. Gram construction, common Gaussian field, flattening and pointwise
   finite read do not depend on the one-site sampling measure. -/
def r102MarkedObserve (Γ β : ℝ) (K : Kern) (L : ℕ) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (A : PinPanel (L*d)) :=
  r102MarkedFeedAverage (L:=L) Γ β K l F (0,A)

theorem r102_marked_observe_cont [NeZero L] (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern)
    (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) :
    Continuous (r102MarkedObserve Γ β K L l F) :=
  (r102_marked_feed_cont hg hb K l F).comp (continuous_const.prodMk continuous_id)


theorem r102_marked_observe_cap [NeZero L] (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern)
    (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (A : PinPanel (L*d)) :
    |r102MarkedObserve Γ β K L l F A| ≤ 1 := by
  have := r102_marked_ring_probability hg hb K
  exact g_unit (tame_row (feed_tame (L:=L) β l F) (0,A)).1 (fun _ => gram_reading_cap _)

def r102MarkedObserved (Γ : ℝ) (hb : 0 < β) (K : Kern) (L : ℕ) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ)
    (ω : ProbabilityMeasure GramPoint) :=
  ∫ x, r102MarkedObserve Γ β K L l F (gramPanel hb x) ∂iidPaths ω.toMeasure (L*d)

theorem r102_marked_observed_meas [NeZero L] (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern)
    (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) : Measurable (r102MarkedObserved Γ hb K L l F) :=
  (((r102_marked_observe_cont (L:=L) hg hb K l F).comp (j_gram_cont hb)).measurable.stronglyMeasurable.integral_kernel
    (κ:=jSamples directingKernel (L*d))).measurable

theorem r102_marked_observed_cap [NeZero L] (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern)
    (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (ω : ProbabilityMeasure GramPoint) :
    |r102MarkedObserved Γ hb K L l F ω| ≤ 1 :=
  g_unit ((r102_marked_observe_cont hg hb K l F).comp (j_gram_cont hb)).measurable
    (fun _ => r102_marked_observe_cap hg hb K l F _)


theorem r102_marked_feed_mean [NeZero L] (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern)
    (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (ω : ProbabilityMeasure GramPoint) :
    r102MarkedObserved Γ hb K L l F ω = ∫ x, gFeed hb l F x ∂iidPaths (r102MarkedGaussianBase ω Γ β K d) L := by
  have := r102_marked_ring_probability hg hb K
  let r := fun z : (Fin (L*d) → GramPoint) × (Fin (L*d) → History 1) =>
    (((0:ℝ),gramPanel hb z.1),z.2)
  have k := pair_tame (r:=r) (feed_tame (L:=L) β l F)
    ((measurable_const.prodMk ((j_gram_cont hb).measurable.comp measurable_fst)).prodMk measurable_snd)
  have i := tame_int (μ:=(iidPaths ω.toMeasure (L*d)).prod (iidPaths (ringLaw Γ β K) (L*d))) k
  exact (integral_prod _ i).symm.trans (sampled_integral (g_flat ω.toMeasure (ringLaw Γ β K) L d) k.1).symm

def r102MarkedTrialAvg (Γ : ℝ) (hb : 0 < β) (K : Kern) (ω : ProbabilityMeasure GramPoint) (Y : P → GramPoint → ℝ)
    (L : ℕ) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (g : P) :=
  ∫ z, gTrial hb (Y g) l F z ∂iidPaths (r102MarkedGaussianSample ω Γ β K d) L


theorem r102_marked_trial_avg_meas (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (ω : ProbabilityMeasure GramPoint)
    (h : Measurable (Function.uncurry Y)) (L : ℕ) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) :
    Measurable (r102MarkedTrialAvg Γ hb K ω Y L l F) := by
  have := r102_marked_gSample_prob hg hb K ω d
  exact (g_trial_meas hb l F h L).stronglyMeasurable.integral_prod_right'.measurable


theorem r102_marked_trial_avg_cap (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (ω : ProbabilityMeasure GramPoint)
    (h : Measurable (Function.uncurry Y)) (L : ℕ) (l : Fin m → Fin d) {F : PinPanel d →ᵇ ℝ}
    (b : ∀ B, |F B| ≤ 1) (g : P) : |r102MarkedTrialAvg Γ hb K ω Y L l F g| ≤ 1 := by
  have := r102_marked_gSample_prob hg hb K ω d
  exact g_unit (g_trial_section hb h L l F g) (g_trial_cap hb _ l b)

theorem r102_marked_trial_average (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (ω : ProbabilityMeasure GramPoint)
    (h : Measurable (Function.uncurry Y)) (L : ℕ) (l : Fin m → Fin d) {F : PinPanel d →ᵇ ℝ}
    (b : ∀ B, |F B| ≤ 1) (μ : Measure P) [IsProbabilityMeasure μ] :
    (∫ x, ∫ z, gMixTrial hb Y l F (x,z) ∂μ.prod (white (Fin L)) ∂iidPaths (r102MarkedGaussianBase ω Γ β K d) L) =
      ∫ g, r102MarkedTrialAvg Γ hb K ω Y L l F g ∂μ := by
  have := r102_marked_gBase_prob hg hb K ω d
  rw [g_move _ _ _ (g_mixed_tame hb l b h L)]
  apply integral_congr_ae
  filter_upwards with g
  exact sampled_integral (g_combine (r102MarkedGaussianBase ω Γ β K d) (gaussianReal 0 1) L)
    (g_trial_section hb h L l F g)

theorem r102_marked_table_ae (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (d L : ℕ) {R : GramPoint → Prop}
    (w : ∀ᵐ b ∂ω.toMeasure, R b) :
    ∀ᵐ x ∂iidPaths (r102MarkedGaussianBase ω Γ β K d) L, ∀ i j, R ((x i).1 j) := by
  have := r102_marked_ring_probability hg hb K
  have := r102_marked_gBase_prob hg hb K ω d
  exact g_pi_all (μ:=r102MarkedGaussianBase ω Γ β K d) (R:=fun x => ∀ j, R (x.1 j))
    (Measure.quasiMeasurePreserving_fst.ae (g_pi_all w d)) L

theorem r102_marked_finite_bridge [NeZero L] (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (e : GFrame v) (u : StrictMono N)
    (a : ∀ᵐ b ∂ω.toMeasure, admissiblePoint hb b) (w : ∀ᵐ b ∂ω.toMeasure, gConverges v β N b)
    (l : Fin m → Fin d) {F : PinPanel d →ᵇ ℝ} (b : ∀ B, |F B| ≤ 1) :
    r102MarkedObserved Γ hb K L l F ω = ∫ g, r102MarkedTrialAvg Γ hb K ω (gField v β N) L l F g ∂gNoise := by
  rw [r102_marked_feed_mean hg hb K,← r102_marked_trial_average hg hb K ω (g_field_meas ..) L l b gNoise]
  apply integral_congr_ae
  filter_upwards [r102_marked_table_ae hg hb K d L a,r102_marked_table_ae hg hb K d L w] with x r s
  exact g_feed_eval hb e u l b x r s

theorem r102_marked_gaussian_averaged_limit (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern)
    (h : fieldMarginals hb ω.toMeasure μ Y)
    (l : Fin m → Fin d) {F : PinPanel d →ᵇ ℝ} (b : ∀ B, |F B| ≤ 1) :
    Tendsto (fun L => ∫ g, r102MarkedTrialAvg Γ hb K ω Y L l F g ∂μ) atTop
      (𝓝 (∫ g, r102MarkedRandomConditionalGain Γ hb K ω (Y g) l F ∂μ)) := by
  apply g_dom (H:=fun L => r102MarkedTrialAvg Γ hb K ω Y L l F) (fun L => r102_marked_trial_avg_meas hg hb K ω h.1 L l F)
    (fun L => r102_marked_trial_avg_cap hg hb K ω h.1 L l b)
  filter_upwards [r102_marked_field_mass_control hg hb K h] with g q
  exact r102_marked_g_random_trial_limit hg hb K
    (h.1.comp (measurable_const.prodMk measurable_id)) q (h.2.1.mono fun _ v => v.1) l b

theorem r102_marked_gaussian_identified (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern) (e : GFrame v) (u : StrictMono N)
    (h : fieldMarginals hb ω.toMeasure gNoise (gField v β N))
    (s : ∀ᵐ b ∂ω.toMeasure, gConverges v β N b)
    (l : Fin m → Fin d) {F : PinPanel d →ᵇ ℝ} (b : ∀ B, |F B| ≤ 1) :
    Tendsto (fun L => r102MarkedObserved Γ hb K L l F ω) atTop
      (𝓝 (∫ g, r102MarkedRandomConditionalGain Γ hb K ω (gField v β N g) l F ∂gNoise)) := by
  refine (r102_marked_gaussian_averaged_limit hg hb K h l b).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L r
  have : NeZero L := ⟨r.ne'⟩
  exact (r102_marked_finite_bridge hg hb K e u (h.2.1.mono fun _ v => v.1) s l b).symm

theorem r102_marked_batch_disintegrate [NeZero L] (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern)
    (w : ∀ d (F : PinPanel d →ᵇ ℝ),
        (∫ A, F A ∂(Λ d).toMeasure) =
          ∫ ω, ∫ x, F (gramPanel hb x) ∂iidPaths ω.toMeasure d ∂ξ.toMeasure)
    (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) :
    r102MarkedBatchValue Γ β K Λ l F L = ∫ ω, r102MarkedObserved Γ hb K L l F ω ∂ξ.toMeasure := by
  let V : PinPanel (L*d) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (r102MarkedObserve Γ β K L l F) (r102_marked_observe_cont hg hb K l F) 1 fun A => by
      rw [Real.norm_eq_abs]
      exact r102_marked_observe_cap hg hb K l F A
  exact w (L*d) V

theorem r102_marked_batch_limit (hg : 0 ≤ Γ) (hb : 0 < β) (K : Kern)
    (w : ∀ d (F : PinPanel d →ᵇ ℝ),
        (∫ A, F A ∂(Λ d).toMeasure) =
          ∫ ω, ∫ x, F (gramPanel hb x) ∂iidPaths ω.toMeasure d ∂ξ.toMeasure)
    (e : GFrame v) (u : StrictMono N)
    (r : ∀ᵐ ω ∂ξ.toMeasure, fieldMarginals hb ω.toMeasure gNoise (gField v β N) ∧
        ∀ᵐ b ∂ω.toMeasure, gConverges v β N b)
    (l : Fin m → Fin d) {F : PinPanel d →ᵇ ℝ} (b : ∀ B, |F B| ≤ 1) :
    Tendsto (r102MarkedBatchValue Γ β K Λ l F) atTop
      (𝓝 (∫ ω, ∫ g, r102MarkedRandomConditionalGain Γ hb K ω (gField v β N g) l F ∂gNoise ∂ξ.toMeasure)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp_rw [fun n => r102_marked_batch_disintegrate (L:=n+1) hg hb K w l F]
  apply g_dom (H:=fun n => r102MarkedObserved Γ hb K (n+1) l F)
    (fun _ => r102_marked_observed_meas hg hb K l F) (fun _ => r102_marked_observed_cap hg hb K l F)
  filter_upwards [r] with ω t
  exact (tendsto_add_atTop_iff_nat 1).mpr (r102_marked_gaussian_identified hg hb K e u t.1 t.2 l b)


/-- Exact marked analogue of Pass 15 deleted_evaluation. All arities use
one common field for the same given deleted directing law, with its
actual marked prior and panel normalization. -/
theorem r102_marked_deleted_evaluation (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) (Λ : JointPanels) (ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint))
    (w : ∀ d (F : PinPanel d→ᵇ ℝ),
      (∫ A,F A ∂(Λ d).toMeasure)=
        ∫ ω,∫ x,F (gramPanel hb x) ∂iidPaths ω.toMeasure d ∂ξ.toMeasure)
    (a : ∀ᵐ ω ∂ξ.toMeasure,∀ᵐ b ∂ω.toMeasure,admissiblePoint hb b) :
    ∃ (μ : ProbabilityMeasure (ℕ→ℝ)) (Y : (ℕ→ℝ)→GramPoint→ℝ),
      Measurable (Function.uncurry Y) ∧
      (∀ᵐ ω ∂ξ.toMeasure,fieldMarginals hb ω.toMeasure μ.toMeasure Y) ∧
      ∀ d m (l : Fin m→Fin d) (F : PinPanel d→ᵇ ℝ), (∀ B,|F B|≤1) →
        Tendsto (r102MarkedBatchValue Γ β K Λ l F) atTop
          (𝓝 (∫ ω,∫ g,r102MarkedRandomConditionalGain Γ hb K ω (Y g) l F
            ∂μ.toMeasure ∂ξ.toMeasure)) := by
  obtain ⟨v,N,e,u,k,r⟩ := common_gaussian hb a
  refine ⟨⟨gNoise,inferInstance⟩,gField v β N,k,r.mono fun _ t=>t.1,?_⟩
  intro d m l F b
  exact r102_marked_batch_limit hg hb K w e u r l b

#print axioms SK.r102_marked_feed_mean
#print axioms SK.r102_marked_finite_bridge
#print axioms SK.r102_marked_gaussian_averaged_limit
#print axioms SK.r102_marked_batch_limit
#print axioms SK.r102_marked_deleted_evaluation
end SK
