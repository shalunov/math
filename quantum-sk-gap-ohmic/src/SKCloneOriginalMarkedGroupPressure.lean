module
public import SKCloneGroupNormalizedEvent
public import SKCloneTrueCompensatedEndpoint
public import SKOriginalWick

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators
namespace SK
set_option maxHeartbeats 1100000

variable {n : ℕ} {R W J Q : Type} [Fintype R] [Fintype W] [Fintype J] {Γ β : ℝ}

def clonePrimalMarkedGroupAction (β : ℝ) (K : Kern) (g : Sample n) (p : R→History n) : ℝ :=
  cloneGroupAction β g p + ∑ a,localMark β K (p a)

def clonePrimalMarkedGroupDensity (Γ β : ℝ) (K : Kern) (g : Sample n)
    (p : R→History n) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (clonePrimalMarkedGroupAction β K g p)/(markedZ Γ β K g)^Fintype.card R)

theorem clone_primal_marked_group_density_meas (Γ β : ℝ) (K : Kern) (g : Sample n) :
    Measurable (clonePrimalMarkedGroupDensity (R:=R) Γ β K g) := by
  unfold clonePrimalMarkedGroupDensity clonePrimalMarkedGroupAction cloneGroupAction
  have h₁ (a : R) : Measurable (fun p : R→History n=>Gaction β g (p a)) :=
    (G_meas β g).comp (measurable_pi_apply a)
  have h₂ (a : R) : Measurable (fun p : R→History n=>localMark β K (p a)) :=
    (local_tilt_tame β K n).1.comp (measurable_pi_apply a)
  exact ((((Finset.measurable_fun_sum _ fun a _=>h₁ a).add
    (Finset.measurable_fun_sum _ fun a _=>h₂ a)).exp).div_const _).ennreal_ofReal

/-- Same-disorder normalized density of the ORIGINAL primal K-marked
replicas. K is external and the diagonal-square coefficient is zero. -/
theorem clone_actual_primal_marked_group_density (hg : 0≤Γ) (hb : 0<β) (K : Kern) (g : Sample n) :
    Measure.pi (fun _ : R=>clonePanelMarked Γ β 0 K g) =
      (cloneFreeGroup n R Γ β).withDensity (clonePrimalMarkedGroupDensity Γ β K g) := by
  have hP : IsProbabilityMeasure (freeLoops n Γ β) := free_prob hg hb n
  let Z := markedZ Γ β K g
  have hZ : 0<Z := volume_pos hg hb 1 0 K g
  let f : History n→ℝ≥0∞ := fun p=>ENNReal.ofReal (pathWeight β 1 0 K g p/Z)
  have hf : Measurable f := by
    apply Measurable.ennreal_ofReal
    apply Measurable.div_const
    unfold pathWeight
    exact (((G_meas β g).const_mul 1).add ((mark_meas n β 0 K).const_mul n)).exp
  have hd : (freeLoops n Γ β).withDensity f=clonePanelMarked Γ β 0 K g := by
    unfold clonePanelMarked
    have hr : f = ENNReal.ofReal Z⁻¹ • (fun p=>ENNReal.ofReal (pathWeight β 1 0 K g p)) := by
      funext p
      unfold f
      rw [Pi.smul_apply,smul_eq_mul,div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]
    have hm : Measurable (fun p : History n=>ENNReal.ofReal (pathWeight β 1 0 K g p)) := by
      unfold pathWeight
      exact (((G_meas β g).const_mul 1).add ((mark_meas n β 0 K).const_mul n)).exp.ennreal_ofReal
    rw [hr,withDensity_smul _ hm]
    rfl
  have hi (a : R) : IsProbabilityMeasure ((freeLoops n Γ β).withDensity f) := by
    rw [hd]
    exact clone_panel_marked_probability hg hb 0 K g
  have ht := clone_pi_normalized_density (I:=R) (μ:=freeLoops n Γ β) (fun _=>f)
    (fun _=>hf) hi
  simp only [hd] at ht
  rw [ht]
  unfold cloneFreeGroup
  congr 1
  funext p
  unfold f clonePrimalMarkedGroupDensity pathWeight
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _=>div_nonneg (Real.exp_pos _).le hZ.le),
      Finset.prod_div_distrib,Finset.prod_const]
  simp only [one_mul,markTerm,zero_mul,add_zero]
  rw [← Real.exp_sum,Finset.sum_add_distrib]
  rfl

def clonePrimalMarkedGroupPartition (Γ β θ : ℝ) (K : Kern) (g : Sample n) (r : W→R)
    (E : Set (R→History n)) : ℝ≥0∞ :=
  ∫⁻ p in E,ENNReal.ofReal (Real.exp (clonePrimalMarkedGroupAction β K g p+
    (n:ℝ)*θ*clone_original_actual_empirical_moment β r p)) ∂cloneFreeGroup n R Γ β

/-- Exact marked Chebyshev normalization, no volume-dependent comparison
with K=0. Numerator and Z_K^d use the same physical disorder sample. -/
theorem clone_actual_primal_marked_group_normalized_test (hg : 0≤Γ) (hb : 0<β)
    (K : Kern) (g : Sample n) (r : W→R) (θ : ℝ) {E : Set (R→History n)} (hE : MeasurableSet E) :
    (∫⁻ p in E,ENNReal.ofReal (Real.exp ((n:ℝ)*θ*clone_original_actual_empirical_moment β r p))
      ∂Measure.pi (fun _ : R=>clonePanelMarked Γ β 0 K g)) =
      ENNReal.ofReal (((markedZ Γ β K g)^Fintype.card R)⁻¹) *
        clonePrimalMarkedGroupPartition Γ β θ K g r E := by
  have hZ : 0<markedZ Γ β K g := volume_pos hg hb 1 0 K g
  have ht : Measurable (fun p : R→History n=>
      ENNReal.ofReal (Real.exp ((n:ℝ)*θ*clone_original_actual_empirical_moment β r p))) :=
    ((measurable_const.mul (clone_empirical_moment_meas β r)).exp).ennreal_ofReal
  rw [clone_actual_primal_marked_group_density hg hb K g,
    setLIntegral_withDensity_eq_lintegral_mul₀ (clone_primal_marked_group_density_meas Γ β K g).aemeasurable
      ht.aemeasurable hE]
  unfold clonePrimalMarkedGroupPartition
  rw [← lintegral_const_mul']
  · apply lintegral_congr
    intro p
    simp only [Pi.mul_apply,clonePrimalMarkedGroupDensity]
    rw [Real.exp_add,div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hZ.le _)),
      ENNReal.ofReal_mul (Real.exp_pos _).le,mul_assoc]
  · exact ENNReal.ofReal_ne_top

theorem clone_actual_primal_marked_group_moment_tail {Γ β θ : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) (hθ : 0≤θ)
    (K : Kern) (g : Sample n) (r : W→R) (b : ℝ) {E : Set (R→History n)} (hE : MeasurableSet E) :
    Measure.pi (fun _ : R=>clonePanelMarked Γ β 0 K g)
        (E ∩ {p | b<clone_original_actual_empirical_moment β r p}) ≤
      ENNReal.ofReal (Real.exp (-(n:ℝ)*θ*b)) *
        (ENNReal.ofReal (((markedZ Γ β K g)^Fintype.card R)⁻¹) *
          clonePrimalMarkedGroupPartition Γ β θ K g r E) := by
  let ν := Measure.pi (fun _ : R=>clonePanelMarked Γ β 0 K g)
  let U := E ∩ {p | b<clone_original_actual_empirical_moment β r p}
  let f := fun p : R→History n=>ENNReal.ofReal (Real.exp ((n:ℝ)*θ*clone_original_actual_empirical_moment β r p))
  let q := ENNReal.ofReal (Real.exp (-(n:ℝ)*θ*b))
  calc
    ν U = ∫⁻ p in U, (1:ℝ≥0∞) ∂ν := by simp
    _ ≤ ∫⁻ p in U, q*f p ∂ν := by
      have hU : MeasurableSet U := hE.inter (measurableSet_lt measurable_const (clone_empirical_moment_meas β r))
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hU] with p hp
      have hp : b≤clone_original_actual_empirical_moment β r p := hp.2.le
      rw [show (1:ℝ≥0∞)=ENNReal.ofReal (Real.exp 0) by simp]
      unfold q f
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        have e := mul_le_mul_of_nonneg_left hp (show 0≤(n:ℝ)*θ by positivity)
        linarith only [e]))
    _ ≤ ∫⁻ p in E, q*f p ∂ν := lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl
    _ = _ := by
      rw [lintegral_const_mul' q f (ENNReal.ofReal_ne_top)]
      unfold f ν
      rw [clone_actual_primal_marked_group_normalized_test hΓ hβ K g r θ hE]


def clonePrimalMarkedRestrictedTest (β θ : ℝ) (K : Kern) (D : R×R→Kern) (ε : ℝ)
    (r : W→R) (p : cloneExactGroupWindow (n:=n) β D ε) : ℝ :=
  (∑ a,localMark β K (p.1 a)) + cloneRestrictedTest β θ D ε r p

theorem clone_primal_marked_restricted_test_tame (hn : 0<n) (β θ : ℝ) (K : Kern)
    (D : R×R→Kern) (ε : ℝ) (r : W→R) :
    Tame (clonePrimalMarkedRestrictedTest (n:=n) β θ K D ε r) :=
  tame_add (tame_sum (fun a=>pair_tame (local_tilt_tame β K n)
    ((measurable_pi_apply a).comp measurable_subtype_coe)))
      (clone_restricted_test_tame hn β θ D ε r)

def clonePrimalMarkedRestrictedPressure (Γ β θ : ℝ) (K : Kern) (D : R×R→Kern)
    (ε : ℝ) (r : W→R) (g : Sample n) : ℝ :=
  (Real.log ((cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)).toReal) +
    gLog (cloneExactGroupPrior Γ β D ε) (clonePrimalMarkedRestrictedTest (n:=n) β θ K D ε r)
      (cloneRestrictedLoad β D ε) 1 0 g)/(n:ℝ)

theorem clone_primal_marked_restricted_score (β θ : ℝ) (K : Kern) (D : R×R→Kern) (ε : ℝ)
    (r : W→R) (g : Sample n) (p : cloneExactGroupWindow (n:=n) β D ε) :
    gScore (clonePrimalMarkedRestrictedTest β θ K D ε r) (cloneRestrictedLoad β D ε) 1 0 g p =
      clonePrimalMarkedGroupAction β K g p.1 + (n:ℝ)*θ*clone_original_actual_empirical_moment β r p.1 := by
  have e : gScore (clonePrimalMarkedRestrictedTest β θ K D ε r) (cloneRestrictedLoad β D ε) 1 0 g p =
       (∑ a,localMark β K (p.1 a))+
         gScore (cloneRestrictedTest β θ D ε r) (cloneRestrictedLoad β D ε) 1 0 g p := by
    unfold gScore clonePrimalMarkedRestrictedTest
    exact add_assoc _ _ _
  rw [e,clone_restricted_score,clonePrimalMarkedGroupAction]
  ring

theorem clone_primal_marked_restricted_real_partition (hg : 0≤Γ) (hb : 0<β) (hn : 0<n)
    (K : Kern) (D : R×R→Kern) (ε θ : ℝ) (r : W→R)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) (g : Sample n) :
    Real.exp ((n:ℝ)*clonePrimalMarkedRestrictedPressure Γ β θ K D ε r g) =
      ∫ p in cloneExactGroupWindow β D ε,
        Real.exp (clonePrimalMarkedGroupAction β K g p+(n:ℝ)*θ*clone_original_actual_empirical_moment β r p)
        ∂cloneFreeGroup n R Γ β := by
  have hQ := clone_exact_group_prior_prob hg hb D ε hE
  have hU : IsProbabilityMeasure (freeLoops n Γ β) := free_prob hg hb n
  have hP : IsProbabilityMeasure (cloneFreeGroup n R Γ β) := by
    unfold cloneFreeGroup
    infer_instance
  have ht := score_tame (clone_primal_marked_restricted_test_tame hn β θ K D ε r)
    (clone_restricted_load_tame (n:=n) β D ε) 1 0 g
  have hz := expo_pos (μ:=cloneExactGroupPrior (n:=n) Γ β D ε) ht
  have hmass : 0 < (cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)).toReal :=
    ENNReal.toReal_pos hE (measure_ne_top _ _)
  unfold clonePrimalMarkedRestrictedPressure
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),Real.exp_add,Real.exp_log hmass]
  unfold gLog
  rw [Real.exp_log hz]
  unfold expoZ
  simp_rw [clone_primal_marked_restricted_score]
  rw [clone_exact_group_prior_integral Γ β D ε
    (fun p : R→History n=>Real.exp (clonePrimalMarkedGroupAction β K g p+
      (n:ℝ)*θ*clone_original_actual_empirical_moment β r p)),
    ← mul_assoc,mul_inv_cancel₀ hmass.ne',one_mul]

variable [MeasurableSpace Q]

/-- Exact finite grouped interpolation endpoint with the external K
mark carried as a bounded measurable fixed term. The Gaussian endpoint
and compensation are unchanged, on the original free loops. -/
theorem clone_true_primal_marked_compensated_restricted_endpoint (hg : 0≤Γ) (hb : 0<β) (hn : 0<n)
    (K : Kern) (D : R×R→Kern) (ε θ : ℝ) (r : W→R)
    (ν : Measure Q) [IsProbabilityMeasure ν] (Y : J→Q→ℝ)
    (hY : ∀ j,Tame (Y j))
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) :
    let μ := cloneExactGroupPrior (n:=n) Γ β D ε
    let b := clonePrimalMarkedRestrictedTest (n:=n) β θ K D ε r
    let F := cloneActualGroupLoad β
      (fun p : cloneExactGroupWindow (n:=n) β D ε × Q=>p.1.1) Prod.snd Y
    Real.log ((cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)).toReal) +
      cloneRawValue (μ.prod ν) (fun p=>b p.1) F =
      (n:ℝ)*(∫ g,clonePrimalMarkedRestrictedPressure Γ β θ K D ε r g ∂disorder n) +
        cloneRawValue ν 0 Y := by
  intro μ b F
  have hμ : IsProbabilityMeasure μ := clone_exact_group_prior_prob hg hb D ε hE
  have hb₀ : Tame b := clone_primal_marked_restricted_test_tame hn β θ K D ε r
  have hF := clone_restricted_load_tame (n:=n) β D ε
  have hprod : F=pairField (cloneRestrictedLoad β D ε) Y := by
    funext j p
    cases j <;> rfl
  rw [hprod,show (fun p : cloneExactGroupWindow (n:=n) β D ε × Q=>b p.1)=
    pairMark b 0 from by funext p; simp [pairMark],
    clone_raw_exact_factor (μ:=μ) (ν:=ν) (b:=b) (c:=0) hb₀ (tame_const (0:ℝ)) hF hY]
  let c := Real.log ((cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)).toReal)
  have hi : Integrable (gLog μ b (cloneRestrictedLoad β D ε) 1 0) (disorder n) := g_log_int (μ:=μ) hb₀ hF 1 0
  have hn' : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  change c + (cloneRawValue μ b (cloneRestrictedLoad β D ε) + cloneRawValue ν 0 Y) = _
  rw [show (fun g=>clonePrimalMarkedRestrictedPressure Γ β θ K D ε r g) =
    (fun g=>(c+gLog μ b (cloneRestrictedLoad β D ε) 1 0 g)/(n:ℝ)) from rfl,
    integral_div,integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul,
    mul_comm (n:ℝ),div_mul_cancel₀ _ hn']
  unfold cloneRawValue gValue
  rw [show disorder n = white (Bond n) from rfl]
  ring

end SK
end
end
#print axioms SK.clone_actual_primal_marked_group_density
#print axioms SK.clone_actual_primal_marked_group_normalized_test
#print axioms SK.clone_primal_marked_restricted_real_partition
#print axioms SK.clone_true_primal_marked_compensated_restricted_endpoint

#print axioms SK.clone_actual_primal_marked_group_moment_tail
