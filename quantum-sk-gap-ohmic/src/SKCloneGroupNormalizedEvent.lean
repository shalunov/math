module
public import SKCloneFiniteTauUpper
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

section Product
variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

set_option linter.unusedSectionVars false in
theorem clone_box_indicator_product (s : I→Set Ω) (f : I→Ω→ℝ≥0∞) (x : I→Ω) :
    (Set.univ.pi s).indicator (fun x=>∏ i,f i (x i)) x =
      ∏ i,(s i).indicator (f i) (x i) := by
  classical
  by_cases h : ∀ i,x i∈s i
  · rw [Set.indicator_of_mem (Set.mem_univ_pi.mpr h)]
    exact Finset.prod_congr rfl fun i _=>(Set.indicator_of_mem (h i) (f i)).symm
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hx : x∉Set.univ.pi s := fun e=>hi (Set.mem_univ_pi.mp e i)
    rw [Set.indicator_of_notMem hx]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (f i))).symm

theorem clone_pi_normalized_density (f : I→Ω→ℝ≥0∞)
    (hf : ∀ i,Measurable (f i)) (hi : ∀ i,IsProbabilityMeasure (μ.withDensity (f i))) :
    Measure.pi (fun i=>μ.withDensity (f i)) =
      (Measure.pi (fun _ : I=>μ)).withDensity (fun x=>∏ i,f i (x i)) := by
  have hdom (i : I) : SigmaFinite (μ.withDensity (f i)) := by
    have e := hi i
    infer_instance
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [clone_box_indicator_product s f]
  let X := fun i (x : I→Ω)=>(s i).indicator (f i) (x i)
  have hm i : Measurable ((s i).indicator (f i)) := (hf i).indicator (hs i)
  have hX : iIndepFun X (Measure.pi (fun _ : I=>μ)) :=
    iIndepFun_pi (μ:=fun _ : I=>μ) (X:=fun i=>(s i).indicator (f i))
      (fun i=>(hm i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ X hX
    (fun i=>(hm i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  unfold X
  rw [(measurePreserving_eval (fun _ : I=>μ) i).lintegral_comp (hm i),
    lintegral_indicator (hs i),withDensity_apply _ (hs i)]

end Product

section Actual
variable {n : ℕ} {R W : Type} [Fintype R] [Fintype W]

def cloneGroupDensity (Γ β : ℝ) (g : Sample n) (p : R→History n) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (cloneGroupAction β g p)/(markedZ Γ β 0 g)^Fintype.card R)

theorem clone_group_density_meas (Γ β : ℝ) (g : Sample n) :
    Measurable (cloneGroupDensity (R:=R) Γ β g) := by
  unfold cloneGroupDensity cloneGroupAction
  have h (r : R) : Measurable fun p : R→History n=>Gaction β g (p r) :=
    (G_meas β g).comp (measurable_pi_apply r)
  exact (((Finset.measurable_fun_sum _ (fun r _=>h r)).exp).div_const _).ennreal_ofReal

/-- Exact same-disorder group density relative to the literal
    product of the original free loops, with full Z^d divisor. -/
theorem clone_actual_group_density {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) (g : Sample n) :
    Measure.pi (fun _ : R=>gibbsLoops (energy g) Γ β) =
      (cloneFreeGroup n R Γ β).withDensity (cloneGroupDensity Γ β g) := by
  have hP : IsProbabilityMeasure (freeLoops n Γ β) := free_prob hΓ hβ n
  have hG : IsProbabilityMeasure (gibbsLoops (energy g) Γ β) := gibbs_probability _ hΓ hβ.le
  let Z := markedZ Γ β 0 g
  have hZ : 0<Z := volume_pos hΓ hβ 1 0 0 g
  let f := fun p : History n=>ENNReal.ofReal (Real.exp (Gaction β g p)/Z)
  have hm : Measurable f := ((G_meas β g).exp.div_const _).ennreal_ofReal
  have hd : (freeLoops n Γ β).withDensity f=gibbsLoops (energy g) Γ β := by
    have hh := physical_tilt hΓ hβ g
    rw [free_partition n Γ β,← marked_zero hΓ hβ g] at hh
    have e : f = ENNReal.ofReal Z⁻¹ • expG β g := by
      funext p
      unfold f expG
      rw [Pi.smul_apply,smul_eq_mul,div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]
    rw [e,withDensity_smul _ (expG_meas β g),hh,smul_smul,← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le),
      inv_mul_cancel₀ hZ.ne',ENNReal.ofReal_one,one_smul]
  have h := clone_pi_normalized_density (I:=R) (μ:=freeLoops n Γ β) (fun _=>f)
    (fun _=>hm) (fun _=>hd.symm ▸ hG)
  simp only [hd] at h
  rw [h]
  unfold cloneFreeGroup
  congr 1
  funext p
  unfold f cloneGroupDensity cloneGroupAction
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _=> div_nonneg (Real.exp_pos _).le hZ.le),Finset.prod_div_distrib,
    ← Real.exp_sum,Finset.prod_const]
  simp [Z]

def cloneActualGroupPartition (Γ β θ : ℝ) (g : Sample n) (r : W→R)
    (E : Set (R→History n)) : ℝ≥0∞ :=
  ∫⁻ p in E, ENNReal.ofReal (Real.exp (cloneGroupAction β g p+
    (n:ℝ)*θ*clone_original_actual_empirical_moment β r p)) ∂cloneFreeGroup n R Γ β

/-- Exact original Gibbs normalized constrained exponential moment.
    Its `Z^d` divisor is the true original disorder-specific one;
    it is not moved outside the expectation over disorder. -/
theorem clone_actual_group_normalized_test {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (g : Sample n) (r : W→R) (θ : ℝ) {E : Set (R→History n)} (hE : MeasurableSet E) :
    (∫⁻ p in E, ENNReal.ofReal (Real.exp ((n:ℝ)*θ*clone_original_actual_empirical_moment β r p))
      ∂Measure.pi (fun _ : R=>gibbsLoops (energy g) Γ β)) =
      ENNReal.ofReal (((markedZ Γ β 0 g)^Fintype.card R)⁻¹) *
        cloneActualGroupPartition Γ β θ g r E := by
  have hZ : 0<markedZ Γ β 0 g := volume_pos hΓ hβ 1 0 0 g
  have ht : Measurable (fun p : R→History n=>
      ENNReal.ofReal (Real.exp ((n:ℝ)*θ*clone_original_actual_empirical_moment β r p))) :=
    ((measurable_const.mul (clone_empirical_moment_meas β r)).exp).ennreal_ofReal
  rw [clone_actual_group_density hΓ hβ g,
    setLIntegral_withDensity_eq_lintegral_mul₀ (clone_group_density_meas Γ β g).aemeasurable
      ht.aemeasurable hE]
  unfold cloneActualGroupPartition
  rw [← lintegral_const_mul']
  · apply lintegral_congr
    intro p
    simp only [Pi.mul_apply,cloneGroupDensity]
    rw [Real.exp_add,div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hZ.le _)),
      ENNReal.ofReal_mul (Real.exp_pos _).le,mul_assoc]
  · exact ENNReal.ofReal_ne_top

/-- Actual finite upper mixed-moment tail on the selected group
    window. The original Z^d divisor is at the identical disorder
    sample g. Any finite-volume log pressure bound on the literal
    numerator therefore controls the true physical event. -/
theorem clone_actual_group_moment_tail {Γ β θ : ℝ} (hΓ : 0≤Γ) (hβ : 0<β) (hθ : 0≤θ)
    (g : Sample n) (r : W→R) (b : ℝ) {E : Set (R→History n)} (hE : MeasurableSet E) :
    Measure.pi (fun _ : R=>gibbsLoops (energy g) Γ β)
        (E ∩ {p | b<clone_original_actual_empirical_moment β r p}) ≤
      ENNReal.ofReal (Real.exp (-(n:ℝ)*θ*b)) *
        (ENNReal.ofReal (((markedZ Γ β 0 g)^Fintype.card R)⁻¹) *
          cloneActualGroupPartition Γ β θ g r E) := by
  let ν := Measure.pi (fun _ : R=>gibbsLoops (energy g) Γ β)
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
      rw [clone_actual_group_normalized_test hΓ hβ g r θ hE]

end Actual
end SK
end
end
#print axioms SK.clone_actual_group_density
#print axioms SK.clone_actual_group_normalized_test

#print axioms SK.clone_actual_group_moment_tail
