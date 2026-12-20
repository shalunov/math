module

public import SKR102ActualMarkedTorusCompact
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral ProbabilityTheory
open scoped Topology RealInnerProductSpace
namespace SK
open SKPressureContact

private theorem r102_annealed_pair_meas {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (a : ℝ) (X : Kern) (n : ℕ) :
    Measurable (r102OriginalAnnealedPair hg hb a X n) := by
  exact (cross_joint n β).stronglyMeasurable.integral_prod_left.measurable

private theorem r102_actual_marked_pair_moment_exact {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β)
    (a : ℝ) (X J : Kern) (n : ℕ) :
    (∫ v,J v*r102OriginalAnnealedPair hg hb a X n v ∂clock2)=
      r102AnnealedPhaseMeanTest n Γ β a X J := by
  let μ := r102OriginalAnnealedPhase hg hb a X n
  let F := fun z : History n × (ℝ×ℝ)=>J z.2*crossQ β z.1 z.1 z.2
  have jM : Measurable (J : ℝ×ℝ→ℝ) := (Lp.stronglyMeasurable J).measurable
  have ht (p : History n) : |inner ℝ J (Qblock β p)|≤‖J‖ :=
    (abs_real_inner_le_norm ..).trans (mul_le_of_le_one_right (norm_nonneg _) (cross_unit ..))
  have jI : Integrable (J : ℝ×ℝ→ℝ) clock2 := (Lp.memLp J).integrable (by norm_num)
  have hI : Integrable F (μ.prod clock2) :=
    ((jI.norm.comp_snd μ)).mono' ((jM.comp measurable_snd).mul (cross_joint n β)).aestronglyMeasurable
      (ae_of_all _ (fun z=>by
        change ‖J z.2*crossQ β z.1 z.1 z.2‖≤‖J z.2‖
        rw [norm_mul,Real.norm_eq_abs (crossQ β z.1 z.1 z.2)]
        exact mul_le_of_le_one_right (norm_nonneg _) (cross_cap ..)))
  have hL : (∫ v,J v*r102OriginalAnnealedPair hg hb a X n v ∂clock2)=∫ z,F z ∂(μ.prod clock2) := by
    rw [integral_prod_symm F hI]
    apply integral_congr_ae
    refine ae_of_all _ (fun v=>?_ )
    change J v*(∫ p,crossQ β p p v ∂μ)=∫ p,J v*crossQ β p p v ∂μ
    rw [integral_const_mul]
  rw [hL,integral_prod F hI]
  have hEq (p : History n) : (∫ v,F (p,v) ∂clock2)=inner ℝ J (Qblock β p) :=
    (test_repr β J p).symm
  simp_rw [hEq]
  exact clone_integral_markov_comp (disorder n) (r102OriginalPhaseKernel hg hb a X)
    ⟨test_meas n β J,‖J‖,ht⟩

private theorem r102_actual_marked_pair_torus_cluster_is_optimizer
    {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) {K Y : Kern}
    (opt : Y∈optimizerSet β (physicalF Γ β) K)
    {φ : ℕ→ℕ} (hφ : Tendsto φ atTop atTop) (H : C(R102UnitCircle×R102UnitCircle,ℝ))
    (hu : TendstoUniformly (fun k v=>r102OriginalAnnealedPair hg hb (-(β^2/4))
      (shiftedMark (β^2/4) K Y) (φ k) (r102ClosedPairLinear v))
        (fun v=>H (r102ClosedPairMap v)) atTop) :
    (fun v : ℝ×ℝ=>H ((v.1:R102UnitCircle),(v.2:R102UnitCircle)))=ᵐ[clock2] Y := by
  let a := -(β^2/4)
  let X := shiftedMark (β^2/4) K Y
  let h := fun v : ℝ×ℝ=>H ((v.1:R102UnitCircle),(v.2:R102UnitCircle))
  have hm : Measurable h := (H.continuous.comp
    (((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_snd))).measurable
  have mlp : MemLp h 2 clock2 := MemLp.of_bound hm.aestronglyMeasurable ‖H‖
    (ae_of_all _ (fun v=>ContinuousMap.norm_coe_le_norm _ _))
  let Z := mlp.toLp h
  have limit : ∀ J : Kern,Tendsto (fun k=>r102AnnealedPhaseMeanTest (φ k) Γ β a X J) atTop
      (𝓝 (inner ℝ J Z)) := by
    intro J
    have jm : Measurable (J : ℝ×ℝ→ℝ) := (Lp.stronglyMeasurable J).measurable
    let q := fun k=>r102OriginalAnnealedPair hg hb a X (φ k)
    have ib : Integrable (fun v=>‖J v‖) clock2 := ((Lp.memLp J).integrable (by norm_num)).norm
    have bd (k : ℕ) : ∀ᵐ v ∂clock2,‖J v*q k v‖≤‖J v‖ := ae_of_all _
      (fun v=>by
        rw [norm_mul,Real.norm_eq_abs (q k v)]
        exact mul_le_of_le_one_right (norm_nonneg _) (r102_original_annealed_pair_bound hg hb a X (φ k) v))
    have ht : ∀ᵐ v ∂clock2,Tendsto (fun k=>J v*q k v) atTop (𝓝 (J v*h v)) := by
      filter_upwards [ae_clock] with v hv
      let z : R102ClosedPair := (⟨v.1,hv.1⟩,⟨v.2,hv.2⟩)
      exact (hu.tendsto_at z).const_mul (J v)
    have p := tendsto_integral_of_dominated_convergence (μ:=clock2)
      (fun v=>‖J v‖) (fun k=>(jm.mul (r102_annealed_pair_meas hg hb a X (φ k))).aestronglyMeasurable)
      ib bd ht
    have hj : inner ℝ J Z = ∫ v,J v*h v ∂clock2 := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [mlp.coeFn_toLp] with v hk
      rw [Real.inner_apply]
      change J v * Z v = J v * h v
      rw [hk]
    rw [hj]
    exact p.congr (fun k=>r102_actual_marked_pair_moment_exact hg hb a X J (φ k))
  have eq : Z=Y := r102_corrected_marked_cluster_matches_optimizer hg hb opt hφ limit
  exact mlp.coeFn_toLp.symm.trans (Filter.Eventually.of_forall fun v=>congrArg (fun W : Kern=>W v) eq)

/-- Removes the analytic stationarity receiver's continuous symmetric
 phase premise: every genuine original optimizer is exactly the AE
 representative of a sequential limit of its own corrected annealed
 physical pair means. No stationarity or positive-mode trace equality
 appears in this theorem. -/
theorem r102_original_genuine_marked_optimizer_continuous_torus
    {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) {K Y : Kern}
    (opt : Y∈optimizerSet β (physicalF Γ β) K) :
    ∃ H : C(R102UnitCircle×R102UnitCircle,ℝ),
      (∀ s t,H (s,t)=H (t,s)) ∧
      (fun v : ℝ×ℝ=>H ((v.1:R102UnitCircle),(v.2:R102UnitCircle)))=ᵐ[clock2] Y := by
  obtain ⟨φ,hφ,H,hSym,hU⟩ := r102_original_annealed_torus_compact hg hb (-(β^2/4))
    (shiftedMark (β^2/4) K Y)
  exact ⟨H,hSym,r102_actual_marked_pair_torus_cluster_is_optimizer hg hb opt hφ H hU⟩

/-- Strong exact consumer for the previous analytic stationarity
module: the only remaining new premise is its named same-model
finite pressure trace bound on actually present dense positive modes. -/
theorem r102_original_genuine_marked_optimizer_stationary_no_rep_premise
    {Γ β : ℝ} (hg : 0≤Γ) (hb : 0<β) {K Y : Kern}
    (hGen : CommonProbes β (physicalF Γ β) K)
    (opt : Y∈optimizerSet β (physicalF Γ β) K)
    (m : R102OriginalPresentModesWithFiniteTrace Γ β hb K) :
    ∃ F : C(R102UnitCircle,ℝ),
      (fun v : ℝ×ℝ=>F ((v.2:R102UnitCircle)-(v.1:R102UnitCircle)))=ᵐ[clock2] Y := by
  obtain ⟨H,hs,hY⟩ := r102_original_genuine_marked_optimizer_continuous_torus hg hb opt
  exact (r102_original_genuine_marked_optimizer_stationary_of_interval_trace hg hb hGen opt m H hY hs).2

#print axioms SK.r102_original_genuine_marked_optimizer_continuous_torus
#print axioms SK.r102_original_genuine_marked_optimizer_stationary_no_rep_premise
end SK

