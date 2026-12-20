module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import SKClonePrimalMarkedPressureComparison
public import SKClonePressureTailConcentration

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped NNReal ENNReal Classical BigOperators
namespace SK
set_option maxHeartbeats 1300000
variable {n : ℕ} {R W : Type} [Fintype R] [Fintype W] {Γ β θ : ℝ}

theorem clone_primal_marked_restricted_sample_meas (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (K : Kern) (D : R×R→Kern) (ε θ : ℝ) (r : W→R)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) :
    Measurable (clonePrimalMarkedRestrictedPressure (n:=n) Γ β θ K D ε r) := by
  have hQ := clone_exact_group_prior_prob hΓ hβ D ε hE
  unfold clonePrimalMarkedRestrictedPressure
  exact (measurable_const.add (g_z_m _
    (clone_primal_marked_restricted_test_tame hn β θ K D ε r)
    (clone_restricted_load_tame (n:=n) β D ε) 1 0).log).div_const _

theorem clone_primal_marked_restricted_pressure_chebyshev (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (K : Kern) (D : R×R→Kern) (ε θ : ℝ) (r : W→R) {τ : ℝ} (hτ : 0<τ)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) :
    let f := clonePrimalMarkedRestrictedPressure (n:=n) Γ β θ K D ε r
    (disorder n).real {g | τ≤|f g-∫ x,f x ∂disorder n|} ≤
      (Fintype.card R:ℝ)^2*β^2/(n:ℝ)/τ^2 := by
  intro f
  have hf : MemLp f 2 (disorder n) := clone_primal_marked_restricted_sample_ltwo hΓ hβ hn K D ε θ r hE
  exact clone_squared_markov (hf.sub (memLp_const _)) hτ
    (clone_primal_marked_restricted_pressure_variance hΓ hβ hn K D ε θ r hE)

theorem clone_primal_marked_restricted_actual_null (hΓ : 0≤Γ) (hβ : 0<β) (K : Kern) (g : Sample n)
    {A : Set (R→History n)} (hA : cloneFreeGroup n R Γ β A=0) :
    Measure.pi (fun _ : R=>clonePanelMarked Γ β 0 K g) A=0 := by
  rw [clone_actual_primal_marked_group_density hΓ hβ K g]
  exact withDensity_absolutelyContinuous _ _ hA

theorem clone_primal_marked_restricted_partition_enreal (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (K : Kern) (D : R×R→Kern) (ε θ : ℝ) (r : W→R)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) (g : Sample n) :
    clonePrimalMarkedGroupPartition Γ β θ K g r (cloneExactGroupWindow β D ε) =
      ENNReal.ofReal (Real.exp ((n:ℝ)*clonePrimalMarkedRestrictedPressure Γ β θ K D ε r g)) := by
  rw [clone_primal_marked_restricted_real_partition hΓ hβ hn K D ε θ r hE g]
  unfold clonePrimalMarkedGroupPartition
  have hU : IsProbabilityMeasure (freeLoops n Γ β) := free_prob hΓ hβ n
  have hP : IsProbabilityMeasure (cloneFreeGroup n R Γ β) := by
    unfold cloneFreeGroup
    infer_instance
  let f := fun p : R→History n=>clonePrimalMarkedGroupAction β K g p+
    (n:ℝ)*θ*clone_original_actual_empirical_moment β r p
  have hg : Tame (fun p : History n=>Gaction β g p) := ⟨G_meas β g,β*sizeD (energy g),G_bound hβ g⟩
  have ht : Tame (fun p : R→History n=>clone_original_actual_empirical_moment β r p) :=
    ⟨clone_empirical_moment_meas β r,1,clone_empirical_moment_cap hn β r⟩
  have hf : Tame f := tame_add
    (tame_add (tame_sum fun a=>pair_tame hg (measurable_pi_apply a))
      (tame_sum fun a=>pair_tame (local_tilt_tame β K n) (measurable_pi_apply a)))
    (tame_mul (tame_const ((n:ℝ)*θ)) ht)
  have hi : Integrable (fun p=>Real.exp (f p)) (cloneFreeGroup n R Γ β) :=
    tame_int (tame_exp hf)
  exact (ofReal_integral_eq_lintegral_ofReal hi.restrict
    (ae_of_all _ (fun _=>(Real.exp_pos _).le))).symm

theorem clone_actual_primal_marked_group_weighted_tail (hΓ : 0≤Γ) (hβ : 0<β)
    (K : Kern) (g : Sample n) (r : W→R) (b : ℝ) {E U : Set (R→History n)} (hE : MeasurableSet E)
    (hU : MeasurableSet U) (hSign : ∀ p∈U,θ*b≤θ*clone_original_actual_empirical_moment β r p) :
    Measure.pi (fun _ : R=>clonePanelMarked Γ β 0 K g) (E∩U) ≤
      ENNReal.ofReal (Real.exp (-(n:ℝ)*θ*b)) *
        (ENNReal.ofReal (((markedZ Γ β K g)^Fintype.card R)⁻¹) *
          clonePrimalMarkedGroupPartition Γ β θ K g r E) := by
  let ν := Measure.pi (fun _ : R=>clonePanelMarked Γ β 0 K g)
  let f := fun p : R→History n=>ENNReal.ofReal (Real.exp ((n:ℝ)*θ*clone_original_actual_empirical_moment β r p))
  let q := ENNReal.ofReal (Real.exp (-(n:ℝ)*θ*b))
  calc
    ν (E∩U) = ∫⁻ p in E∩U, (1:ℝ≥0∞) ∂ν := by simp
    _ ≤ ∫⁻ p in E∩U, q*f p ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hE.inter hU)] with p hp
      rw [show (1:ℝ≥0∞)=ENNReal.ofReal (Real.exp 0) by simp]
      unfold q f
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left (hSign p hp.2) (Nat.cast_nonneg n : (0:ℝ)≤n)]))
    _ ≤ ∫⁻ p in E, q*f p ∂ν := lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl
    _ = _ := by
      rw [lintegral_const_mul' q f (ENNReal.ofReal_ne_top)]
      unfold f ν
      rw [clone_actual_primal_marked_group_normalized_test hΓ hβ K g r θ hE]

theorem clone_primal_marked_signed_sample_gap (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (K : Kern) (r : W→R) (D : R×R→Kern) (ε b η : ℝ) (g : Sample n)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0)
    {U : Set (R→History n)} (hU : MeasurableSet U)
    (hSign : ∀ p∈U,θ*b≤θ*clone_original_actual_empirical_moment β r p)
    (hGap : clonePrimalMarkedRestrictedPressure Γ β θ K D ε r g -
      (Fintype.card R:ℝ)*samplePressure Γ β 1 0 g K-θ*b≤-η) :
    Measure.pi (fun _ : R=>clonePanelMarked Γ β 0 K g) (cloneExactGroupWindow β D ε∩U) ≤
      ENNReal.ofReal (Real.exp (-(n:ℝ)*η)) := by
  have hZ : 0<markedZ Γ β K g := volume_pos hΓ hβ 1 0 K g
  have hd : ((markedZ Γ β K g)^Fintype.card R)⁻¹ =
      Real.exp (-(n:ℝ)*((Fintype.card R:ℝ)*samplePressure Γ β 1 0 g K)) := by
    unfold samplePressure
    change ((markedZ Γ β K g)^Fintype.card R)⁻¹ =
      Real.exp (-(n:ℝ)*((Fintype.card R:ℝ)*(Real.log (markedZ Γ β K g)/(n:ℝ))))
    rw [show -(n:ℝ)*((Fintype.card R:ℝ)*(Real.log (markedZ Γ β K g)/(n:ℝ))) =
      -((Fintype.card R:ℝ)*Real.log (markedZ Γ β K g)) by
        have h : (n:ℝ)≠0:=Nat.cast_ne_zero.mpr hn.ne'
        field_simp,
      Real.exp_neg,Real.exp_nat_mul,Real.exp_log hZ]
  have he := clone_actual_primal_marked_group_weighted_tail hΓ hβ K g r b
    (clone_exact_group_window_meas β D ε) hU hSign
  rw [clone_primal_marked_restricted_partition_enreal hΓ hβ hn K D ε θ r hE g,hd,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add,← Real.exp_add] at he
  refine he.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  nlinarith only [mul_le_mul_of_nonneg_left hGap (Nat.cast_nonneg n : (0:ℝ)≤n)]
theorem clone_primal_marked_signed_annealed_fiber_tail (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (K : Kern) (r : W→R) (D : R×R→Kern) (ε b η : ℝ) {τ : ℝ} (hτ : 0<τ)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0)
    {U : Set (R→History n)} (hU : MeasurableSet U)
    (hSign : ∀ p∈U,θ*b≤θ*clone_original_actual_empirical_moment β r p) :
    let F := clonePrimalMarkedRestrictedPressure (n:=n) Γ β θ K D ε r
    let f := fun g : Sample n=>samplePressure Γ β 1 0 g K
    let B := cloneExactGroupWindow β D ε ∩ U
    (∫ g,F g ∂disorder n)-(Fintype.card R:ℝ)*(∫ g,f g ∂disorder n)-θ*b+
      ((Fintype.card R:ℝ)+1)*τ≤-η →
    (∫ g : Sample n,
      (Measure.pi (fun _ : R=>clonePanelMarked Γ β 0 K g)).real B ∂disorder n) ≤
      Real.exp (-(n:ℝ)*η) + ((Fintype.card R:ℝ)^2+1)*β^2/(n:ℝ)/τ^2 := by
  intro F f B hGap
  let A₁ := {g : Sample n | τ≤|F g-∫ x,F x ∂disorder n|}
  let A₀ := {g : Sample n | τ≤|f g-∫ x,f x ∂disorder n|}
  let A := A₁ ∪ A₀
  let c := Real.exp (-(n:ℝ)*η)
  have hm := clone_primal_marked_restricted_sample_meas hΓ hβ hn K D ε θ r hE
  have hf : Measurable f := ((volume_meas hΓ hβ n 1 0 K).log).div_const _
  have hA₁ : MeasurableSet A₁ := measurableSet_le measurable_const ((hm.sub measurable_const).abs)
  have hA₀ : MeasurableSet A₀ := measurableSet_le measurable_const ((hf.sub measurable_const).abs)
  have hA : MeasurableSet A := hA₁.union hA₀
  have hB : MeasurableSet B := (clone_exact_group_window_meas β D ε).inter
    hU
  let p (g : Sample n) := (Measure.pi (fun _ : R=>clonePanelMarked Γ β 0 K g)).real B
  have hpM : Measurable p := by
    have h := clone_site_actual_product_measure_meas (R:=R) (n:=n) hΓ hβ 0 K
    unfold p Measure.real
    exact ((Measure.measurable_coe hB).comp h).ennreal_toReal
  have hp1 (g : Sample n) : p g≤1 := by
    have hν := clone_panel_marked_probability hΓ hβ 0 K g
    have hν' : ∀ _ : R,IsProbabilityMeasure (clonePanelMarked Γ β 0 K g) := fun _=>hν
    exact measureReal_le_one
  have hpI : Integrable p (disorder n) := (integrable_const (1:ℝ)).mono' hpM.aestronglyMeasurable
    (ae_of_all _ (fun g=>by rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg];exact hp1 g))
  have hGood (g : Sample n) (hg : g∉A) : p g≤c := by
    have h₁ : |F g-∫ x,F x ∂disorder n|<τ := lt_of_not_ge (fun p=>hg (Or.inl p))
    have h₀ : |f g-∫ x,f x ∂disorder n|<τ := lt_of_not_ge (fun p=>hg (Or.inr p))
    have hG : F g-(Fintype.card R:ℝ)* f g-θ*b≤-η := by
      have hL := (abs_lt.mp h₀).1
      have hR := (abs_lt.mp h₁).2
      have hd : 0≤(Fintype.card R:ℝ) := Nat.cast_nonneg _
      nlinarith only [mul_le_mul_of_nonneg_left hL.le hd,hR,hGap]
    have hν := clone_panel_marked_probability hΓ hβ 0 K g
    have hν' : ∀ _ : R,IsProbabilityMeasure (clonePanelMarked Γ β 0 K g) := fun _=>hν
    unfold p c Measure.real
    exact ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).mp
      (clone_primal_marked_signed_sample_gap (θ:=θ) hΓ hβ hn K r D ε b η g hE hU hSign hG))
  have hpBound (g : Sample n) : p g≤c+A.indicator (fun _=>(1:ℝ)) g := by
    by_cases h : g∈A
    · rw [indicator_of_mem h]
      exact (hp1 g).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    · rw [indicator_of_notMem h,add_zero]
      exact hGood g h
  have he : (∫ g,p g ∂disorder n)≤c+(disorder n).real A := by
    have hi : Integrable (fun g : Sample n=>c+A.indicator (fun _=>(1:ℝ)) g) (disorder n) := (integrable_const c).add ((integrable_const (1:ℝ)).indicator hA)
    have he := integral_mono hpI hi hpBound
    rw [integral_add (f:=fun _=>c) (g:=A.indicator (fun _=>(1:ℝ))) (integrable_const _)
      ((integrable_const _).indicator hA),integral_const,probReal_univ,one_smul,
      integral_indicator_const _ hA,smul_eq_mul,mul_one] at he
    exact he
  refine he.trans (add_le_add (show c≤Real.exp (-(n:ℝ)*η) from le_rfl) ?_)
  have hb₁ := clone_primal_marked_restricted_pressure_chebyshev hΓ hβ hn K D ε θ r hτ hE
  have hb₀ := clone_squared_markov ((volume_ltwo hΓ hβ n 1 0 K).sub (memLp_const _)) hτ
    (finite_variance hΓ hβ hn 0 K)
  have ha := (measureReal_union_le A₁ A₀).trans (add_le_add hb₁ hb₀)
  exact ha.trans_eq (by ring)

end SK
end
end
#print axioms SK.clone_primal_marked_signed_sample_gap
#print axioms SK.clone_primal_marked_signed_annealed_fiber_tail
