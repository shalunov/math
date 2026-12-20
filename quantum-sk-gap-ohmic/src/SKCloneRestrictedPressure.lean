module
public import SKCloneActualGroupUpper
public import SKPressureTail
public import SKLogBudget
public import SKWeightedVariance

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

section Gaussian
variable {P I : Type} [MeasurableSpace P] [Fintype I] {μ : Measure P} [IsProbabilityMeasure μ]

/-- The exact same constrained normalized Gaussian log partition is
square-integrable for bounded measurable fixed test and field loading. -/
theorem clone_log_ltwo {b : P→ℝ} {F : I→P→ℝ}
    (hb : Tame b) (hF : ∀ i,Tame (F i)) :
    MemLp (gLog μ b F 1 0) 2 (white I) := by
  obtain ⟨L,hL⟩ := hb.2
  choose M hM using fun i => (hF i).2
  have hm : MemLp (fun g : I→ℝ=>L+gCost M 1 0 g) 2 (white I) := by
    apply (memLp_const L).add
    unfold gCost
    simp only [Pi.one_apply,Pi.zero_apply,abs_one,one_mul,abs_zero,zero_mul,add_zero]
    exact memLp_finsetSum _ (fun i _=> (wcltwo i).abs.mul_const (M i))
  refine hm.mono' (g_z_m μ hb hF 1 0).log.aestronglyMeasurable ?_
  filter_upwards with g
  rw [Real.norm_eq_abs]
  apply log_expo_bound (score_tame hb hF 1 0 g)
  intro p
  apply (abs_add_le ..).trans
  exact add_le_add (hL p)
    (g_cost_cap hM (a:=1) (c:=0) (fun _=>le_rfl) (fun _=>le_rfl) g p)

end Gaussian

section Original
variable {n : ℕ} {R W : Type} [Fintype R] [Fintype W] {Γ β : ℝ}

def cloneRestrictedLoad (β : ℝ) (D : R×R→Kern) (ε : ℝ) (e : Bond n)
    (p : cloneExactGroupWindow (n:=n) β D ε) : ℝ :=
  ∑ a : R,clockCoeff β (p.1 a) e

def cloneRestrictedTest (β θ : ℝ) (D : R×R→Kern) (ε : ℝ) (r : W→R)
    (p : cloneExactGroupWindow (n:=n) β D ε) : ℝ :=
  (n:ℝ)*θ*clone_original_actual_empirical_moment β r p.1

def cloneRestrictedSamplePressure (Γ β θ : ℝ) (D : R×R→Kern) (ε : ℝ) (r : W→R)
    (g : Sample n) : ℝ :=
  (Real.log ((cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)).toReal) +
    gLog (cloneExactGroupPrior Γ β D ε) (cloneRestrictedTest (n:=n) β θ D ε r)
      (cloneRestrictedLoad β D ε) 1 0 g)/(n:ℝ)

theorem clone_restricted_load_tame (β : ℝ) (D : R×R→Kern) (ε : ℝ) (e : Bond n) :
    Tame (cloneRestrictedLoad (n:=n) β D ε e) := by
  apply tame_sum
  intro a
  exact pair_tame (f:=siteLoad β e) (r:=fun p : cloneExactGroupWindow (n:=n) β D ε=>p.1 a)
    (site_tame β e) ((measurable_pi_apply a).comp measurable_subtype_coe)

set_option linter.unusedSectionVars false in
theorem clone_restricted_test_tame (hn : 0<n) (β θ : ℝ) (D : R×R→Kern) (ε : ℝ)
    (r : W→R) : Tame (cloneRestrictedTest (n:=n) β θ D ε r) :=
  tame_mul (tame_const ((n:ℝ)*θ)) (pair_tame
    ⟨clone_empirical_moment_meas β r,1,clone_empirical_moment_cap hn β r⟩ measurable_subtype_coe)

theorem clone_restricted_score (β θ : ℝ) (D : R×R→Kern) (ε : ℝ) (r : W→R)
    (g : Sample n) (p : cloneExactGroupWindow (n:=n) β D ε) :
    gScore (cloneRestrictedTest β θ D ε r) (cloneRestrictedLoad β D ε) 1 0 g p =
      cloneGroupAction β g p.1 + (n:ℝ)*θ*clone_original_actual_empirical_moment β r p.1 := by
  rw [clone_group_linear_coeff]
  unfold gScore cloneRestrictedLoad cloneRestrictedTest linear
  simp only [Pi.one_apply,Pi.zero_apply,one_mul,zero_mul,add_zero]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _=>mul_comm _ _

theorem clone_restricted_real_partition (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (D : R×R→Kern) (ε θ : ℝ) (r : W→R)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) (g : Sample n) :
    Real.exp ((n:ℝ)*cloneRestrictedSamplePressure Γ β θ D ε r g) =
      ∫ p in cloneExactGroupWindow β D ε,
        Real.exp (cloneGroupAction β g p+(n:ℝ)*θ*clone_original_actual_empirical_moment β r p)
        ∂cloneFreeGroup n R Γ β := by
  have hQ := clone_exact_group_prior_prob hΓ hβ D ε hE
  have hU : IsProbabilityMeasure (freeLoops n Γ β) := free_prob hΓ hβ n
  have hP : IsProbabilityMeasure (cloneFreeGroup n R Γ β) := by
    unfold cloneFreeGroup
    infer_instance
  have ht := score_tame (clone_restricted_test_tame hn β θ D ε r)
    (clone_restricted_load_tame (n:=n) β D ε) 1 0 g
  have hz := expo_pos (μ:=cloneExactGroupPrior (n:=n) Γ β D ε) ht
  have hmass : 0 < (cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)).toReal :=
    ENNReal.toReal_pos hE (measure_ne_top _ _)
  unfold cloneRestrictedSamplePressure
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),Real.exp_add,Real.exp_log hmass]
  unfold gLog
  rw [Real.exp_log hz]
  unfold expoZ
  simp_rw [clone_restricted_score]
  rw [clone_exact_group_prior_integral Γ β D ε
    (fun p : R→History n=>Real.exp (cloneGroupAction β g p+
      (n:ℝ)*θ*clone_original_actual_empirical_moment β r p)),
    ← mul_assoc,mul_inv_cancel₀ hmass.ne',one_mul]

set_option maxHeartbeats 1000000 in
theorem clone_restricted_sample_ltwo (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (D : R×R→Kern) (ε θ : ℝ) (r : W→R)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) :
    MemLp (cloneRestrictedSamplePressure (n:=n) Γ β θ D ε r) 2 (disorder n) := by
  have hQ := clone_exact_group_prior_prob hΓ hβ D ε hE
  have hl := clone_log_ltwo (μ:=cloneExactGroupPrior (n:=n) Γ β D ε)
    (clone_restricted_test_tame hn β θ D ε r) (clone_restricted_load_tame (n:=n) β D ε)
  let c := Real.log ((cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)).toReal)
  have hLog : MemLp (gLog (cloneExactGroupPrior (n:=n) Γ β D ε)
      (cloneRestrictedTest β θ D ε r) (cloneRestrictedLoad β D ε) 1 0) 2 (disorder n) := hl
  have q := (memLp_const c : MemLp (fun _ : Sample n=>c) 2 (disorder n)).add hLog
  have eq : cloneRestrictedSamplePressure (n:=n) Γ β θ D ε r =
      fun g=>(c+gLog (cloneExactGroupPrior Γ β D ε)
        (cloneRestrictedTest β θ D ε r) (cloneRestrictedLoad β D ε) 1 0 g)*(n:ℝ)⁻¹ := by
    funext g
    rw [cloneRestrictedSamplePressure,div_eq_mul_inv]
  rw [eq]
  exact q.mul_const ((n:ℝ)⁻¹)

theorem clone_restricted_group_action_edge (hβ : 0<β) (x y : Sample n) (e : Bond n)
    (he : ∀ i,i≠e→x i=y i) (p : R→History n) :
    |cloneGroupAction β x p-cloneGroupAction β y p| ≤
      (Fintype.card R:ℝ)*(β/Real.sqrt (2*n))*|x e-y e| := by
  unfold cloneGroupAction
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ : R,β/Real.sqrt (2*n)*|x e-y e| :=
      Finset.sum_le_sum fun a _=>one_bond_change hβ x y e he (p a)
    _ = _ := by simp [mul_assoc]

theorem clone_restricted_pressure_edge (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (D : R×R→Kern) (ε θ : ℝ) (r : W→R)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) :
    EdgeBound (cloneRestrictedSamplePressure (n:=n) Γ β θ D ε r)
      ((Fintype.card R:ℝ)*(β/Real.sqrt (2*n))/(n:ℝ)) := by
  have hQ := clone_exact_group_prior_prob hΓ hβ D ε hE
  intro x y e he
  unfold cloneRestrictedSamplePressure
  rw [← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos (show (0:ℝ)<(n:ℝ) from Nat.cast_pos.mpr hn),div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold gLog
  apply log_expo_lip (score_tame (clone_restricted_test_tame hn β θ D ε r)
    (clone_restricted_load_tame (n:=n) β D ε) 1 0 x)
    (score_tame (clone_restricted_test_tame hn β θ D ε r)
      (clone_restricted_load_tame (n:=n) β D ε) 1 0 y)
  intro p
  rw [clone_restricted_score,clone_restricted_score,add_sub_add_right_eq_sub]
  exact clone_restricted_group_action_edge hβ x y e he p.1

/-- True restricted original d-replica normalized log pressure has
vanishing Gaussian disorder variance, with the physical d²β²/n
bound. No annealed-log substitution or independently sampled disorder. -/
theorem clone_restricted_pressure_variance (hΓ : 0≤Γ) (hβ : 0<β) (hn : 0<n)
    (D : R×R→Kern) (ε θ : ℝ) (r : W→R)
    (hE : cloneFreeGroup n R Γ β (cloneExactGroupWindow β D ε)≠0) :
    let f := cloneRestrictedSamplePressure (n:=n) Γ β θ D ε r
    (∫ g,(f g-∫ x,f x ∂disorder n)^2 ∂disorder n) ≤
      (Fintype.card R:ℝ)^2*β^2/(n:ℝ) := by
  intro f
  refine (independent_variance (clone_restricted_sample_ltwo hΓ hβ hn D ε θ r hE)
    (clone_restricted_pressure_edge hΓ hβ hn D ε θ r hE)).trans_eq ?_
  rw [div_pow,mul_pow,div_pow,Real.sq_sqrt (by positivity)]
  have h : (n:ℝ)≠0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

end Original
end SK
end
end
#print axioms SK.clone_log_ltwo
#print axioms SK.clone_restricted_score
#print axioms SK.clone_restricted_real_partition
#print axioms SK.clone_restricted_sample_ltwo
#print axioms SK.clone_restricted_group_action_edge
#print axioms SK.clone_restricted_pressure_edge
#print axioms SK.clone_restricted_pressure_variance
