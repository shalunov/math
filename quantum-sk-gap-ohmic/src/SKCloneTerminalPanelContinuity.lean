module
public import SKCloneActualTerminalTest
public import SKClonePowerRecursion

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset Micro
open scoped NNReal ENNReal Classical BigOperators BoundedContinuousFunction
namespace SK

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {M A B : Ω→ℝ} {cM cA cB : ℝ}

theorem clone_bounded_bias_integral_continuous
    (hM : Measurable M) (hA : Measurable A) (hB : Measurable B)
    (hMc : ∀ p,|M p|≤cM) (hAc : ∀ p,|A p|≤cA) (hBc : ∀ p,|B p|≤cB) :
    Continuous (fun y : ℝ=>∫ p,Real.exp (y*M p+A p)*B p ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let F := fun (y : ℝ) p=>Real.exp (y*M p+A p)*B p
  let C := Real.exp ((|x|+1)*cM+cA)*cB
  refine continuousAt_of_dominated (F:=F) (bound:=fun _=>C)
    (Eventually.of_forall fun y=>((((measurable_const.mul hM).add hA).exp).mul hB).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    have hy' : |y-x|<1 := by simpa [Real.dist_eq] using hy
    have hY : |y|≤|x|+1 := by
      have h := abs_add_le (y-x) x
      rw [sub_add_cancel] at h
      linarith
    refine ae_of_all _ fun p=>?_
    have h₁ : y*M p ≤ (|x|+1)*cM := by
      calc
        _ ≤ |y*M p| := le_abs_self _
        _ = |y| * |M p| := abs_mul _ _
        _ ≤ _ := mul_le_mul hY (hMc p) (abs_nonneg _) (by positivity)
    have h₂ : A p≤cA := (le_abs_self _).trans (hAc p)
    change ‖Real.exp (y*M p+A p)*B p‖≤C
    rw [Real.norm_eq_abs,abs_mul,Real.abs_exp]
    exact mul_le_mul (Real.exp_le_exp.mpr (add_le_add h₁ h₂)) (hBc p)
      (abs_nonneg _) (Real.exp_pos _).le
  · exact ae_of_all _ fun p=>((Real.continuous_exp.comp ((continuous_id.mul_const (M p)).add_const (A p))).mul_const
      (B p)).continuousAt

theorem clone_bounded_bias_partition_integrable
    (hM : Measurable M) (hA : Measurable A)
    (hMc : ∀ p,|M p|≤cM) (hAc : ∀ p,|A p|≤cA) (y : ℝ) :
    Integrable (fun p=>Real.exp (y*M p+A p)) μ := by
  refine Integrable.of_bound
    (((measurable_const.mul hM).add hA).exp).aestronglyMeasurable
    (Real.exp (|y| * cM+cA)) (ae_of_all _ fun p=>?_ )
  rw [Real.norm_eq_abs,Real.abs_exp,Real.exp_le_exp]
  have h₁ : y*M p≤|y| * cM := by
    refine (le_abs_self (y*M p)).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hMc p) (abs_nonneg y)
  exact add_le_add h₁ ((le_abs_self _).trans (hAc p))

theorem clone_bounded_tilt_test_continuous
    (hM : Measurable M) (hA : Measurable A) (hB : Measurable B)
    (hMc : ∀ p,|M p|≤cM) (hAc : ∀ p,|A p|≤cA) (hBc : ∀ p,|B p|≤cB) :
    Continuous (fun y : ℝ=>∫ p,B p ∂μ.tilted (fun p=>y*M p+A p)) := by
  have eq (y : ℝ) :
      (∫ p,B p ∂μ.tilted (fun p=>y*M p+A p)) =
      (∫ p,Real.exp (y*M p+A p)*B p ∂μ)/(∫ p,Real.exp (y*M p+A p) ∂μ) := by
    rw [integral_tilted,← integral_div]
    apply integral_congr_ae
    exact ae_of_all _ (fun p=>by simp [smul_eq_mul,div_eq_mul_inv,mul_right_comm])
  simp_rw [eq]
  have hpos (y : ℝ) : 0<(∫ p,Real.exp (y*M p+A p) ∂μ) := by
    apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun _=>(Real.exp_pos _).le))
        (clone_bounded_bias_partition_integrable hM hA hMc hAc y)).mpr
    rw [show Function.support (fun p=>Real.exp (y*M p+A p)) = Set.univ from
      Set.eq_univ_of_forall (fun p=>(Real.exp_pos _).ne'),measure_univ]
    exact zero_lt_one
  apply (clone_bounded_bias_integral_continuous hM hA hB hMc hAc hBc).div _ (fun y=>(hpos y).ne')
  simpa only [mul_one] using
    (clone_bounded_bias_integral_continuous (μ:=μ) hM hA (measurable_const (a:=(1:ℝ)))
      hMc hAc (cB:=1) (fun _=>by norm_num))

variable {Γ β : ℝ} {I : Type} [Fintype I]

set_option maxHeartbeats 800000 in
/-- A bounded measurable mixed test of all actual terminal rails
has a continuous expectation under their common real split bias.
This does not require weak continuity of the entire tape law in a
separately chosen topology. -/
theorem clone_original_terminal_panel_continuous (hΓ : 0≤Γ) (hβ : 0<β)
    (X : Kern) (T : ℝ) (F : (I→History 1)→ℝ) (hF : Measurable F)
    {C : ℝ} (hCap : ∀ p,|F p|≤C) :
    Continuous (fun y : ℝ=>∫ p,F p
      ∂Measure.pi (fun _ : I=>cloneOriginalTerminalKernel hΓ hβ X T y)) := by
  have := free_prob hΓ hβ 1
  let m := timeMean β (0:Fin 1)
  let a : History 1→ℝ := localMark β X
  let v := β^2*T
  let f (y : ℝ) (p : History 1) := ScalarCascade.cloneTerminalAction m a v y p
  let M (p : I→History 1) := ∑ i,m (p i)
  let A (p : I→History 1) := ∑ i,f 0 (p i)
  let μ := freeLoops 1 Γ β
  obtain ⟨B,hB⟩ := (local_tilt_tame β X 1).2
  have hm : Measurable m := (mean_tame β (0:Fin 1)).1
  have ha : Measurable a := (local_tilt_tame β X 1).1
  have hmc (p : History 1) : |m p|≤1 := mean_abs β (0:Fin 1) p
  have hM : Measurable M := Finset.measurable_fun_sum _ fun i _=>hm.comp (measurable_pi_apply i)
  have hA : Tame A := tame_sum (fun i=>pair_tame (clone_actual_single_terminal_tame β X T 0) (measurable_pi_apply i))
  obtain ⟨hAmeas,C',hAc⟩ := hA
  have hMc (p : I→History 1) : |M p|≤Fintype.card I := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    simpa using Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset I))=>hmc (p i))
  have eq (y : ℝ) :
      Measure.pi (fun _ : I=>cloneOriginalTerminalKernel hΓ hβ X T y) =
      (Measure.pi (fun _ : I=>μ)).tilted (fun p=>y*M p+A p) := by
    change Measure.pi (fun _ : I=>μ.tilted (f y))=_
    have hf : Measurable (f y) :=
      (ScalarCascade.clone_terminal_action_meas hm ha v).comp (measurable_const.prodMk measurable_id)
    have hi : Integrable (fun p=>Real.exp (f y p)) μ :=
      ScalarCascade.terminal_param_integrable hm ha hmc hB v y
    have hπ : Measure.pi (fun _ : I=>μ.tilted (f y)) =
        (Measure.pi (fun _ : I=>μ)).tilted (fun p=>∑ i,f y (p i)) :=
      (clone_split_normalized_tilt (μ:=μ) (fun _ : I=>f y) (fun _=>hf) (fun _=>hi)).symm
    refine hπ.trans ?_
    congr 1
    funext p
    change (∑ i,f y (p i))=y*(∑ i,m (p i)) + ∑ i,f 0 (p i)
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _=>by unfold f ScalarCascade.cloneTerminalAction; ring
  simp_rw [eq]
  exact clone_bounded_tilt_test_continuous hM hAmeas hF hMc hAc hCap

end SK
end
end
#print axioms SK.clone_original_terminal_panel_continuous
