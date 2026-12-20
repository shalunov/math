module
public import SKOneCircle

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

open SKPressureContact
variable {Γ β : ℝ} {F : Kern → ℝ} {K D : Kern}

theorem scale_deriv (β : ℝ) : HasDerivAt (circleScale β) (β^2/2) 1 := by
  unfold circleScale
  convert ((((hasDerivAt_id' (1:ℝ)).pow 2).const_mul (β^2)).div_const 4) using 1
  all_goals try rfl
  norm_num
  ring

theorem circle_error (hg : 0 ≤ Γ) (hb : 0 < β) {t M : ℝ}
    (p : ringState Γ β 1 K) (q : ringState Γ β t D)
    (l : ‖D-K‖ ≤ M * |t-1|) :
    |slope (ampLimit Γ β) 1 t - slope (circleScale β) 1 t * ‖K‖^2| ≤
    (circleScale β t + circleScale β 1)*M^2 * |t-1| +
      |slope (circleScale β) 1 t| * |‖D‖^2-‖K‖^2| := by
  have a := ring_comparison hg hb p q
  have b := ring_comparison hg hb q p
  rw [norm_sub_rev K D] at b
  let u := circleScale β t
  let v := circleScale β 1
  have hu : 0 ≤ u := by unfold u circleScale;positivity
  have hv : 0 ≤ v := by unfold v circleScale;positivity
  have j : ‖D-K‖^2 ≤ M^2 * |t-1|^2 := by
    rw [← mul_pow];exact pow_le_pow_left₀ (norm_nonneg _) l 2
  have y := mul_le_mul_of_nonneg_left j (add_nonneg hu hv)
  have c : |ampLimit Γ β t - ampLimit Γ β 1 - (u-v)*‖K‖^2| ≤
      (u+v)*M^2 * |t-1|^2 + |u-v| * |‖D‖^2-‖K‖^2| := by
    rw [← abs_mul,abs_le]
    change (u-v)*_ - u*_ ≤ _ at a
    change (v-u)*_ - v*_ ≤ _ at b
    constructor
    · linarith [mul_nonneg hv (sq_nonneg ‖D-K‖),abs_nonneg ((u-v)*(‖D‖^2-‖K‖^2))]
    · linarith [mul_nonneg hu (sq_nonneg ‖D-K‖),le_abs_self ((u-v)*(‖D‖^2-‖K‖^2))]
  rw [slope_def_field,slope_def_field,div_mul_eq_mul_div,← sub_div,abs_div,abs_div]
  refine (div_le_div_of_nonneg_right c (abs_nonneg _)).trans_eq ?_
  rw [add_div,div_mul_eq_mul_div, mul_div_assoc, sq |t-1|, mul_self_div_self]
  
theorem circle_derivative (hg : 0 ≤ Γ) (hb : 0 < β) {C : ℝ → Kern} {M : ℝ}
    (s : ∀ᶠ t in 𝓝 (1:ℝ), ringState Γ β t (C t) ∧ ‖C t-C 1‖ ≤ M * |t-1|) :
    HasDerivAt (ampLimit Γ β) (β^2/2 * ‖C 1‖^2) 1 := by
  have l : Tendsto C (𝓝 1) (𝓝 (C 1)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (s.mono fun _ h => h.2) ?_
    simpa using (((tendsto_id (x:=𝓝 (1:ℝ))).sub_const 1).abs.const_mul M)
  have j := (scale_deriv β).tendsto_slope
  have u := (scale_deriv β).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s:={(1:ℝ)}ᶜ))
  have r : Tendsto (fun t : ℝ => |t-1|) (𝓝[≠] 1) (𝓝 0) := by
    simpa using (((tendsto_id (x:=𝓝 (1:ℝ))).sub_const 1).abs.mono_left
      (nhdsWithin_le_nhds (s:={(1:ℝ)}ᶜ)))
  have d := (((u.add_const (circleScale β 1)).mul_const (M^2)).mul r).add
    (j.abs.mul ((((l.norm.pow 2).sub_const (‖C 1‖^2)).abs).mono_left nhdsWithin_le_nhds))
  have q : Tendsto (fun t => slope (ampLimit Γ β) 1 t - slope (circleScale β) 1 t * ‖C 1‖^2)
      (𝓝[≠] 1) (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ((s.filter_mono nhdsWithin_le_nhds).mono fun _ a => circle_error hg hb s.self_of_nhds.1 a.1 a.2) (by simpa using d)
  apply hasDerivAt_iff_tendsto_slope.mpr
  have b := q.add (j.mul_const (‖C 1‖^2))
  rw [zero_add] at b
  exact b.congr (fun _ => sub_add_cancel _ _)

-- REPORTS
end SK
end
end
#check SK.scale_deriv
#print axioms SK.scale_deriv
#check SK.circle_error
#print axioms SK.circle_error
#check SK.circle_derivative
#print axioms SK.circle_derivative
