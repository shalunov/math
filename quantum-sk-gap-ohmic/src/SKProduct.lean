module
public import SKPaths

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

open NormedSpace
variable {A : Type} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem telescoping (x y : A) {r : ℝ} (hr : 1 ≤ r) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (k : ℕ) :
    ‖x^k-y^k‖ ≤ r^k * (k * ‖x-y‖) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,pow_succ,
      show x^k * x - y^k * y = (x^k-y^k)*x + y^k*(x-y) by noncomm_ring]
    refine (norm_add_le _ _).trans ?_
    have u := (norm_mul_le (x^k-y^k) x).trans (mul_le_mul ih hx (norm_nonneg _) (by positivity))
    have v := (norm_mul_le (y^k) (x-y)).trans (mul_le_mul_of_nonneg_right
      ((norm_pow_le y k).trans (pow_le_pow_left₀ (norm_nonneg y) hy k)) (norm_nonneg _))
    have w : r^k * ‖x-y‖ ≤ r^k * ‖x-y‖ * r := le_mul_of_one_le_right (by positivity) hr
    refine (add_le_add u (v.trans w)).trans ?_
    push_cast
    exact le_of_eq (by ring)

theorem scaling : Tendsto (fun k : ℕ => (k : ℝ)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop,?_⟩
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact inv_ne_zero (by positivity)

omit [CompleteSpace A] [NormOneClass A] in
theorem tangent {F : ℝ → A} {a : A} (u : F 0 = 1) (d : HasDerivAt F a 0) :
    Tendsto (fun k : ℕ => (k : ℝ) • (F (k : ℝ)⁻¹ - 1)) atTop (𝓝 a) := by
  simpa only [Function.comp_def, zero_add, inv_inv,u] using
    (hasDerivAt_iff_tendsto_slope_zero.mp d).comp scaling

omit [CompleteSpace A] in
theorem bounded_step {F : ℝ → A} {a : A} (u : F 0 = 1) (d : HasDerivAt F a 0) :
    ∀ᶠ k : ℕ in atTop, ‖F (k : ℝ)⁻¹‖ ≤ Real.exp ((‖a‖+1)/k) := by
  filter_upwards [(tangent u d).norm.eventually (gt_mem_nhds (by linarith : ‖a‖ < ‖a‖+1)),
    eventually_gt_atTop 0] with k h hk
  have kp : 0 < (k : ℝ) := by positivity
  change ‖(k : ℝ) • (F (k : ℝ)⁻¹ - 1)‖ < ‖a‖+1 at h
  rw [norm_smul, Real.norm_of_nonneg kp.le,mul_comm] at h
  refine le_trans ?_ (Real.add_one_le_exp _)
  have z := (norm_sub_norm_le (F (k : ℝ)⁻¹) 1).trans (le_of_lt ((lt_div_iff₀ kp).mpr h))
  rw [norm_one] at z
  exact sub_le_iff_le_add.mp z

theorem product_formula [NormedAlgebra ℚ A] {F : ℝ → A} {a : A} (u : F 0 = 1) (d : HasDerivAt F a 0) :
    Tendsto (fun k : ℕ => F (k : ℝ)⁻¹ ^ k) atTop (𝓝 (exp a)) := by
  let G := fun t : ℝ => exp (t • a)
  have ug : G 0 = 1 := by simp [G]
  have dg : HasDerivAt G a 0 := by simpa [G] using hasDerivAt_exp_smul_const a (0 : ℝ)
  have lim := (((tangent u d).sub (tangent ug dg)).norm).const_mul (Real.exp (‖a‖ + 1))
  simp only [← smul_sub,sub_sub_sub_cancel_right,sub_self,norm_zero,mul_zero] at lim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [bounded_step u d,bounded_step ug dg,eventually_gt_atTop 0] with k hf hg hk
  have kp : 0 < (k : ℝ) := by positivity
  have he : G (k : ℝ)⁻¹ ^ k = exp a := by
    unfold G
    rw [← exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_inv_cancel₀ kp.ne',one_smul]
  have t := telescoping _ _ (Real.one_le_exp (by positivity)) hf hg k
  rw [he,← Real.exp_nat_mul, mul_div_cancel₀ _ kp.ne'] at t
  simpa only [norm_smul,Real.norm_of_nonneg kp.le] using t

end SK
end
end

#check SK.telescoping
#print axioms SK.telescoping
#check SK.scaling
#print axioms SK.scaling
#check SK.tangent
#print axioms SK.tangent
#check SK.bounded_step
#print axioms SK.bounded_step
#check SK.product_formula
#print axioms SK.product_formula
