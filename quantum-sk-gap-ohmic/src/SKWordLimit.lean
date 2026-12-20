module
public import SKWordPeak

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

open NormedSpace
theorem scaled_power (X : SpinMat n) (p k : ℕ) :
    exp ((k:ℝ)⁻¹ • X) ^ p = exp (((p:ℝ)/k) • X) := by
  erw [← exp_nsmul p ((k:ℝ)⁻¹ • X),← Nat.cast_smul_eq_nsmul ℝ,smul_smul,div_eq_mul_inv]
  rfl

theorem real_trace_limit {F : ℕ → SpinMat n} {B : SpinMat n}
    (h : Tendsto F atTop (𝓝 B)) :
    Tendsto (fun k => realTr (F k)) atTop (𝓝 (realTr B)) :=
  (Complex.continuous_re.tendsto _).comp (trace_limit h)

theorem trace_dyadic (X : SpinMat n) {a : ℝ} (ha : a ∈ Set.Icc 0 2) :
    realTr (exp (a • X) * exp ((2-a) • star X)) ≤ realTr (exp (star X + X)) := by
  let p := fun k : ℕ => ⌊a*k⌋₊
  let q := fun k : ℕ => k+k-p k
  have pk (k : ℕ) : p k ≤ k+k := by
    refine (Nat.floor_mono (show a*k ≤ ((k+k:ℕ) : ℝ) by
      push_cast; nlinarith [ha.2, Nat.cast_nonneg (α := ℝ) k])).trans ?_
    rw [Nat.floor_natCast]
  have u : Tendsto (fun k : ℕ => (p k:ℝ)/k) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha.1).comp tendsto_natCast_atTop_atTop
  have v : Tendsto (fun k : ℕ => (q k:ℝ)/k) atTop (𝓝 (2-a)) := by
    refine (tendsto_const_nhds.sub u).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [q,Nat.cast_sub (pk k),Nat.cast_add]
    field_simp
    ring
  have l := real_trace_limit (((exp_continuous.tendsto _).comp (u.smul (tendsto_const_nhds (x := X)))).mul
    ((exp_continuous.tendsto _).comp (v.smul (tendsto_const_nhds (x := star X)))))
  let F := fun t : ℝ => exp (t • star X) * exp (t • X)
  have d : HasDerivAt F (star X + X) 0 := by
    simpa [F] using! (hasDerivAt_exp_smul_const (star X) (0:ℝ)).mul
      (hasDerivAt_exp_smul_const X (0:ℝ))
  have r := real_trace_limit (product_formula (by simp [F]) d)
  have t := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  apply le_of_tendsto_of_tendsto' (l.comp t) (r.comp t)
  intro j
  let k : ℕ := 2^j
  have w := two_color (exp ((k:ℝ)⁻¹ • X)) j (p k) (q k) (Nat.add_sub_of_le (pk k))
  erw [star_exp,star_smul,star_trivial,scaled_power,scaled_power] at w
  exact w

-- REPORTS
end SK
end
end
#check SK.scaled_power
#print axioms SK.scaled_power
#check SK.real_trace_limit
#print axioms SK.real_trace_limit
#check SK.trace_dyadic
#print axioms SK.trace_dyadic
