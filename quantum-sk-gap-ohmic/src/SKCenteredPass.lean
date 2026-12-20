module
public import SKLoadLaw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {b f : P → ℝ} {F : ι → P → ℝ}
variable {k : ℕ}

theorem l1_of_variance (i : MemLp f 2 μ) {B t : ℝ} (p : 0 < t)
    (h : (∫ y, (f y - ∫ x, f x ∂μ)^2 ∂μ) ≤ t^2*B) :
    (∫ y, |f y - ∫ x, f x ∂μ| ∂μ) ≤ (B+1)*t/2 := by
  let E := ∫ x, f x ∂μ
  let W := fun y => f y - E
  have m : MemLp W 2 μ := i.sub (memLp_const E)
  have j := (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mp m
  have r := integral_mono (((m.integrable (by norm_num)).abs).const_mul (2*t))
    (j.add (integrable_const (t^2))) (by
      intro x
      change 2*t*|W x| ≤ W x^2+t^2
      nlinarith [sq_nonneg (|W x|-t),sq_abs (W x)])
  simp only [Pi.add_apply] at r
  rw [integral_const_mul,integral_add j (integrable_const _),integral_const,probReal_univ,one_smul] at r
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  exact (r.trans (add_le_add h le_rfl)).trans_eq (by ring)

theorem centered_pass {g : ℕ → P → ℝ} {C B : ℝ} (i : Integrable b μ)
    (j : ∀ k, Integrable (g k) μ)
    (a : ∀ k, ∀ᵐ x ∂μ, |g k x| ≤ b x)
    (v : ∀ᵐ x ∂μ, Tendsto (fun k => g k x) atTop (𝓝 (f x)))
    (w : ∀ k, (∫ y, |g k y - ∫ x, g k x ∂μ| ∂μ) ≤ B)
    (c : C = ∫ y, f y ∂μ) : Integrable f μ ∧ (∫ x, |f x-C| ∂μ) ≤ B := by
  have z := tendsto_integral_of_dominated_convergence b (fun k => (j k).1)
    i (fun k => (a k).mono fun x r => by simpa only [Real.norm_eq_abs] using r) v
  have q := tendsto_integral_of_dominated_convergence (fun x => b x + |C|)
    (fun k => ((j k).sub (integrable_const C)).abs.1) (i.add (integrable_const _))
    (fun k => (a k).mono fun x r => by
      simpa only [Pi.sub_apply,Real.norm_eq_abs,abs_abs] using
        ((abs_sub (g k x) C).trans (add_le_add r le_rfl)))
    (v.mono fun x r => (r.sub_const C).abs)
  have u := (z.sub_const C).abs
  rw [← c,sub_self,abs_zero] at u
  apply And.intro
  · refine i.mono' (aestronglyMeasurable_of_tendsto_ae _ (fun k => (j k).1) v) ?_
    filter_upwards [v,ae_all_iff.mpr a] with x t r
    rw [Real.norm_eq_abs]
    exact le_of_tendsto t.abs (Eventually.of_forall r)
  refine le_of_tendsto_of_tendsto q (show Tendsto (fun k => B + |(∫ x, g k x ∂μ)-C|)
    atTop (𝓝 B) from by simpa using u.const_add B) (Eventually.of_forall fun k => ?_)
  let y := ∫ x, g k x ∂μ
  have l := ((j k).sub (integrable_const y)).abs
  have o := integral_mono ((j k).sub (integrable_const C)).abs
    (l.add (integrable_const |y-C|)) (fun x => abs_sub_le (g k x) y C)
  simp only [Pi.add_apply,Pi.sub_apply] at o
  have t : Integrable (fun x => |g k x-y|) μ := l
  rw [integral_add t (integrable_const _),integral_const,probReal_univ,one_smul] at o
  exact o.trans (add_le_add (w k) le_rfl)

-- REPORTS
end SK
end
end
#check SK.l1_of_variance
#print axioms SK.l1_of_variance
#check SK.centered_pass
#print axioms SK.centered_pass
