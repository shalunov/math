module
public import SKTZoom

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


variable {U : ℕ → ℝ → ℝ} {s x d : ℕ → ℝ}
local notation "ν" => gaussianReal (0:ℝ) 1

theorem zoom_moment (a : ∀ n, Measurable (U n)) (b : ∀ n y, |U n y| ≤ |y|)
    (e : ∀ y, Tendsto (fun n => U n y) atTop (𝓝 (u*y))) (q : Tendsto d atTop (𝓝 0)) (m : ℕ) :
    Tendsto (fun n => ∫ y, U n y ^ m * Real.exp (d n*U n y) ∂ν) atTop
      (𝓝 (∫ y, (u*y)^m ∂ν)) := by
  have i : lightLog ν abs := by simpa using abs_scaled_light 1
  refine tendsto_integral_filter_of_dominated_convergence (fun y => |y| ^ m * Real.exp (1*|y|))
    ?_ ?_ (integrable_pow_mul_exp_of_mem_interior_integrableExpSet (light_interior i 1) m) ?_
  · filter_upwards with n
    exact ((a n |>.pow_const _).mul (measurable_const.mul (a n)).exp).aestronglyMeasurable
  · filter_upwards [q.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)|<1))] with n hn
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (b n y) _) (exp_under (b n) hn.le y).2
      (Real.exp_pos _).le (by positivity)
  filter_upwards with y
  simpa using ((e y).pow m).mul (q.mul (e y)).rexp

theorem zoom_cumulant (a : ∀ n, lightLog ν (U n)) (b : ∀ n y, |U n y| ≤ |y|)
    (e : ∀ y, Tendsto (fun n => U n y) atTop (𝓝 (u*y))) (q : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => deriv (deriv (cgf (U n) ν)) (d n)) atTop (𝓝 (u^2)) := by
  have j := zoom_moment (fun n => (a n).1) b e q
  have z := j 0
  have o := j 1
  have t := j 2
  have h := variance_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral aemeasurable_id] at h
  simp only [id_eq,integral_id_gaussianReal,sub_zero,NNReal.coe_one] at h
  simp only [pow_zero,one_mul,integral_const,probReal_univ,one_smul] at z
  simp only [pow_one] at o
  rw [integral_const_mul,integral_id_gaussianReal,mul_zero] at o
  rw [show (∫ y, (u*y)^2 ∂ν) = u^2 by simp_rw [mul_pow,integral_const_mul,h,mul_one]] at t
  have r := (t.div z one_ne_zero).sub ((o.div z one_ne_zero).pow 2)
  simp only [div_one,zero_pow (by decide : 2 ≠ 0),sub_zero] at r
  refine r.congr' (Eventually.of_forall fun n => ?_)
  have k := iteratedDeriv_two_cgf (light_interior (a n) (d n))
  rw [iteratedDeriv_succ,iteratedDeriv_one,deriv_cgf (light_interior (a n) _)] at k
  exact k.symm

-- REPORTS
end SK
end
end
#check SK.zoom_moment
#print axioms SK.zoom_moment
#check SK.zoom_cumulant
#print axioms SK.zoom_cumulant
