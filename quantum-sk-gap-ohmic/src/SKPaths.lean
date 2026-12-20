module
public import SKGaussian

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro ProbabilityTheory WardSpectral Finset
open scoped ENNReal NNReal
namespace SK

variable {n : ℕ} {T : Type} [MeasurableSpace T] (m : Measure T) [IsProbabilityMeasure m]

def coeff (β : ℝ) (x : T → Cube n) (p : Bond n) :=
  ∫ t, fieldCoeff β (x t) p ∂m
def action (β : ℝ) (x : T → Cube n) (g : Sample n) :=
  ∫ t, -β * energy g (x t) ∂m
def hsSq (x y : T → Cube n) :=
  ∫ z, overlap (x z.1) (y z.2) ^ 2 ∂m.prod m

theorem coeff_int (β : ℝ) {x : T → Cube n} (hx : Measurable x) (p : Bond n) :
    Integrable (fun t => fieldCoeff β (x t) p) m := by
  have hs (i : Fin n) : Measurable (fun t => s (x t) i) :=
    Measurable.ite ((measurable_pi_apply i |>.comp hx) (measurableSet_singleton true))
      measurable_const measurable_const
  apply Integrable.of_bound (measurable_const.mul ((hs p.1).mul (hs p.2))).aestronglyMeasurable
    |β / Real.sqrt (2*n)|
  apply Filter.Eventually.of_forall
  intro t
  simp only [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
  unfold s
  split_ifs <;> simp

theorem as_linear (β : ℝ) {x : T → Cube n} (hx : Measurable x) (g : Sample n) :
    action m β x g = linear (coeff m β x) g := by
  simp only [action, exponent,linear,coeff]
  rw [integral_finsetSum _ (fun p _ => (coeff_int m β hx p).mul_const (g p))]
  simp only [integral_mul_const]

theorem cross (hn : 0 < n) (β : ℝ) {x y : T → Cube n} (hx : Measurable x) (hy : Measurable y) :
    (∑ p, coeff m β x p * coeff m β y p) = n * (β^2/2) * hsSq m x y := by
  unfold coeff hsSq
  simp_rw [← integral_prod_mul (μ := m) (ν := m)
    (fun t => fieldCoeff β (x t) _) (fun t => fieldCoeff β (y t) _)]
  rw [← integral_finsetSum _ (fun p _ => (coeff_int m β hx p).mul_prod (coeff_int m β hy p))]
  simp only [contraction hn, integral_const_mul]

theorem quenched_covariance (hn : 0 < n) (β : ℝ) {x y : T → Cube n}
    (hx : Measurable x) (hy : Measurable y) :
    (∫ g, action m β x g * action m β y g ∂disorder n) = n * (β^2/2) * hsSq m x y := by
  simp_rw [as_linear m β hx,as_linear m β hy,linear_cov,cross m hn β hx hy]

theorem corrected (hn : 0 < n) (β : ℝ) {x : T → Cube n} (hx : Measurable x) :
    (∫ g, Real.exp (action m β x g - n*(β^2/4)*hsSq m x x) ∂disorder n) = 1 := by
  have h := cross m hn β hx hx
  simp only [←sq] at h
  simp_rw [as_linear m β hx, Real.exp_sub]
  rw [integral_div,laplace,h,show (n:ℝ)*(β^2/2)*hsSq m x x / 2 =
    n*(β^2/4)*hsSq m x x by ring, div_self (Real.exp_pos _).ne']

end SK
end
end

#check SK.coeff_int
#print axioms SK.coeff_int
#check SK.as_linear
#print axioms SK.as_linear
#check SK.cross
#print axioms SK.cross
#check SK.quenched_covariance
#print axioms SK.quenched_covariance
#check SK.corrected
#print axioms SK.corrected
