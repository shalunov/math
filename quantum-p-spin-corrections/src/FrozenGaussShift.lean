module

public import Paper3.LocalizedUpper
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Classical ENNReal Topology
namespace Paper3.FrozenFraction
open Paper3.Cut Paper3.Thermo

theorem measurable_U {n p : ℕ} (y : Spin n) : Measurable (fun g : Couplings n p => U g y) := by
  unfold U
  exact Finset.measurable_sum _ (fun a _ => (measurable_pi_apply a).const_mul _)

/-- The actual covariance with a fixed spin configuration, divided by n/2. -/
def overlapTime {n : ℕ} (p : ℕ) (L : ℝ) (y : Spin n) (w : Paths n) :=
  ∫ t in Set.Icc 0 L, overlap (state w t) y ^ p

theorem overlapTime_visit {n : ℕ} (p : ℕ) (L : ℝ) (y : Spin n) (w : Paths n) :
    overlapTime p L y w = ∑ x, occupation L w x * overlap x y ^ p := by
  unfold overlapTime
  exact (visit_sum L w (fun x=>overlap x y ^ p)).symm

theorem feature_pair_spin {n : ℕ} (p : ℕ) (L : ℝ) (y : Spin n) (w : Paths n) :
    (∑ i : Word n p, feature p L w i * coeff y i) = (n:ℝ)/2 * overlapTime p L y w := by
  unfold feature
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, overlapTime_visit, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum, gram]
  ring

theorem overlap_bound {n : ℕ} (x y : Spin n) : |overlap x y|≤1 := by
  by_cases h : n=0
  · simp [overlap,h]
  have hN : 0<(n:ℝ) := by positivity
  rw [overlap,abs_div,abs_of_nonneg hN.le,div_le_one hN]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have ha (i : Fin n) : |spin x i * spin y i| = 1 := by
    unfold spin; split <;> split <;> norm_num
  simp [ha]

theorem overlapTime_bound {n : ℕ} (p : ℕ) {L : ℝ} (hL : 0≤L) (y : Spin n) (w : Paths n) :
    |overlapTime p L y w| ≤ L := by
  have hh : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Set.Icc 0 L), ‖overlap (state w t) y ^ p‖ ≤ 1 :=
    ae_of_all _ (fun t => by
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (overlap_bound _ _))
  have hi := norm_integral_le_of_norm_le_const (f:=fun t=>overlap (state w t) y ^ p) hh
  simpa [overlapTime,Real.norm_eq_abs,Measure.real,Measure.restrict_apply MeasurableSet.univ,
    Real.volume_Icc,ENNReal.toReal_ofReal hL] using hi

theorem gaussian_shift_leaf {n p : ℕ} (hn : 0<n) (L c : ℝ) (y : Spin n) (w : Paths n) :
    (∫ g, Real.exp (action L g w + c*U g y) ∂disorder n p) =
      Real.exp (actionCov p L w w/2 + (n:ℝ)*(c*overlapTime p L y w/2+c^2/4)) := by
  have he (g : Couplings n p) :
    action L g w+c*U g y = ∑ i, (feature p L w i+c*coeff y i)*g i := by
    rw [action_linear,U,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  simp_rw [he]
  rw [gaussianLaplace]
  congr 1
  have hsum : (∑ i : Word n p, (feature p L w i+c*coeff y i)^2) =
      actionCov p L w w+2*c*(∑ i : Word n p,feature p L w i*coeff y i)+
        c^2*(∑ i : Word n p,coeff y i*coeff y i) := by
    unfold actionCov
    simp_rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _=>by ring)
  rw [hsum,feature_pair_spin,gram,overlap_self hn,one_pow,mul_one]
  ring

theorem shift_integrand {n p : ℕ} {L c : ℝ} (hn : 0<n) (hL : 0≤L)
    (y : Spin n) (μ : Measure (Paths n)) [IsFiniteMeasure μ] :
    Integrable (fun z : Paths n × Couplings n p=> Real.exp (action L z.2 z.1+c*U z.2 y))
      (μ.prod (disorder n p)) := by
  let f := fun z : Paths n × Couplings n p => Real.exp (action L z.2 z.1+c*U z.2 y)
  have hm : Measurable f := by
    have he : f = fun z=>rewardPair n p L z * Real.exp (c*U z.2 y) := by
      funext z; exact Real.exp_add _ _
    rw [he]
    exact (joint_exp n p L).mul ((measurable_U y).comp measurable_snd |>.const_mul c).exp
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · apply ae_of_all
    intro w
    apply Integrable.of_integral_ne_zero
    change (∫ g, Real.exp (action L g w+c*U g y) ∂disorder n p) ≠ 0
    rw [gaussian_shift_leaf hn]
    positivity
  · apply Integrable.of_bound hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      (Real.exp ((n:ℝ)*((L+|c|)^2/4)))
    apply ae_of_all
    intro w
    simp only [f,Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le)),
      gaussian_shift_leaf hn,Real.exp_le_exp]
    have hc : c * overlapTime p L y w ≤ |c| * L := by
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (overlapTime_bound p hL y w) (abs_nonneg c))
    have hcv := (cov_bounds p hL w).2
    have he : |c|^2=c^2 := sq_abs c
    nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n : (0:ℝ)≤n)]

theorem shifted_trace {n p : ℕ} {L c : ℝ} (hn : 0<n) (hL : 0≤L)
    (y : Spin n) (μ : Measure (Paths n)) [IsFiniteMeasure μ] :
    Integrable (fun g => Real.exp (c*U g y)*pathTrace μ L g) (disorder n p) ∧
    (∫ g, Real.exp (c*U g y)*pathTrace μ L g ∂disorder n p) =
      ∫ w, Real.exp (actionCov p L w w/2 + (n:ℝ)*(c*overlapTime p L y w/2+c^2/4)) ∂μ := by
  have hi := shift_integrand (p:=p) (c:=c) hn hL y μ
  have he (g : Couplings n p) :
      (∫ w, Real.exp (action L g w+c*U g y) ∂μ) =
      Real.exp (c*U g y)*pathTrace μ L g := by
    unfold pathTrace
    simp_rw [Real.exp_add, mul_comm (Real.exp (action L g _)), integral_const_mul]
  constructor
  · simpa only [he] using hi.integral_prod_right
  · calc
      _ = ∫ g, (∫ w, Real.exp (action L g w+c*U g y) ∂μ) ∂disorder n p :=
        integral_congr_ae (ae_of_all _ (fun g => (he g).symm))
      _ = ∫ z, Real.exp (action L z.2 z.1+c*U z.2 y) ∂μ.prod (disorder n p) :=
        (integral_prod_symm _ hi).symm
      _ = _ := (integral_prod _ hi).trans
        (integral_congr_ae (ae_of_all _ (gaussian_shift_leaf hn L c y)))

#print axioms gaussian_shift_leaf
#print axioms shifted_trace
end Paper3.FrozenFraction

