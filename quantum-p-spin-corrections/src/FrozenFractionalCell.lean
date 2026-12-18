module

public import FrozenGaussShift
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Classical ENNReal Topology
namespace Paper3.FrozenFraction

/-- Variance reduction by one exponential tilt without Gaussian
    regression, disintegration, or a mesh in the Gaussian coordinate. -/
theorem fractional_tilt {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {θ A B : ℝ} (hθ : 0<θ) (hθ' : θ≤1) (hA : 0<A) (hB : 0<B)
    {X Z : Ω→ℝ} (hZ : Measurable Z) (hZ0 : ∀ g, 0≤Z g)
    (hX : Integrable (fun g=>Real.exp (θ*X g)) m)
    (hY : Integrable (fun g=>Real.exp (-(1-θ)*X g)*Z g) m)
    (hx : (∫ g, Real.exp (θ*X g) ∂m) ≤ A)
    (hy : (∫ g, Real.exp (-(1-θ)*X g)*Z g ∂m) ≤ B) :
    Integrable (fun g=>Z g^θ) m ∧ (∫ g, Z g^θ ∂m) ≤ A^(1-θ)*B^θ := by
  let f (g : Ω) := Real.exp (θ*X g)/A
  let h (g : Ω) := Real.exp (-(1-θ)*X g)*Z g/B
  let K := A^(1-θ)*B^θ
  have hF : Integrable f m := hX.div_const _
  have hH : Integrable h m := hY.div_const _
  have hK : 0<K := by positivity
  have ha : ∀ g, Z g^θ ≤ K*((1-θ)*f g+θ*h g) := by
    intro g
    have hf0 : 0≤f g := by dsimp [f]; positivity
    have hh0 : 0≤h g := by
      dsimp [h]
      exact div_nonneg (mul_nonneg (Real.exp_pos _).le (hZ0 g)) hB.le
    have hg := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.mpr hθ') hθ.le hf0 hh0
      (by ring : (1-θ)+θ=1)
    have he : K*(f g^(1-θ)*h g^θ)=Z g^θ := by
      unfold K f h
      rw [Real.div_rpow (Real.exp_pos _).le hA.le,
        Real.div_rpow (mul_nonneg (Real.exp_pos _).le (hZ0 g)) hB.le,
        Real.mul_rpow (Real.exp_pos _).le (hZ0 g),← Real.exp_mul,← Real.exp_mul]
      have hA' : A^(1-θ) ≠ 0 := (Real.rpow_pos_of_pos hA _).ne'
      have hB' : B^θ ≠ 0 := (Real.rpow_pos_of_pos hB _).ne'
      field_simp [hA',hB']
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
    simpa only [he] using mul_le_mul_of_nonneg_left hg hK.le
  have hi : Integrable (fun g : Ω=> K*((1-θ)*f g+θ*h g)) m :=
    ((hF.const_mul _).add (hH.const_mul _)).const_mul _
  have hz : Integrable (fun g=>Z g^θ) m := hi.mono
    ((Real.continuous_rpow_const hθ.le).measurable.comp hZ).aestronglyMeasurable (ae_of_all _ (fun g=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hZ0 g) _)]
      exact (ha g).trans (le_abs_self _)))
  refine ⟨hz,(integral_mono hz hi ha).trans ?_⟩
  rw [integral_const_mul,integral_add (hF.const_mul _) (hH.const_mul _),
    integral_const_mul,integral_const_mul]
  apply mul_le_of_le_one_right hK.le
  have h₁ : (∫ g, f g ∂m) ≤ 1 := by
    unfold f; rw [integral_div]; exact (div_le_one hA).mpr hx
  have h₂ : (∫ g, h g ∂m) ≤ 1 := by
    unfold h; rw [integral_div]; exact (div_le_one hB).mpr hy
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hθ'),
    mul_le_mul_of_nonneg_left h₂ hθ.le]

theorem trace_meas {n p : ℕ} (L : ℝ) (μ : Measure (Paths n)) [IsFiniteMeasure μ] :
    Measurable (pathTrace (p:=p) μ L) := by
  exact (joint_exp n p L).stronglyMeasurable.integral_prod_left'.measurable

theorem trace_nn {n p : ℕ} (L : ℝ) (μ : Measure (Paths n)) (g : Couplings n p) :
    0≤pathTrace μ L g := integral_nonneg (fun _ => (Real.exp_pos _).le)

def fracPath {n : ℕ} (p : ℕ) (L θ : ℝ) (y : Spin n) (w : Paths n) : ℝ :=
  actionCov p L w w / 2 / (n:ℝ) - (1-θ)*(overlapTime p L y w)^2/4

/-- Actual disordered finite cell with arbitrary path measure.
    Q is an upper bound on Jθ plus the completed-square r-error,
    including any constraint. The finite mass appears with power θ. -/
theorem fractional_cell {n p : ℕ} {L θ : ℝ} (hn : 0<n) (hL : 0≤L)
    (hθ : 0<θ) (hθ' : θ≤1) (y : Spin n) (μ : Measure (Paths n)) [IsFiniteMeasure μ]
    (r Q K : ℝ) (hK : 0<K) (hm : μ.real Set.univ ≤ K)
    (hQ : ∀ᵐ w ∂μ, fracPath p L θ y w + (1-θ)*(overlapTime p L y w-r)^2/4 ≤ Q) :
    Integrable (fun g => (pathTrace (p:=p) μ L g)^θ) (disorder n p) ∧
    (∫ g, (pathTrace μ L g)^θ ∂disorder n p) ≤
      K^θ * Real.exp ((n:ℝ)*θ*Q) := by
  let c := -(1-θ)*r
  let d := (1-θ)*θ*r^2/4
  let A := Real.exp ((n:ℝ)*(θ*r)^2/4)
  let B := K*Real.exp ((n:ℝ)*(Q-d))
  have hA : 0<A := by positivity
  have hB : 0<B := by positivity
  have hx : (∫ g, Real.exp (θ*(r*U g y)) ∂disorder n p) = A := by
    simp_rw [← mul_assoc]
    exact potentialLaplace hn p y (θ*r)
  have hiX : Integrable (fun g => Real.exp (θ*(r*U g y))) (disorder n p) := by
    apply Integrable.of_integral_ne_zero
    rw [hx]
    exact hA.ne'
  obtain ⟨hiY,hy⟩ := shifted_trace (p:=p) (c:=c) hn hL y μ
  have hi : Integrable (fun w => Real.exp (actionCov p L w w/2 +
      (n:ℝ)*(c*overlapTime p L y w/2 + c^2/4))) μ := by
    have h := (shift_integrand (p:=p) (c:=c) hn hL y μ).integral_prod_left
    simpa only [gaussian_shift_leaf hn] using h
  have hb : (∫ g, Real.exp (-(1-θ)*(r*U g y))*pathTrace μ L g ∂disorder n p) ≤ B := by
    simp_rw [← mul_assoc]
    change (∫ g, Real.exp (c*U g y)*pathTrace μ L g ∂disorder n p) ≤ B
    rw [hy]
    refine (integral_mono_ae hi (integrable_const (Real.exp ((n:ℝ)*(Q-d)))) ?_).trans ?_
    · filter_upwards [hQ] with w hw
      apply Real.exp_le_exp.mpr
      have he : actionCov p L w w/2+(n:ℝ)*(c*overlapTime p L y w/2+c^2/4) =
          (n:ℝ)*(fracPath p L θ y w+(1-θ)*(overlapTime p L y w-r)^2/4-d) := by
        unfold c d fracPath
        field_simp [show (n:ℝ)≠0 by positivity]
        ring
      rw [he]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right hw _) (Nat.cast_nonneg n)
    · rw [integral_const,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
  obtain ⟨hI,hM⟩ := fractional_tilt hθ hθ' hA hB (trace_meas L μ) (trace_nn L μ) hiX
    (by simpa only [← mul_assoc] using hiY) hx.le hb
  refine ⟨hI,hM.trans_eq ?_⟩
  unfold A B d
  rw [Real.mul_rpow hK.le (Real.exp_pos _).le,← Real.exp_mul,← Real.exp_mul]
  rw [mul_left_comm,← Real.exp_add]
  congr 2
  ring

#print axioms fractional_tilt
#print axioms fractional_cell
end Paper3.FrozenFraction

