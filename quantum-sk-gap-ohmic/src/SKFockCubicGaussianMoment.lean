module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.ComplexMGF

@[expose] public section

namespace SKFock

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

private theorem gaussian_square_at_zero (v : ℝ≥0) :
    (∫ z, z^2 ∂gaussianReal 0 v) = (v : ℝ) := by
  have h : Var[(id : ℝ → ℝ);gaussianReal 0 v]=↑v := variance_fun_id_gaussianReal
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  change (∫ z, (z-(∫ x, x ∂gaussianReal 0 v))^2 ∂gaussianReal 0 v)=_ at h
  rw [integral_id_gaussianReal] at h
  simpa only [sub_zero] using h

private theorem gaussian_cube_at_zero (v : ℝ≥0) :
    (∫ z, z^3 ∂gaussianReal 0 v) = 0 := by
  have h := gaussianReal_map_neg (μ:=0) (v:=v)
  rw [neg_zero] at h
  have hn : (∫ z, z^3 ∂gaussianReal 0 v) = ∫ z, (-z)^3 ∂gaussianReal 0 v := by
    rw [← integral_map (show AEMeasurable (fun z : ℝ => -z) (gaussianReal 0 v) from by fun_prop)
      (show AEStronglyMeasurable (fun z : ℝ => z^3) ((gaussianReal 0 v).map (fun z => -z))
        from by fun_prop),h]
  have he (z : ℝ) : (-z)^3=-(z^3) := by ring
  simp_rw [he,integral_neg] at hn
  linarith

/-- Exact cubic of the genuinely normalized Gaussian, including a
degenerate variance. In the physical mark the mean is `-F`. -/
theorem gaussian_cubic_moment (m : ℝ) (v : ℝ≥0) :
    (∫ z, z^3 ∂gaussianReal m v) = m^3+3*(v : ℝ)*m := by
  have hi (n : ℕ) : Integrable (fun z : ℝ => z^n) (gaussianReal 0 v) :=
    integrable_pow_of_mem_interior_integrableExpSet (X:=fun z : ℝ => z) (by simp) n
  have hmap := gaussianReal_map_add_const (μ:=0) (v:=v) m
  rw [zero_add] at hmap
  have htrans : (∫ z, z^3 ∂gaussianReal m v)=∫ z, (z+m)^3 ∂gaussianReal 0 v := by
    rw [← integral_map (show AEMeasurable (fun z : ℝ => z+m) (gaussianReal 0 v) from by fun_prop)
      (show AEStronglyMeasurable (fun z : ℝ => z^3) ((gaussianReal 0 v).map (fun z => z+m))
        from by fun_prop),hmap]
  rw [htrans]
  have hpoly (z : ℝ) : (z+m)^3 = (z^3+(3*m)*z^2)+(3*m^2)*z+m^3 := by ring
  simp_rw [hpoly]
  have hi1 : Integrable (fun z : ℝ => z) (gaussianReal 0 v) := by
    simpa only [pow_one] using hi 1
  have h2 : Integrable (fun z : ℝ => (3*m)*z^2) (gaussianReal 0 v) :=
    (hi 2).const_mul (3*m)
  have h3 : Integrable (fun z : ℝ => (3*m^2)*z) (gaussianReal 0 v) :=
    hi1.const_mul (3*m^2)
  have h23 : Integrable (fun z : ℝ => z^3+(3*m)*z^2) (gaussianReal 0 v) :=
    (hi 3).add h2
  have h233 : Integrable (fun z : ℝ => z^3+(3*m)*z^2+(3*m^2)*z) (gaussianReal 0 v) :=
    h23.add h3
  rw [integral_add h233 (integrable_const _),integral_add h23 h3,integral_add (hi 3) h2]
  have hlin : (∫ z : ℝ,(3*m^2)*z ∂gaussianReal 0 v)=0 := by
    calc
      _ = (3*m^2)*(∫ z : ℝ,z ∂gaussianReal 0 v) :=
        integral_const_mul (μ:=gaussianReal 0 v) (3*m^2) (fun z : ℝ=>z)
      _ = 0 := by rw [integral_id_gaussianReal,mul_zero]
  rw [hlin]
  simp only [integral_const_mul,integral_const,probReal_univ,smul_eq_mul,one_mul,
    gaussian_cube_at_zero,gaussian_square_at_zero]
  ring

/-- Same physical cubic source bound pointwise, at a fixed spin history.
Here s is its spin-zero sign, and the conditional Gaussian field has
mean -F and variance v. No averaging or reset is required for the bound. -/
theorem negative_spin_gaussian_cubic_le (s F χ : ℝ) (v : ℝ≥0)
    (hs : |s|≤1) (hF : |F|≤χ) :
    -s*(∫ z, z^3 ∂gaussianReal (-F) v) ≤ 3*(v : ℝ)*(s*F)+χ*F^2 := by
  have hl : s*F^3 ≤ χ*F^2 := by
    calc
      _ ≤ |s*F^3| := le_abs_self _
      _ = |s| * |F| * F^2 := by
        rw [abs_mul,abs_pow,pow_succ, sq_abs]
        ring
      _ ≤ χ*F^2 := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (abs_nonneg F) hs).trans hF) (sq_nonneg _)
  rw [gaussian_cubic_moment]
  linarith only [hl,show -s*((-F)^3+3*(v : ℝ)*(-F))=s*F^3+3*(v : ℝ)*(s*F) by ring]

/-- Integrated source cubic inequality when the actual conditional law
has been proved to be the Gaussian with mean -F. The variance, Q, and T
are not interchanged or estimated by unrelated scalar proxies. -/
theorem integrated_negative_spin_gaussian_cubic_le {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (s F : Y → ℝ) (hsM : Measurable s) (hFM : Measurable F)
    (χ : ℝ) (_hχ : 0≤χ) (v : ℝ≥0) (hs : ∀ᵐ y ∂μ, |s y|≤1) (hF : ∀ᵐ y ∂μ, |F y|≤χ) :
    -(∫ y, s y*(∫ z,z^3 ∂gaussianReal (-F y) v) ∂μ) ≤
      3*(v : ℝ)*(∫ y,s y*F y ∂μ)+χ*(∫ y,(F y)^2 ∂μ) := by
  have hPow (n : ℕ) : Integrable (fun y => (F y)^n) μ := by
    refine (integrable_const (χ^n)).mono' (hFM.pow_const n).aestronglyMeasurable ?_
    filter_upwards [hF] with y hy
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hy _
  have hSPow (n : ℕ) : Integrable (fun y => s y*(F y)^n) μ := by
    refine (hPow n).mono (hsM.mul (hFM.pow_const n)).aestronglyMeasurable ?_
    filter_upwards [hs] with y hy
    rw [norm_mul,Real.norm_eq_abs (s y)]
    exact mul_le_of_le_one_left (norm_nonneg ((F y)^n)) hy
  have h1 : Integrable (fun y => s y*F y) μ := by simpa only [pow_one] using hSPow 1
  have hLeft : Integrable (fun y => -s y*(∫ z, z^3 ∂gaussianReal (-F y) v)) μ := by
    apply ((hSPow 3).add (h1.const_mul (3*(v : ℝ)))).congr
    exact Eventually.of_forall (fun y => by
      change s y*(F y)^3+3*(v : ℝ)*(s y*F y) =
        -s y*(∫ z, z^3 ∂gaussianReal (-F y) v)
      rw [gaussian_cubic_moment]
      ring)
  have hRight := (h1.const_mul (3*(v : ℝ))).add ((hPow 2).const_mul χ)
  have h := integral_mono_ae hLeft hRight (by
    filter_upwards [hs,hF] with y hsy hFy
    exact negative_spin_gaussian_cubic_le (s y) (F y) χ v hsy hFy)
  change (∫ y, -s y*(∫ z,z^3 ∂gaussianReal (-F y) v) ∂μ) ≤
    ∫ y, 3*(v : ℝ)*(s y*F y)+χ*(F y)^2 ∂μ at h
  have hNeg : (fun y => -s y*(∫ z,z^3 ∂gaussianReal (-F y) v)) =
      fun y => -(s y*(∫ z,z^3 ∂gaussianReal (-F y) v)) := by
    funext y
    ring
  rw [hNeg,integral_neg,integral_add (h1.const_mul _) ((hPow 2).const_mul _),
    integral_const_mul,integral_const_mul] at h
  exact h

end SKFock

#print axioms SKFock.gaussian_cubic_moment
#print axioms SKFock.negative_spin_gaussian_cubic_le
#print axioms SKFock.integrated_negative_spin_gaussian_cubic_le
