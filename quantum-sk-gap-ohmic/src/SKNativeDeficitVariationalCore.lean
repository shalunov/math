module
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Classical
namespace SKCold.Deficit

theorem scalar_discriminant_product {A B C : ℝ}
    (h : ∀ x : ℝ,0≤A*x^2+2*B*x+C) : B^2≤A*C := by
  have hd := discrim_le_zero (a:=A) (b:=2*B) (c:=C) (by
    intro x
    simpa only [pow_two] using h x)
  unfold discrim at hd
  nlinarith only [hd]

/-- Exact scalar Schur/Jensen lower bound, allowing zero variance.
k and L are unnormalized static excess and centered second moment. -/
theorem complete_schur_variational {k L d p q z : ℝ}
    (hk : 0<k) (hL : 0≤L) (hz : 0<z) (hp : 0≤p) (hq : 0≤q)
    (h₁ : d^2≤k*q) (h₂ : d^2≤L*p) :
    k*z/(z+L/k)≤k+2*d+q+z*p := by
  by_cases h0 : L=0
  · have hd : d=0 := by
      have hsq : d^2≤0 := by simpa only [h0,zero_mul] using h₂
      exact sq_eq_zero_iff.mp (hsq.antisymm (sq_nonneg _))
    rw [h0,zero_div,add_zero,mul_div_cancel_right₀ _ hz.ne',hd,mul_zero]
    linarith [mul_nonneg hz.le hp]
  have hL' : 0<L := lt_of_le_of_ne hL (Ne.symm h0)
  let D := L+k*z
  have hD : 0<D := add_pos hL' (mul_pos hk hz)
  have hKL : 0<k*L := mul_pos hk hL'
  have hSum : D*d^2≤(k*L)*(q+z*p) := by
    have hl := mul_le_mul_of_nonneg_left h₁ hL
    have hz' := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hk.le hz.le)
    dsimp only [D]
    nlinarith only [hl,hz']
  have hqP : (D/(k*L))*d^2≤q+z*p := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hKL).mpr (by simpa only [mul_comm (q+z*p)] using hSum)
  have hsq : 0≤(D/(k*L))*(d+k*L/D)^2 := mul_nonneg (div_nonneg hD.le hKL.le) (sq_nonneg _)
  have he : (D/(k*L))*(d+k*L/D)^2=(D/(k*L))*d^2+2*d+k*L/D := by
    field_simp [hD.ne',hk.ne',hL'.ne']
    ring
  rw [he] at hsq
  have he₂ : k*z/(z+L/k)=k-k*L/D := by
    have hden : 0<z+L/k := add_pos hz (div_pos hL' hk)
    unfold D
    field_simp [hk.ne',hden.ne',hD.ne']
    ring
  rw [he₂]
  linarith only [hsq,hqP]

theorem polynomial_integral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A B C : α→ℝ} (hA : Integrable A μ)
    (hB : Integrable B μ) (hC : Integrable C μ) (x : ℝ) :
    (∫ t,A t*x^2+2*B t*x+C t ∂μ)=
      (∫ t,A t ∂μ)*x^2+2*(∫ t,B t ∂μ)*x+∫ t,C t ∂μ := by
  have hAx := hA.mul_const (x^2)
  have hBx := (hB.const_mul 2).mul_const x
  have hAB : Integrable (fun t=>A t*x^2+2*B t*x) μ := hAx.add hBx
  rw [integral_add hAB hC,integral_add hAx hBx,integral_mul_const,integral_mul_const,integral_const_mul]

/-- Weighted Cauchy by the literal nonnegative polynomial, with no
L²/conditional-integrability conventions left implicit. -/
theorem weighted_cauchy {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {t v : α→ℝ} (ht : ∀ᵐ x ∂μ,0<t x)
    (hInv : Integrable (fun x=>1/t x) μ) (hv : Integrable v μ)
    (hQ : Integrable (fun x=>t x*(v x)^2) μ) :
    (∫ x,v x ∂μ)^2≤(∫ x,1/t x ∂μ)*(∫ x,t x*(v x)^2 ∂μ) := by
  apply scalar_discriminant_product
  intro y
  rw [←polynomial_integral hInv hv hQ y]
  apply integral_nonneg_of_ae
  filter_upwards [ht] with x hx
  have he : 1/t x*y^2+2*v x*y+t x*(v x)^2=t x*(v x+y/t x)^2 := by
    field_simp [hx.ne']
    ring
  rw [he]
  positivity

theorem ordinary_covariance_cauchy {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α→ℝ} (hf : Integrable (fun t=>f t^2) μ)
    (hg : Integrable (fun t=>g t^2) μ) (hfg : Integrable (fun t=>f t*g t) μ) :
    (∫ t,f t*g t ∂μ)^2≤(∫ t,f t^2 ∂μ)*(∫ t,g t^2 ∂μ) := by
  apply scalar_discriminant_product
  intro x
  rw [←polynomial_integral hf hfg hg x]
  apply integral_nonneg
  intro t
  change 0≤f t^2*x^2+2*(f t*g t)*x+g t^2
  have he : f t^2*x^2+2*(f t*g t)*x+g t^2=(f t*x+g t)^2 := by ring
  rw [he]
  positivity

end SKCold.Deficit
end
#print axioms SKCold.Deficit.scalar_discriminant_product
#print axioms SKCold.Deficit.complete_schur_variational
#print axioms SKCold.Deficit.weighted_cauchy
#print axioms SKCold.Deficit.ordinary_covariance_cauchy
