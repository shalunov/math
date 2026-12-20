module

public import SKMehlerScalar
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section


noncomputable section
open Set Filter Finset MeasureTheory

namespace SK.PhysicalRenewal.Mehl

/-- Every two-endpoint Mehler exponent is bounded by the genuine positive
diagonal quadratic. This is a pointwise positive-definiteness estimate,
including the one-interval coincident-endpoint case. -/
theorem mehler_two_detail_gaussian {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (x y : ℝ) :
    exponent Ω t x y ≤ -(diagRate Ω t/2)*(x^2+y^2) := by
  have hs : 0<Real.sinh (Ω*t) := Real.sinh_pos_iff.mpr (mul_pos hΩ ht)
  let a := Ω/(2*Real.sinh (Ω*t))
  have ha : 0≤a := by unfold a; positivity
  have he : exponent Ω t x y = -a*(Real.cosh (Ω*t)*(x^2+y^2)-2*x*y) := by
    unfold a exponent
    ring
  have hd : -(diagRate Ω t/2)*(x^2+y^2) = -a*((Real.cosh (Ω*t)-1)*(x^2+y^2)) := by
    unfold diagRate halfRatio a
    field_simp [hs.ne']
  rw [he,hd]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr ha)
  nlinarith only [sq_nonneg (x-y)]

def drivenCycleGaussianPrefactor (Ω t f : ℝ) : ℝ :=
  Real.exp (t*f^2/(2*Ω^2))*normalizer Ω t*
    Real.exp ((diagRate Ω t/2)*(center Ω f)^2)

theorem drivenCycleGaussianPrefactor_nonneg {Ω t : ℝ} (f : ℝ) :
    0≤drivenCycleGaussianPrefactor Ω t f := by
  unfold drivenCycleGaussianPrefactor normalizer
  exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)) (Real.exp_pos _).le

/-- Genuine fixed-time Gaussian envelope in the source coordinate of a
physical driven interval. Product envelopes give signed cycle integrability. -/
theorem driven_cycle_gaussian_bound {Ω t : ℝ} (hΩ : 0<Ω) (ht : 0<t) (f x y : ℝ) :
    drivenKernel Ω t f x y ≤ drivenCycleGaussianPrefactor Ω t f*
      Real.exp (-(diagRate Ω t/4)*x^2) := by
  let c := center Ω f
  let a := diagRate Ω t
  have ha : 0<a := diagRate_pos hΩ ht
  have hxy : x^2/2-c^2 ≤ (x-c)^2+(y-c)^2 := by
    nlinarith only [sq_nonneg (x-2*c),sq_nonneg (y-c)]
  have h := (mehler_two_detail_gaussian hΩ ht (x-c) (y-c)).trans
    (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr (div_nonneg ha.le (by norm_num))))
  have hh : exponent Ω t (x-c) (y-c) ≤ (a/2)*c^2-(a/4)*x^2 := by
    calc
      _ ≤ -(a/2)*(x^2/2-c^2) := h
      _ = _ := by ring
  unfold drivenKernel kernel drivenCycleGaussianPrefactor
  rw [←mul_assoc, mul_assoc (_ * normalizer Ω t), ←Real.exp_add]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by change exponent Ω t (x-c) (y-c) ≤ (a/2)*c^2+ -(a/4)*x^2; simpa [sub_eq_add_neg] using hh))
    (mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))

variable {J : Type*} [Fintype J]

/-- A physical closed source calendar consisting of actual driven Mehler
factors is integrable in every literal endpoint. The simultaneous
quadratic mark permits all point pair force insertions, including coincident
endpoints. The proof admits any finite endpoint wiring, hence each cycle. -/
theorem driven_cycle_integrable_quadratic {Ω : ℝ} (hΩ : 0<Ω)
    (t f : J→ℝ) (ht : ∀j,0<t j) (next : J→J) :
    Integrable (fun x : J→ℝ =>
      (∏ j, (1+(x j)^2))*∏ j, drivenKernel Ω (t j) (f j) (x j) (x (next j))) := by
  let K (j : J) (x : ℝ) := drivenCycleGaussianPrefactor Ω (t j) (f j) *
    ((1+x^2)*Real.exp (-(diagRate Ω (t j)/4)*x^2))
  have hK (j : J) : Integrable (K j) := by
    have ha : 0<diagRate Ω (t j)/4 := by have := diagRate_pos hΩ (ht j); positivity
    have h2 := integrable_rpow_mul_exp_neg_mul_sq ha (show (-1:ℝ)<2 by norm_num)
    have h2' : Integrable (fun x : ℝ => x^2*Real.exp (-(diagRate Ω (t j)/4)*x^2)) := by
      simpa only [←Nat.cast_ofNat (R:=ℝ) (n:=2),Real.rpow_natCast] using h2
    simp only [K,add_mul,one_mul]
    exact ((integrable_exp_neg_mul_sq ha).add h2').const_mul _
  have hp : Integrable (fun x : J→ℝ => ∏ j, K j (x j)) :=
    Integrable.fintype_prod (μ:=fun _ : J => (volume : Measure ℝ)) hK
  refine hp.mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · apply continuous_finsetProd
      intro j _
      fun_prop
    · apply continuous_finsetProd
      intro j _
      unfold drivenKernel kernel exponent
      fun_prop
  · exact ae_of_all _ fun x => by
      have hpos (j : J) : 0≤drivenKernel Ω (t j) (f j) (x j) (x (next j)) := by
        unfold drivenKernel
        exact mul_nonneg (Real.exp_pos _).le (kernel_pos hΩ (ht j) _ _).le
      rw [Real.norm_of_nonneg (mul_nonneg
        (Finset.prod_nonneg (fun j _ => by positivity))
        (Finset.prod_nonneg (fun j _ => hpos j))),←Finset.prod_mul_distrib]
      apply Finset.prod_le_prod₀
      · intro j _
        apply mul_nonneg (by positivity)
        exact hpos j
      · intro j _
        unfold K
        calc
          _ ≤ (1+(x j)^2)*(drivenCycleGaussianPrefactor Ω (t j) (f j) *
              Real.exp (-(diagRate Ω (t j)/4)*(x j)^2)) :=
            mul_le_mul_of_nonneg_left (driven_cycle_gaussian_bound hΩ (ht j) _ _ _) (by positivity)
          _ = _ := by ring

#print axioms driven_cycle_gaussian_bound
#print axioms driven_cycle_integrable_quadratic
end SK.PhysicalRenewal.Mehl
