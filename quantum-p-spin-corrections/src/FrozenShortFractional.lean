module

public import FrozenShortMoments

@[expose] public section

noncomputable section
open MeasureTheory Finset Filter
open scoped Classical

namespace Paper3.FrozenShort

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable (B C : Measure T) [IsFiniteMeasure B] [IsFiniteMeasure C]
variable (σ : Ω → T → ℝ) (p : ℕ)

theorem minus_weight_bound (hb : ∀ x t, |σ x t| ≤ 1) (r : Fin p → Ω) (t : T) :
    0 ≤ (1-productSign σ p r t)/2 ∧ (1-productSign σ p r t)/2 ≤ 1 := by
  have h := abs_le.mp (lifted_abs σ p hb r t)
  constructor <;> linarith [h.1,h.2]

theorem minus_weight_integrable (hs : Measurable (fun z : Ω × T => σ z.1 z.2))
    (hb : ∀ x t, |σ x t| ≤ 1) (r : Fin p → Ω) :
    Integrable (fun t => (1-productSign σ p r t)/2) B :=
  ((integrable_const _).sub (product_time_int B σ p hs hb r)).div_const _

theorem totalMinus_range (hs : Measurable (fun z : Ω × T => σ z.1 z.2)) (hb : ∀ x t, |σ x t| ≤ 1)
    (r : Fin p → Ω) :
    0 ≤ totalMinus B σ p r ∧ totalMinus B σ p r ≤ B.real Set.univ := by
  constructor
  · exact integral_nonneg (fun t => (minus_weight_bound σ p hb r t).1)
  · simpa [totalMinus] using integral_mono (minus_weight_integrable B σ p hs hb r) (integrable_const 1)
       (fun t => (minus_weight_bound σ p hb r t).2)

theorem totalMinus_meas (hs : Measurable (fun z : Ω × T => σ z.1 z.2)) :
    Measurable (totalMinus B σ p) :=
  ((measurable_const.sub (lifted_meas σ p hs)).div_const _).stronglyMeasurable.integral_prod_right'.measurable

theorem totalMinus_int (hs : Measurable (fun z : Ω × T => σ z.1 z.2))
    (hb : ∀ x t, |σ x t| ≤ 1) :
    Integrable (totalMinus B σ p) (iid μ p) := by
  apply Integrable.of_bound (totalMinus_meas B σ p hs).aestronglyMeasurable (B.real Set.univ)
  apply ae_of_all
  intro r
  obtain ⟨h₁,h₂⟩ := totalMinus_range B σ p hs hb r
  simpa [Real.norm_eq_abs,abs_of_nonneg h₁] using h₂

theorem totalMinus_mul_int (hs : Measurable (fun z : Ω × T => σ z.1 z.2))
    (hb : ∀ x t, |σ x t| ≤ 1) :
    Integrable (fun r => totalMinus B σ p r * totalMinus C σ p r) (iid μ p) := by
  apply Integrable.of_bound ((totalMinus_meas B σ p hs).mul (totalMinus_meas C σ p hs)).aestronglyMeasurable
    (B.real Set.univ * C.real Set.univ)
  apply ae_of_all
  intro r
  obtain ⟨h₁,h₂⟩ := totalMinus_range B σ p hs hb r
  obtain ⟨h₃,h₄⟩ := totalMinus_range C σ p hs hb r
  change ‖totalMinus B σ p r * totalMinus C σ p r‖ ≤ B.real Set.univ * C.real Set.univ
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h₁ h₃)]
  exact mul_le_mul h₂ h₄ h₃ (by positivity)

theorem totalMinus_add (hs : Measurable (fun z : Ω × T => σ z.1 z.2))
    (hb : ∀ x t, |σ x t| ≤ 1) (r : Fin p → Ω) :
    totalMinus (B+C) σ p r = totalMinus B σ p r + totalMinus C σ p r :=
  integral_add_measure (minus_weight_integrable B σ p hs hb r) (minus_weight_integrable C σ p hs hb r)

def actualFractional (θ : ℝ) : ℝ :=
  (∫ z, pairPower μ σ p z.1 z.2 ∂area (B+C))/4 -
    (1-θ)*(∫ t, singlePower μ σ p t ∂(B+C))^2/4

theorem actual_fractional_deficit {θ : ℝ} (hθ : θ ≤ 1)
    (hs : Measurable (fun z : Ω × T => σ z.1 z.2)) (hb : ∀ x t, |σ x t| ≤ 1) :
    let L := (B+C).real Set.univ
    let w := B.real Set.univ
    let hB := totalMinus B σ p
    let hC := totalMinus C σ p
    (θ*L-2*w)*(∫ r, hC r ∂iid μ p) - (∫ r, (hC r)^2 ∂iid μ p) +
      (θ*L-w)*(∫ r, hB r ∂iid μ p) ≤ θ*L^2/4 - actualFractional μ B C σ p θ := by
  dsimp only
  let L := (B+C).real Set.univ
  let w := B.real Set.univ
  let hB := totalMinus B σ p
  let hC := totalMinus C σ p
  let I := iid μ p
  have hBint : Integrable hB I := totalMinus_int μ B σ p hs hb
  have hCint : Integrable hC I := totalMinus_int μ C σ p hs hb
  have hBB : Integrable (fun r => (hB r)^2) I :=
    (totalMinus_mul_int μ B B σ p hs hb).congr (ae_of_all _ (fun r => (pow_two (hB r)).symm))
  have hCC : Integrable (fun r => (hC r)^2) I :=
    (totalMinus_mul_int μ C C σ p hs hb).congr (ae_of_all _ (fun r => (pow_two (hC r)).symm))
  have hBC : Integrable (fun r => hB r*hC r) I := totalMinus_mul_int μ B C σ p hs hb
  have hfull : ∀ r, totalMinus (B+C) σ p r = hB r+hC r :=
    totalMinus_add B C σ p hs hb
  have h1 : (∫ t, singlePower μ σ p t ∂(B+C)) =
      L - 2*((∫ r, hB r ∂I)+(∫ r, hC r ∂I)) := by
    rw [first_moment μ (B+C) σ p hs hb]
    simp_rw [hfull]
    change (∫ r, L - 2*(hB r+hC r) ∂I) = _
    have hf : Integrable (fun r => (2:ℝ)*(hB r+hC r)) I := (hBint.add hCint).const_mul _
    rw [integral_sub (integrable_const _) hf,integral_const_mul, integral_add hBint hCint]
    simp [integral_const]
  have h2 : (∫ z, pairPower μ σ p z.1 z.2 ∂area (B+C)) =
      L^2 - 4*(L*((∫ r, hB r ∂I)+(∫ r, hC r ∂I)) -
        ((∫ r, (hB r)^2 ∂I)+2*(∫ r, hB r*hC r ∂I)+(∫ r, (hC r)^2 ∂I))) := by
    rw [second_moment μ (B+C) σ p hs hb]
    simp_rw [hfull]
    change (∫ r, (L - 2*(hB r+hC r))^2 ∂I) = _
    have he (r : Fin p → Ω) : (L-2*(hB r+hC r))^2 =
        L^2-4*(L*(hB r+hC r) - ((hB r)^2+2*(hB r*hC r)+(hC r)^2)) := by ring
    simp_rw [he]
    have hF : Integrable (fun r => L*(hB r+hC r)) I := (hBint.add hCint).const_mul _
    have hG₁ : Integrable (fun r => (hB r)^2+2*(hB r*hC r)) I := hBB.add (hBC.const_mul 2)
    have hG : Integrable (fun r => (hB r)^2+2*(hB r*hC r)+(hC r)^2) I := hG₁.add hCC
    have hJ : Integrable (fun r => (4:ℝ)*(L*(hB r+hC r)-((hB r)^2+2*(hB r*hC r)+(hC r)^2))) I :=
      (hF.sub hG).const_mul _
    have hBcross : Integrable (fun r => (2:ℝ)*(hB r*hC r)) I := hBC.const_mul _
    rw [integral_sub (integrable_const _) hJ,integral_const_mul,integral_sub hF hG,
      integral_const_mul,integral_add hBint hCint,integral_add hG₁ hCC,
      integral_add hBB hBcross,integral_const_mul]
    simp [integral_const]
  have hBsq : (∫ r, (hB r)^2 ∂I) ≤ w * (∫ r, hB r ∂I) := by
    rw [← integral_const_mul]
    apply integral_mono hBB (hBint.const_mul w)
    intro r
    obtain ⟨h₁,h₂⟩ := totalMinus_range B σ p hs hb r
    change (hB r)^2 ≤ w*hB r
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right h₂ h₁
  have hBCle : (∫ r, hB r*hC r ∂I) ≤ w * (∫ r, hC r ∂I) := by
    rw [← integral_const_mul]
    apply integral_mono hBC (hCint.const_mul w)
    intro r
    exact mul_le_mul_of_nonneg_right (totalMinus_range B σ p hs hb r).2
      (totalMinus_range C σ p hs hb r).1
  have hx := fractional_majority_bound (L:=L) (HCsq:=∫ r, (hC r)^2 ∂I) hθ hBsq hBCle
  unfold actualFractional
  rw [h1,h2]
  exact hx

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.totalMinus_add
#print axioms Paper3.FrozenShort.actual_fractional_deficit

