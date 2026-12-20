module
public import SKTensorBill

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


theorem half_price : HasSum (fun k : ℕ => (1/2:ℝ)^k) 2 := by
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
  norm_num

theorem base_price : HasSum (fun k : ℕ => (1/2:ℝ)^k*(k+3)) 8 := by
  have a := hasSum_coe_mul_geometric_of_norm_lt_one (r:=(1/2:ℝ)) (by norm_num)
  rw [show (fun k : ℕ => (1/2:ℝ)^k*(k+3)) =
      (fun k : ℕ => (k:ℝ)*(1/2)^k+(1/2)^k*3) by funext k;ring,
    show (8:ℝ) = 1/2/(1-1/2)^2+2*3 by norm_num]
  exact a.add (half_price.mul_right 3)

theorem series_price {P : Type} [MeasurableSpace P] (μ : Measure P) {b : ℝ}
    (f : ℕ → P → ℝ) (m : ∀ k, Measurable (f k)) (p : ∀ k x, 0 ≤ f k x)
    (i : ∀ k, Integrable (f k) μ)
    (u : ∀ k, (∫ x, f k x ∂μ) ≤ (1/2:ℝ)^k*b) :
    (∀ᵐ x ∂μ, Summable (fun k => f k x)) ∧
    Integrable (fun x => ∑' k, f k x) μ ∧ (∫ x, ∑' k, f k x ∂μ) ≤ 2*b := by
  have a (k) : 0 ≤ ∫ x, f k x ∂μ := integral_nonneg (p k)
  have h := (half_price.mul_right b).summable.of_nonneg_of_le a u
  have w : Measurable (fun x => ∑' k, ENNReal.ofReal (f k x)) := Measurable.tsum (fun k => (m k).ennreal_ofReal)
  have v : (∫⁻ x, ∑' k, ENNReal.ofReal (f k x) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun k => (m k).ennreal_ofReal.aemeasurable)]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (i _) (Eventually.of_forall (p _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg a h]
    exact ENNReal.ofReal_ne_top
  have r : ∀ᵐ x ∂μ, Summable (fun k => f k x) := by
    filter_upwards [ae_lt_top w v] with x hx
    simpa only [ENNReal.toReal_ofReal (p _ _)] using ENNReal.summable_toReal hx.ne
  refine ⟨r,⟨(Measurable.tsum m).aestronglyMeasurable,?_⟩,?_⟩
  · unfold HasFiniteIntegral
    apply lt_of_eq_of_lt _ (lt_top_iff_ne_top.mpr v)
    apply lintegral_congr_ae
    filter_upwards [r] with x j
    rw [Real.enorm_of_nonneg (tsum_nonneg (fun k => p k x)),
      ENNReal.ofReal_tsum_of_nonneg (fun k => p k x) j]
  · have l : Summable (fun k => ∫ x, ‖f k x‖ ∂μ) := by
      simpa only [Real.norm_of_nonneg (p _ _)] using h
    rw [← integral_tsum_of_summable_integral_norm i l]
    exact (h.tsum_le_tsum u (half_price.mul_right b).summable).trans_eq
      (half_price.mul_right b).tsum_eq

-- REPORTS
end SK
end
end
#check SK.half_price
#print axioms SK.half_price
#check SK.base_price
#print axioms SK.base_price
#check SK.series_price
#print axioms SK.series_price
