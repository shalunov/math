module
public import SKProjectedCrop
public import SKLogBudget

@[expose] public section
noncomputable section
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal Classical
namespace SK
namespace ProjectedOverlap

variable {Ω J : Type} [MeasurableSpace Ω] [Fintype J]

private theorem row_mass_crop (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Set Ω} (hp : μ S ≠ 0) {F : J→Ω→ℝ}
    (hF : ∀ j,Tame (F j)) (g : J→ℝ) :
    μ.real S * rowMass (cropLaw μ S) F g ≤ rowMass μ F g := by
  simp only [rowMass,expoZ,cropLaw,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  have hpR : μ.real S ≠ 0 := (ENNReal.toReal_pos_iff.mpr
    ⟨pos_iff_ne_zero.mpr hp,lt_top_iff_ne_top.mpr (measure_ne_top _ _)⟩).ne'
  simp only [Measure.real] at hpR ⊢
  rw [← mul_assoc,mul_inv_cancel₀ hpR,one_mul]
  exact setIntegral_le_integral (tame_int (tame_exp (noise_tame hF g)))
    (Eventually.of_forall fun _=>Real.exp_nonneg _)

theorem full_wick_ge_crop (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Set Ω} (hp : μ S ≠ 0) {F : J→Ω→ℝ} (hF : ∀ j,Tame (F j)) :
    Real.log (μ.real S) + wickValue (cropLaw μ S) (fun _=>0) F ≤
      wickValue μ (fun _=>0) F := by
  have := cropLaw_prob μ hp
  have hpR : 0<μ.real S := ENNReal.toReal_pos_iff.mpr
    ⟨pos_iff_ne_zero.mpr hp,lt_top_iff_ne_top.mpr (measure_ne_top _ _)⟩
  change Real.log (μ.real S) + (∫ g,Real.log (rowMass (cropLaw μ S) F g) ∂white J)≤
    ∫ g,Real.log (rowMass μ F g) ∂white J
  rw [← show (∫ _ : J→ℝ,Real.log (μ.real S) ∂white J) = Real.log (μ.real S) by
    rw [integral_const,probReal_univ,one_smul],
    ← integral_add (integrable_const _) (row_log_int (μ:=cropLaw μ S) hF)]
  apply integral_mono ((integrable_const _).add (row_log_int hF)) (row_log_int hF)
  intro g
  have hr : 0<rowMass (cropLaw μ S) F g := expo_pos (noise_tame hF g)
  change Real.log (μ.real S) + Real.log (rowMass (cropLaw μ S) F g) ≤ Real.log (rowMass μ F g)
  rw [← Real.log_mul hpR.ne' hr.ne']
  exact Real.log_le_log (mul_pos hpR hr) (row_mass_crop μ hp hF g)

private theorem wick_zero_congr_ae (μ : Measure Ω) {F G : J→Ω→ℝ}
    (h : ∀ᵐ p ∂μ, ∀ e,F e p=G e p) :
    wickValue μ (fun _=>0) F=wickValue μ (fun _=>0) G := by
  unfold wickValue gValue gLog expoZ
  apply integral_congr_ae
  filter_upwards with g
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with p hp
  simp only [gScore,hp]

/-- The covariance discrepancy need be checked only on the crop,
not on configurations subsequently excluded by the true pressure. -/
theorem crop_wick_budget (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Set Ω} (hS : MeasurableSet S) (hp : μ S ≠ 0) {F G : J→Ω→ℝ}
    (hF : ∀ j,Tame (F j)) (hG : ∀ j,Tame (G j)) {C : ℝ} (hC : 0≤C)
    (h : ∀ x∈S, ∀ y∈S,rowDot G x y ≤ rowDot F x y+C) :
    wickValue (cropLaw μ S) (fun _=>0) F - C/2 ≤ wickValue (cropLaw μ S) (fun _=>0) G := by
  have := cropLaw_prob μ hp
  have hSn : S.Nonempty := by
    by_contra! e
    rw [e,measure_empty] at hp
    contradiction
  obtain ⟨p,hp'⟩ := hSn
  let f (x : Ω) := if x∈S then x else p
  have hf : Measurable f := Measurable.ite hS measurable_id measurable_const
  have hfS (x : Ω) : f x∈S := by
    by_cases hx : x∈S
    · simp [f,hx]
    · simpa [f,hx] using hp'
  have htame {T : J→Ω→ℝ} (hT : ∀ e,Tame (T e)) (e : J) : Tame (fun x=>T e (f x)) :=
    ⟨(hT e).1.comp hf,(hT e).2.imp (fun _ hb x=>hb (f x))⟩
  have heq (T : J→Ω→ℝ) :
      wickValue (cropLaw μ S) (fun _=>0) (fun e x=>T e (f x)) =
      wickValue (cropLaw μ S) (fun _=>0) T := by
    apply wick_zero_congr_ae
    filter_upwards [cropLaw_ae μ hS] with x hx e
    simp [f,hx]
  have u := wick_budget (μ:=cropLaw μ S) (tame_const 0) (htame hF) (htame hG) hC
    (fun x y=>h (f x) (hfS x) (f y) (hfS y))
  rw [heq F,heq G] at u
  exact u

/-- Exact finite transport from projected cropped log partition
to the full unprojected Wick log. -/
theorem full_wick_ge_projected_crop (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Set Ω} (hS : MeasurableSet S) (hp : μ S ≠ 0) {F G : J→Ω→ℝ}
    (hF : ∀ j,Tame (F j)) (hG : ∀ j,Tame (G j)) {C : ℝ} (hC : 0≤C)
    (h : ∀ x∈S, ∀ y∈S,rowDot G x y ≤ rowDot F x y+C) :
    Real.log (μ.real S) + wickValue (cropLaw μ S) (fun _=>0) F - C/2 ≤
      wickValue μ (fun _=>0) G := by
  linarith only [crop_wick_budget μ hS hp hF hG hC h,full_wick_ge_crop μ hp hG]

end ProjectedOverlap
end SK
end
end
#print axioms SK.ProjectedOverlap.full_wick_ge_crop
#print axioms SK.ProjectedOverlap.crop_wick_budget
#print axioms SK.ProjectedOverlap.full_wick_ge_projected_crop
