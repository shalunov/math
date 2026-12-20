module
public import DLRLine


/-! Spectra -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {σ τ μ : Measure ℝ} {r s t ε : ℝ} {z : ℂ}

def squareLaw (σ : Measure ℝ) :=
  (σ.withDensity (fun w => ENNReal.ofReal (w^2))).map (fun w => w^2)
def cs (σ : Measure ℝ) (z : ℂ) := ∫ w, (w:ℂ)^2 / ((w:ℂ)^2 + z) ∂σ
def spectralC (τ : Measure ℝ) (z : ℂ) := ∫ y, ((y:ℂ)+z)⁻¹ ∂τ

theorem squarePos (a : ∀ᵐ w ∂σ, 0 < w) : ∀ᵐ y ∂squareLaw σ, 0 < y := by
  rw [squareLaw,ae_map_iff (by fun_prop) measurableSet_Ioi,ae_withDensity_iff (by fun_prop)]
  filter_upwards [a] with w h _
  exact sq_pos_of_pos h

theorem squareTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (σ : Measure ℝ) {f : ℝ → E} (m : Measurable f) [SecondCountableTopology E] :
    (∫ y, f y ∂squareLaw σ) = ∫ w, w^2 • f (w^2) ∂σ := by
  rw [squareLaw,integral_map (by fun_prop) m.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _)]

theorem squareInt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (σ : Measure ℝ) {f : ℝ → E} (m : Measurable f) [SecondCountableTopology E] :
    Integrable f (squareLaw σ) ↔ Integrable (fun w => w^2 • f (w^2)) σ := by
  rw [squareLaw,integrable_map_measure m.aestronglyMeasurable (by fun_prop)]
  have j := integrable_withDensity_iff_integrable_coe_smul (μ:=σ)
    (f:=fun w => Real.toNNReal (w^2)) (g:=fun w => f (w^2)) (by fun_prop)
  simpa only [Real.coe_toNNReal _ (sq_nonneg _),ENNReal.coe_nnreal_eq,ENNReal.ofReal_coe_nnreal,
    Function.comp_def] using j

theorem squareTransform (σ : Measure ℝ) (z : ℂ) : spectralC (squareLaw σ) z = cs σ z := by
  rw [spectralC,squareTest _ (by fun_prop)]
  simp only [cs,Complex.real_smul,Complex.ofReal_pow,div_eq_mul_inv]

theorem csAxis (σ : Measure ℝ) (s : ℝ) : cs σ ((s:ℂ)^2) = (stieltjes σ s : ℂ) := by
  simp only [cs,stieltjes,← integral_complex_ofReal,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_pow]

theorem squareStatic (a : ∀ᵐ w ∂σ, 0 < w) :
    (∫ y, y⁻¹ ∂squareLaw σ) = mass σ := by
  rw [squareTest _ (by fun_prop)]
  apply integral_congr_ae
  filter_upwards [a] with w h
  exact mul_inv_cancel₀ (pow_ne_zero 2 h.ne')

theorem squareStaticInt [IsFiniteMeasure σ] (a : ∀ᵐ w ∂σ, 0 < w) :
    Integrable (fun y => y⁻¹) (squareLaw σ) := by
  rw [squareInt _ (by fun_prop)]
  apply (integrable_const (1:ℝ)).congr
  filter_upwards [a] with w h
  exact (mul_inv_cancel₀ (pow_ne_zero 2 h.ne')).symm

end Marked
end
end


#check Marked.squarePos
#print axioms Marked.squarePos
#check Marked.squareTest
#print axioms Marked.squareTest
#check Marked.squareInt
#print axioms Marked.squareInt
#check Marked.squareTransform
#print axioms Marked.squareTransform
#check Marked.csAxis
#print axioms Marked.csAxis
#check Marked.squareStatic
#print axioms Marked.squareStatic
#check Marked.squareStaticInt
#print axioms Marked.squareStaticInt
