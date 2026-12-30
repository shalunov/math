import FirstJump.Scalar.Polynomial
import Mathlib.MeasureTheory.Measure.Prod

open Set MeasureTheory
open scoped ENNReal
namespace FirstJump.Scalar
noncomputable section

def uniform01 : Measure ℝ := volume.restrict (Icc 0 1)
instance : IsProbabilityMeasure uniform01 :=
  ⟨by simp [uniform01,Real.volume_Icc]⟩

/-- Condition on the second uniform coefficient. -/
theorem marginal_real {b : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) {U : Set ℝ} (hu : MeasurableSet U) :
    (uniform01.prod uniform01) ((fun p : ℝ × ℝ => poly p.1 p.2 b) ⁻¹' U) ≤
      ENNReal.ofReal (rate b) * uniform01 U := by
  let F := fun p : ℝ × ℝ => poly p.1 p.2 b
  have hf : Measurable F := by unfold F poly; fun_prop
  rw [Measure.prod_apply_symm (hu.preimage hf)]
  refine (lintegral_mono_ae (g:=fun _ => ENNReal.ofReal (rate b) * uniform01 U) ?_).trans
    (by simp)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))] with t ht
  change uniform01 ((fun s => poly s t b) ⁻¹' U) ≤ _
  unfold uniform01
  rw [Measure.restrict_apply' measurableSet_Icc,Measure.restrict_apply' measurableSet_Icc,
    ← row_preimage hb t]
  exact measure_mono (fun _ h => ⟨h.1,poly_maps h.2 ht (Ioo_subset_Icc_self hb)⟩)

/-- The coefficient square can only reduce the full affine preimage measure. -/
theorem joint_real {b d : ℝ} (hb : b ∈ Ioo (0:ℝ) 1) (hd : d ∈ Ioo (0:ℝ) 1)
    (hne : b ≠ d) (U : Set (ℝ × ℝ)) :
    (uniform01.prod uniform01)
       ((fun p : ℝ × ℝ => (poly p.1 p.2 b, poly p.1 p.2 d)) ⁻¹' U) ≤
      ENNReal.ofReal (density b d) * (uniform01.prod uniform01) U := by
  unfold uniform01
  rw [Measure.prod_restrict,Measure.restrict_apply' (measurableSet_Icc.prod measurableSet_Icc),
    Measure.restrict_apply' (measurableSet_Icc.prod measurableSet_Icc)]
  change volume _ ≤ _ * volume (U ∩ _)
  rw [← pair_preimage hb hd hne]
  exact measure_mono fun _ h =>
    ⟨h.1,poly_maps h.2.1 h.2.2 (Ioo_subset_Icc_self hb),
      poly_maps h.2.1 h.2.2 (Ioo_subset_Icc_self hd)⟩

end
end FirstJump.Scalar
