module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace SKFock

open Filter MeasureTheory
open scoped Topology ENNReal

def physicalCubicClipValue (R x : ℝ) : ℝ := (max (-R) (min R x))^3

theorem physicalCubicClipValue_abs_le {R : ℝ} (hR : 0≤R) (x : ℝ) :
    |physicalCubicClipValue R x|≤|x|^3 := by
  have h : |max (-R) (min R x)|≤|x| := by
    apply abs_le.mpr
    refine ⟨(le_min ?_ (neg_abs_le x)).trans (le_max_right ..),max_le ?_ ?_⟩
    · exact (neg_nonpos.mpr (abs_nonneg x)).trans hR
    · exact (neg_nonpos.mpr hR).trans (abs_nonneg x)
    · exact (min_le_right _ _).trans (le_abs_self x)
  exact (abs_pow _ _).trans_le (pow_le_pow_left₀ (abs_nonneg _) h _)

theorem physicalCubicClipValue_tendsto (x : ℝ) :
    Tendsto (fun R=>physicalCubicClipValue R x) atTop (𝓝 (x^3)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop |x|] with R hR
  have hh := abs_le.mp hR
  rw [physicalCubicClipValue,min_eq_right hh.2,max_eq_right hh.1]

/-- Unclip on an actual ground vector after its true cubic operator has
been identified as multiplication in physical coordinates. Only the
original graph-domain L² witness is consumed; no unbounded thermal trace
is needed. This is valid in each actual spin slice. -/
theorem original_spatial_cubic_ground_unclip {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (Q : X→ℝ) (hQ : Measurable Q)
    (ψ B₃ : Lp ℝ 2 μ)
    (hB₃ : B₃=ᵐ[μ] (fun x=>Q x^3*ψ x)) :
    Tendsto (fun R=>∫ x,physicalCubicClipValue R (Q x)*(ψ x)^2 ∂μ)
      atTop (𝓝 (∫ x,B₃ x*ψ x ∂μ)) := by
  have hI : Integrable (fun x=>B₃ x*ψ x) μ := (Lp.memLp B₃).integrable_mul (Lp.memLp ψ)
  have hB : Integrable (fun x=>|B₃ x*ψ x|) μ := hI.abs
  apply tendsto_integral_filter_of_dominated_convergence (fun x=>|B₃ x*ψ x|)
  · exact .of_forall (fun R=>by
      have hF : Measurable (fun y : ℝ=>physicalCubicClipValue R y) := by
        unfold physicalCubicClipValue
        fun_prop
      exact ((hF.comp hQ).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable ψ).pow 2)))
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
    filter_upwards [hB₃] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (ψ x)),hx]
    calc
      _ ≤ |Q x|^3*(ψ x)^2 :=
        mul_le_mul_of_nonneg_right (physicalCubicClipValue_abs_le hR _) (sq_nonneg _)
      _ = _ := by
        symm
        rw [abs_mul,abs_mul,abs_pow,mul_assoc,←pow_two,sq_abs]
  · exact hB
  · filter_upwards [hB₃] with x hx
    rw [hx]
    have h := (physicalCubicClipValue_tendsto (Q x)).mul_const ((ψ x)^2)
    convert h using 2
    ring

end SKFock

#print axioms SKFock.original_spatial_cubic_ground_unclip
