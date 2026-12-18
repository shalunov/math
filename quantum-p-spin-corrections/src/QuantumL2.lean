module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Moments.Variance

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped Topology ENNReal InnerProductSpace
namespace FiniteOrderHelper.QuantumLocal

/-- From genuine real L² convergence, obtain convergence of mean, second
moment and variance. The constant one is in L² because μ is a probability law. -/
theorem L2_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Lp ℝ 2 μ} {Y : Lp ℝ 2 μ}
    (hL2 : Tendsto X atTop (𝓝 Y)) :
    Tendsto (fun p : ℕ => ∫ w, X p w ∂μ) atTop (𝓝 (∫ w, Y w ∂μ)) ∧
    Tendsto (fun p : ℕ => ∫ w, (X p w)^2 ∂μ) atTop (𝓝 (∫ w, (Y w)^2 ∂μ)) ∧
    Tendsto (fun p : ℕ => variance (X p) μ) atTop (𝓝 (variance Y μ)) := by
  let e : Lp ℝ 2 μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ univ) 1
  have he (f : Lp ℝ 2 μ) : (⟪e,f⟫_ℝ) = ∫ w, f w ∂μ := by
    simpa only [e,setIntegral_univ] using
      (L2.inner_indicatorConstLp_one MeasurableSet.univ (measure_ne_top μ univ) f)
  have hh := (tendsto_const_nhds (x := e)).inner (𝕜 := ℝ) hL2
  have hMean : Tendsto (fun p : ℕ => ∫ w, X p w ∂μ) atTop (𝓝 (∫ w, Y w ∂μ)) := by
    simpa only [he] using hh
  have hs (f : Lp ℝ 2 μ) : (⟪f,f⟫_ℝ) = ∫ w, (f w)^2 ∂μ := by
    rw [L2.inner_def]
    simp [Real.inner_apply,pow_two]
  have hSecond : Tendsto (fun p : ℕ => ∫ w, (X p w)^2 ∂μ) atTop (𝓝 (∫ w, (Y w)^2 ∂μ)) := by
    simpa only [hs] using hL2.inner (𝕜 := ℝ) hL2
  have hvar (f : Lp ℝ 2 μ) : variance f μ =
       (∫ w, (f w)^2 ∂μ)-(∫ w, f w ∂μ)^2 := variance_eq_sub (Lp.memLp f)
  exact ⟨hMean,hSecond,by simpa only [hvar] using hSecond.sub (hMean.pow 2)⟩

end FiniteOrderHelper.QuantumLocal
#print axioms FiniteOrderHelper.QuantumLocal.L2_moments
