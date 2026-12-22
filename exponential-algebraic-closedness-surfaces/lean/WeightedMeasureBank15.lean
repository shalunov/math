module
public import WeightedTrueTimeMeasure15
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15
variable {n:ℕ} {I:Type*} [Countable I]

/-- A single finite reference measure dominates even the countable rational
bank of diagonal polarizations. The Radon–Nikodym densities are locally
integrable even though their original coefficient measures need not be finite. -/
theorem countable_measure_densities (ν:I→Measure (Vec n)) (fi:∀i,IsFiniteMeasureOnCompacts (ν i)):
    ∃μ:Measure (Vec n),IsFiniteMeasure μ ∧ ∃D:I→Vec n→ℝ,
      (∀i,Measurable (D i)) ∧ (∀i x,0≤D i x) ∧ (∀i,LocallyIntegrable (D i) μ) ∧
      (∀i,∀g:Vec n→ℝ,(∫x,D i x*g x ∂μ)=∫x,g x ∂ν i) ∧
      (∀i,∀g:Vec n→ℂ,(∫x,(D i x:ℂ)*g x ∂μ)=∫x,g x ∂ν i):=by
  letI (i:I):IsFiniteMeasureOnCompacts (ν i):=fi i
  obtain ⟨μ,finite,ac,_⟩:=exists_isFiniteMeasure_absolutelyContinuous (Measure.sum ν)
  letI:IsFiniteMeasure μ:=finite
  have ab (i):ν i≪μ:=(Measure.absolutelyContinuous_sum_right (μs:=ν) i Measure.AbsolutelyContinuous.rfl).trans ac
  let D:=fun i x=>((ν i).rnDeriv μ x).toReal
  refine ⟨μ,finite,D,fun i=>(Measure.measurable_rnDeriv _ _).ennreal_toReal,fun _ _=>ENNReal.toReal_nonneg,?_,?_,?_⟩
  · intro i;apply locallyIntegrable_iff.mpr;intro K ck;exact Measure.integrableOn_toReal_rnDeriv (μ:=ν i) (ν:=μ) ck.measure_lt_top.ne
  · intro i g;exact integral_toReal_rnDeriv_mul (ab i)
  · intro i g;simpa only [Complex.real_smul] using integral_rnDeriv_smul (f:=g) (ab i)
end EAC.ResultI.Weighted15
end
