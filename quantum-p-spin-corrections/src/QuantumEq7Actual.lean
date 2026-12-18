module

public import QuantumEq7
public import FreePhysicalCircleAE
public import Mathlib.Tactic.NormNum

@[expose] public section

open MeasureTheory Filter Set InformationTheory
open scoped ENNReal Topology
namespace FiniteOrderHelper.QuantumLocal

theorem mismatch_eq_arc_integrand (β r : ℝ) (w : Paper3.Loop) (t : ℝ) :
    mismatch β r (w,t) =
      (1-Paper3.FreePair.pair w (t,Paper3.FreePair.Circle.shifted β r t))/2 := by
  unfold mismatch Paper3.FreePair.pair Paper3.FreePair.pm
  change (if Paper3.value w t ≠ Paper3.value w (circleNext β r t) then 1 else 0) =
    (1-(if Paper3.value w t then 1 else -1)*
       (if Paper3.value w (circleNext β r t) then 1 else -1))/2
  generalize Paper3.value w t = b
  generalize Paper3.value w (circleNext β r t) = c
  cases b <;> cases c <;> norm_num

theorem actual_arc_integral (β r : ℝ) (w : Paper3.Loop) :
    (∫ t in Icc 0 β, mismatch β r (w,t)) = Paper3.FreePair.Circle.F β r w := by
  rw [Paper3.FreePair.Circle.F, setIntegral_congr_set Ico_ae_eq_Icc]
  exact integral_congr_ae (ae_of_all _ fun t => mismatch_eq_arc_integrand β r w t)

/-- Equation (7) for the actual normalized loop law, with the independently
checked arc geometry imported. Covers the strict quantum analysis' entire
0≤r≤β/2 range, in fact all 0≤r≤β. -/
theorem integrated_actual_eq7 {β Γ r : ℝ} (hβ : 0 < β) (hΓ : 0 ≤ Γ)
    (hr : r ∈ Icc 0 β) (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν]
    (hfin : klDiv ν (JumpVariance.μ β Γ) ≠ ⊤)
    (hsmall : (klDiv ν (JumpVariance.μ β Γ)).toReal ≤ 1) :
    (∫ t in Icc 0 β, |qcorr β r ν t-qcorr β r (JumpVariance.μ β Γ) t|) ≤
      2*r*(1+2*(∫ w, (JumpVariance.J w)^2*Real.exp (JumpVariance.J w) ∂(JumpVariance.μ β Γ))) *
      Real.sqrt ((klDiv ν (JumpVariance.μ β Γ)).toReal) := by
  apply eq7_from_arc_bound hβ.le hΓ hr.1 ν hfin hsmall
  have h := Paper3.FreePair.Circle.upper_and_ratio_ae (Γ:=Γ) hβ
  change ∀ᵐ w ∂(JumpVariance.μ β Γ), _ at h
  filter_upwards [h] with w hw
  rw [actual_arc_integral]
  exact hw.1 r hr

end FiniteOrderHelper.QuantumLocal
#print axioms FiniteOrderHelper.QuantumLocal.integrated_actual_eq7
