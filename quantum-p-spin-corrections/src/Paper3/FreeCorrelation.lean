module

public import Paper3.JumpParity
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {μ ν : Measure Loop} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {h f : Loop → ℝ} {δ ε r : ℝ}
variable {s t : ℝ}
def freeCorr (β Γ r : ℝ) := Real.cosh (Γ*(β-2*r)) / Real.cosh (β*Γ)

theorem free_pair (hΓ : 0 ≤ Γ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ β) :
    (∫ x, pair x (s,t) ∂bare β Γ) = Real.cosh (Γ*(β-2*(t-s))) := by
  have := bare_fin (hs.trans (hst.trans ht)) hΓ
  have hi := (pair_site (s,t)).int (bare β Γ)
  unfold bare at hi ⊢
  rw [integral_sum_measure hi,← (even_exp _).tsum_eq]
  apply tsum_congr
  intro k
  have hfin : IsFiniteMeasure (cube β k) := by unfold cube;infer_instance
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),
    integral_add_measure ((pair_site _).int _) ((pair_site _).int _),
    cube_corr hs hst ht,cube_corr hs hst ht,smul_eq_mul,mul_pow]
  ring

theorem free_corr (hΓ : 0 ≤ Γ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ β) :
    corr (unitLaw (bare β Γ)) (s,t) = freeCorr β Γ (t-s) := by
  rw [corr,unit_avg,avg,free_pair hΓ hs hst ht,bare_real (hs.trans (hst.trans ht)) hΓ,freeCorr]

theorem free_circle (hΓ : 0 ≤ Γ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ β) :
    corr (unitLaw (bare β Γ)) (s,t) = freeCorr β Γ (min (t-s) (β-(t-s))) := by
  rw [free_corr hΓ hs hst ht]
  rcases le_total (t-s) (β-(t-s)) with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h,freeCorr,freeCorr,show Γ*(β-2*(β-(t-s))) = -(Γ*(β-2*(t-s))) by ring,
    Real.cosh_neg]
end Paper3.Lap
