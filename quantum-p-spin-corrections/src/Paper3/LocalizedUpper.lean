module

public import Paper3.ClassicalLaplace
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
theorem piece_jensen (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) (p : ℕ) (E : Set (Paths n)) :
    restricted n p β Γ E ≤ Real.log (∫ g, piece β Γ g E ∂disorder n p)/n := by
  have := bare_fin hβ hΓ
  let m := (law (bare β Γ) n).restrict E
  change (∫ g, Real.log (pathTrace m β g) ∂disorder n p)/n ≤
    Real.log (∫ g, pathTrace m β g ∂disorder n p)/n
  by_cases h : m = 0
  · simp [h,pathTrace]
  have hp : 0 < m.real Set.univ := ENNReal.toReal_pos
    (fun h' => h (Measure.measure_univ_eq_zero.mp h')) (measure_ne_top _ _)
  have hl := Real.log_le_log (Real.exp_pos _) (restricted_upper m hp p hβ)
  rw [Real.log_exp] at hl
  exact div_le_div_of_nonneg_right hl (Nat.cast_nonneg n)

theorem physical_bound (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) {E : (n : ℕ) → Set (Paths n)}
    (hs : SamePressure β Γ p E)
    (ht : Tendsto (fun n => Real.log (∫ g, piece β Γ g (E n) ∂disorder n p)/n)
      atTop (𝓝 r)) :
    Paper3.upper β Γ p ≤ r ∧ limsup (fun n => Distinct.pressure n p β Γ) atTop ≤ r := by
  have he := ht.sub hs
  rw [sub_zero] at he
  rw [(Distinct.envelopes p hβ hΓ).2,and_self]
  refine le_of_forall_gt_imp_ge_of_dense ?_
  intro b hb
  apply limsup_le_of_le (pressure_bounds p hβ hΓ).2.isCoboundedUnder_le
  filter_upwards [he.eventually_lt_const hb] with n hn
  linarith [piece_jensen hβ hΓ p (E n)]

theorem quantum_ceiling (hβ : 0 < β) (hΓ : 0 ≤ Γ) (hq : rem β < free β Γ) :
    ∃ b, Shrinks b ∧ ∀ᶠ p in atTop,
      let v := free β Γ + sSup (values (bare β Γ) p β (b p))
      Paper3.upper β Γ p ≤ v ∧ limsup (fun n => Distinct.pressure n p β Γ) atTop ≤ v := by
  obtain ⟨b,hb,hh⟩ := quantum_pressure hβ hΓ hq
  exact ⟨b,hb,hh.mono fun p hp => physical_bound hβ.le hΓ hp.1
    (restricted_laplace hβ.le hΓ p (hb.2.2 p).1)⟩

theorem classical_ceiling (hβ : 0 < β) (hΓ : 0 ≤ Γ) (hc : free β Γ < rem β) :
    ∃ b, Shrinks b ∧ ∀ᶠ p in atTop,
      let v := sSup (shapeValues β Γ p (b p))
      Paper3.upper β Γ p ≤ v ∧ limsup (fun n => Distinct.pressure n p β Γ) atTop ≤ v := by
  obtain ⟨b,hb,hh⟩ := classical_pressure hβ hΓ hc
  exact ⟨b,hb,hh.mono fun p hp => physical_bound hβ.le hΓ hp.1
    (classical_laplace hβ hΓ p (hb.2.2 p).1)⟩
end Paper3.Lap
