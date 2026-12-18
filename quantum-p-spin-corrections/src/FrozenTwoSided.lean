module

public import FrozenCropLocalization
public import FrozenCoefficient

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Classical Topology
namespace Paper3.FrozenShort

/-- Exact frozen coefficient for either envelope, without asserting a
    below-leading fixed-odd-order volume limit. -/
theorem frozen_envelopes_of_upper {β Γ : ℝ} (hβ : 0≤β) (hΓ : 0≤Γ)
    (hUP : ∀ ε : ℝ, 0<ε → ∀ᶠ p : ℕ in atTop,
      (p:ℝ)*(Paper3.upper β Γ p-(β*a-Real.log 2))≤frozen1 β Γ+ε)
    (Φ : ℕ → ℝ) (hΦ : ∀ p, Φ p=Paper3.lower β Γ p ∨ Φ p=Paper3.upper β Γ p) :
    Tendsto (fun p : ℕ => (p:ℝ)*(Φ p-(β*a-Real.log 2))) atTop (𝓝 (frozen1 β Γ)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [FrozenTrial.either_envelope_lower_coefficient β Γ hβ hΓ Φ hΦ
      (half_pos (sub_pos.mpr hb))] with p hp
    linarith
  · intro b hb
    filter_upwards [hUP ((b-frozen1 β Γ)/2) (half_pos (sub_pos.mpr hb))] with p hp
    have hΦ' : Φ p≤Paper3.upper β Γ p := by
      rcases hΦ p with h|h
      · rw [h]
        exact liminf_le_limsup (Thermo.pressure_bounds p hβ hΓ).1 (Thermo.pressure_bounds p hβ hΓ).2
      · exact h.le
    have hM := mul_le_mul_of_nonneg_left (sub_le_sub_right hΦ' (β*a-Real.log 2))
      (Nat.cast_nonneg p : 0≤(p:ℝ))
    linarith

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.frozen_envelopes_of_upper
