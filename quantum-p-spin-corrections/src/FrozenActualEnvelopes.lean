module

public import FrozenActualFinal
public import FrozenFractionalEnvelopes

@[expose] public section

noncomputable section
open Filter
open scoped Topology
namespace Paper3.FrozenShort

/-- The printed frozen branch for the actual original disorder, no
    auxiliary assumptions, with thermodynamic limits before p and
    separately for either envelope. -/
theorem strict_frozen_envelopes_exact {β Γ : ℝ} (hβ : 2*a<β) (hΓ : 0≤Γ)
    (hstrict : free β Γ<rem β) (Φ : ℕ → ℝ)
    (hΦ : ∀ p, Φ p=Paper3.lower β Γ p ∨ Φ p=Paper3.upper β Γ p) :
    Tendsto (fun p : ℕ => (p:ℝ)*(Φ p-(β*a-Real.log 2))) atTop (𝓝 (frozen1 β Γ)) := by
  refine strict_frozen_envelopes_from_physical_join hβ hΓ hstrict ?_ Φ hΦ
  intro p m δ b hd hm hb hehalf heta
  exact crop_original_thermo_join p m hΓ hd hm hb hehalf heta

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.strict_frozen_envelopes_exact
