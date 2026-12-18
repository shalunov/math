module

public import Pass6QuantumUnfrozen
public import UnfrozenVolumeExact

@[expose] public section

namespace Paper3.Pass6

theorem unfrozenVolume : UnfrozenVolume :=
  fun β Γ hβ hΓ hc ht => Paper3.UnfrozenVolume.strict_unfrozen_volume_exact hβ hΓ hc ht

/-- Only the strict frozen pressure correction remains an explicit input. -/
theorem composeFrozen (hfc : FrozenCorrection) : Paper3.StrictThermalPressure :=
  composeRemaining unfrozenVolume hfc

end Paper3.Pass6
#print axioms Paper3.Pass6.unfrozenVolume
#print axioms Paper3.Pass6.composeFrozen
