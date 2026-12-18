module

public import Pass6WithOddVolume
public import FrozenActualEnvelopes

@[expose] public section

namespace Paper3.Pass6

theorem frozenCorrection : FrozenCorrection := by
  intro β Γ hβ hΓ hc ht Φ hΦ
  exact Paper3.FrozenShort.strict_frozen_envelopes_exact ht hΓ.le hc Φ hΦ

/-- The exact original target, with no caller-supplied analytic assumptions
other than the hypotheses already written in Paper3.StrictThermalPressure. -/
theorem strictThermalPressure : Paper3.StrictThermalPressure :=
  composeFrozen frozenCorrection

end Paper3.Pass6

example : Paper3.StrictThermalPressure := Paper3.Pass6.strictThermalPressure

#print axioms Paper3.Pass6.frozenCorrection
#print axioms Paper3.Pass6.strictThermalPressure
