module

public import Pass6Composition
public import UnfrozenStrictPressure

@[expose] public section

namespace Paper3.Pass6

/-- The exact strict-unfrozen coefficient already has an original-pressure
upper and lower bound. It does not claim fixed-order volume convergence. -/
theorem unfrozenCorrection : UnfrozenCorrection := by
  intro β Γ hβ hΓ hstrict hthermal Φ hΦ
  exact Paper3.UnfrozenUpper.strict_unfrozen_envelopes_exact hβ hΓ.le Φ hΦ hstrict hthermal

/-- Branch-independent boundedness/even existence and both checked
coefficients close the original entire theorem once the two displayed
remaining clauses are proved. -/
theorem composeRemaining (huv : UnfrozenVolume) (hfc : FrozenCorrection) :
    Paper3.StrictThermalPressure :=
  compose huv unfrozenCorrection hfc

end Paper3.Pass6
#print axioms Paper3.Pass6.unfrozenCorrection
#print axioms Paper3.Pass6.composeRemaining
#print axioms FiniteOrderHelper.QuantumScore.strict_quantum_pressure_exact
