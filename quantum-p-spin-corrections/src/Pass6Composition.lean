module

public import Verified5
public import Paper3.EvenLimit
public import QuantumStrictPressure

@[expose] public section

open Filter
open scoped Topology
namespace Paper3.Pass6

def Selector (β Γ : ℝ) (Φ : ℕ → ℝ) : Prop :=
  ∀ p, Φ p = Paper3.lower β Γ p ∨ Φ p = Paper3.upper β Γ p

def UnfrozenVolume : Prop :=
  ∀ β Γ : ℝ, 0 < β → 0 < Γ → Paper3.free β Γ < Paper3.rem β → β < 2*Paper3.a →
    ∀ᶠ p in atTop, Paper3.volumeLimit β Γ p

def UnfrozenCorrection : Prop :=
  ∀ β Γ : ℝ, 0 < β → 0 < Γ → Paper3.free β Γ < Paper3.rem β → β < 2*Paper3.a →
    ∀ Φ : ℕ → ℝ, Selector β Γ Φ →
      Tendsto (fun p : ℕ => (p:ℝ)*(Φ p-β^2/4)) atTop (𝓝 (Γ^2))

def FrozenCorrection : Prop :=
  ∀ β Γ : ℝ, 0 < β → 0 < Γ → Paper3.free β Γ < Paper3.rem β → 2*Paper3.a < β →
    ∀ Φ : ℕ → ℝ, Selector β Γ Φ →
      Tendsto (fun p : ℕ => (p:ℝ)*(Φ p-(β*Paper3.a-Real.log 2))) atTop (𝓝 (Paper3.frozen1 β Γ))

/-- Structural check against the untouched project target. The only inputs
not supplied in this module are the explicitly stated classical clauses.
Neither this implication nor its inputs assert an unproved branch. -/
theorem compose (huv : UnfrozenVolume) (huc : UnfrozenCorrection) (hfc : FrozenCorrection) :
    Paper3.StrictThermalPressure := by
  intro β Γ hβ hΓ
  refine ⟨?_,?_,?_,?_⟩
  · intro p _
    exact Paper3.pressure_bounded p hβ.le hΓ.le
  · intro p hp he
    exact Paper3.volumeLimit_even hβ hΓ.le hp he
  · rintro (hq|⟨hc,ht⟩)
    · exact Paper3.Lap.quantum_exists hβ hΓ hq
    · exact huv β Γ hβ hΓ hc ht
  · intro Φ hΦ
    refine ⟨?_,?_,?_⟩
    · exact fun hq => FiniteOrderHelper.QuantumScore.strict_quantum_envelopes_exact hβ hΓ hq Φ hΦ
    · exact fun hc ht => huc β Γ hβ hΓ hc ht Φ hΦ
    · exact fun hc ht => hfc β Γ hβ hΓ hc ht Φ hΦ

end Paper3.Pass6
#print axioms Paper3.Pass6.compose
