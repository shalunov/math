import IUHaydonCoordinates
import DPSquare

/-! Invariants and Universality, Proposition 11.9.8, new:atom:dp45.
The already checked constant-zero construction supplies an alternate
witness H. Both multiplicities are computed on its single Borel square.
No identification with the historical compactum is asserted. -/

open MeasureTheory TopologicalSpace Cardinal
open InvariantsAndUniversality.MeasureGeometry

namespace DP45

attribute [local instance] Haydon.terminalMeas Haydon.terminalBorel

/-- Dales–Plebanek Problem 4.5 under the two printed cardinal assumptions.
The second assumption is retained as stated. The square calculation needs CH alone. -/
theorem dales_plebanek_problem_4_5
    (hCH : Cardinal.continuum.{0} = ℵ₁) (_hG : (2 : Cardinal.{0}) ^ 𝔠 = ℵ_ 2) :
    ∃ (K : Type) (t : TopologicalSpace K), CompactSpace K ∧ T2Space K ∧ #K = 𝔠 ∧
      @absoluteRadonMaharamMultiplicity K (borel K) t ℵ₀ = 𝔠 ∧
      @absoluteRadonMaharamMultiplicity K (borel K) t ℵ₁ = 2 ^ 𝔠 := by
  obtain ⟨_, W, _, _, hc, ht, _, hH, _, _, ⟨B, hB, hsize⟩, _, ρ, hp, hr, _, _, hu, hs⟩ :=
    Haydon.zero_choice hCH
  let H := Haydon.terminal W
  let : MeasurableSpace (H × H) := borel (H × H)
  have : BorelSpace (H × H) := ⟨rfl⟩
  have sameType : Haydon.absoluteMeasuredType ρ = absoluteMeasuredType ρ := rfl
  have hρ : ℵ₀ < absoluteMeasuredType ρ := hu.trans_eq sameType
  obtain ⟨hK, h0, h1⟩ :=
    haydon_square (H := H) (B := B) hCH hH hB hsize.le ρ hρ hs
  exact ⟨H × H, inferInstance, inferInstance, inferInstance, hK, h0, h1⟩

#check @dales_plebanek_problem_4_5
#print axioms dales_plebanek_problem_4_5
end DP45
