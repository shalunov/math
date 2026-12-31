import Lipecki2018.Control
import Lipecki2018.Band

/-! Lipecki, Ricerche di Matematica 67 (2018), p. 594, question following Theorem 4. -/
open Set MeasureTheory
namespace Lipecki2018
variable {Ω : Type*} {M N R : Set (Set Ω)} {μ : Set Ω → ℝ}

/-- Simultaneous principal band control in both formulations, for the same controller.
Neither separability nor atomicity of the base quasi-measure is needed. -/
theorem common_controller (m : IsSetAlgebra M) (n : IsSetAlgebra N)
    (j : R = generateSetAlgebra (M ∪ N)) (hc : N.Countable)
    (s : Superatomic N) (h : Charge M μ) :
    ∃ τ, Charge R τ ∧ ∀ ν, Extends M R μ ν → AC R ν τ ∧ InBand R ν τ := by
  subst R
  obtain ⟨τ,t,c⟩ := simultaneous_ac m n hc s h
  exact ⟨τ,t,fun ν v => ⟨c ν v,ac_in_band join_algebra t (c ν v)⟩⟩

/-- Theorem 4(a) for an arbitrary finite positive additive base charge. -/
theorem after_theorem_4 (m : IsSetAlgebra M) (n : IsSetAlgebra N)
    (j : R = generateSetAlgebra (M ∪ N)) (hc : N.Countable)
    (s : Superatomic N) (h : Charge M μ) :
    BandDominated M R μ := by
  obtain ⟨τ,t,c⟩ := common_controller m n j hc s h
  exact ⟨τ,t,fun ν v => (c ν v).2⟩

end Lipecki2018
