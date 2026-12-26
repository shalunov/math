import AlgebraBounds1645

/-! Boundary of Universality §16.4.5, uni:jump, 3720–3736.
The full assembly is conditional on the single-object Boolean
constructions in JumpAPI1645. The decoder spectrum is unconditional
under the printed assumptions, via IU1645.decoderSpectrum. -/
set_option autoImplicit false
set_option warningAsError true
namespace IU1645
open Cardinal
universe u

theorem jump_of_algebra {κ : Cardinal.{u}} (h : GCH.{u}) (hk : κ = host)
    (producer : AlgebraProducer κ) : Jump κ := by
  have d := decoderSpectrum h hk
  exact ⟨d,
    fun a ha hak hsmall => smallAlgebra d ha hak hsmall (producer a ha hak),
    fun a ha hak => largeAlgebra d ha hak (producer a ((aleph0_le_aleph _).trans ha) hak)⟩

end IU1645
#print axioms IU1645.jump_of_algebra
