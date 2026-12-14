/- Adapted from openai/math OAI, Apache-2.0, 0a7d702ba75db81ba09de7600adeefcd637588c1.
   Converted to Lean modules; explicit exports and upstream autoImplicit setting. -/
module

public import OAI.LinearAlgebra.SpectralBooks.Fermion.WickPolynomial

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true



/-! # Scalar contractions between finite fermionic fields -/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

namespace Fermion

/-- The scalar obtained when the annihilation part of one field crosses the
creation part of the other, with the modes truncated at `N`. -/
noncomputable def contractionPolynomial (N : ℕ) (f g : FieldLabel) : LaurentPolynomial ℤ :=
  ∑ r : Fin N, annihilationCoeff f r.val * creationCoeff g r.val

end Fermion

end SpectralBooks
end LinearAlgebra
end OAI
