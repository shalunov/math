/- Adapted from openai/math OAI, Apache-2.0, 0a7d702ba75db81ba09de7600adeefcd637588c1.
   Converted to Lean modules; explicit exports and upstream autoImplicit setting. -/
module

public import OAI.LinearAlgebra.MatrixExponent.Tagged.Tags

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true


namespace OAI.LinearAlgebra.MatrixExponent.Lookup

/-- The ordinary-width tagged permutation estimate. -/
def ShortTag (F : Type) [Field F] (p : ℝ) : Prop :=
  ∃ C : ℝ, ∀ w : ℕ, 1 ≤ w → ∃ v : ℕ,
    Net F (Tagged.inputs w (word w)) .unit (Tagged.tag F w (word w)) v ∧
    (v : ℝ) ≤ C * (2 : ℝ) ^ w * (w : ℝ) ^ p

end OAI.LinearAlgebra.MatrixExponent.Lookup
