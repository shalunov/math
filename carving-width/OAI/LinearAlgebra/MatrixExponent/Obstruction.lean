/- Adapted from openai/math OAI, Apache-2.0, 0a7d702ba75db81ba09de7600adeefcd637588c1.
   Converted to Lean modules; explicit exports and upstream autoImplicit setting. -/
module

public import OAI.LinearAlgebra.MatrixExponent.Rectangle
public import OAI.LinearAlgebra.MatrixExponent.Routing.Square
public import OAI.LinearAlgebra.MatrixExponent.Routing.Dual
public import OAI.LinearAlgebra.MatrixExponent.Tagged.Reduction
public import OAI.LinearAlgebra.MatrixExponent.Iteration
public import OAI.LinearAlgebra.MatrixExponent.Shaving.Network

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true


/-!
# The two alternatives on the spectral space

Failure of shared pricing forces contact on a tripod. Shared pricing
supplies both kinds of sorting and local concentration. Two network
estimates over prime fields would exclude this second alternative.
-/

namespace OAI.LinearAlgebra.MatrixExponent

/-- Square equality and rectangular rigidity follow simultaneously. -/
theorem contact_of_network_estimates
    (hard : ∀ (p : ℕ) [Fact p.Prime], Tagged.Hard (ZMod p))
    (stage : ∀ (p : ℕ) [Fact p.Prime], Prices.SharedPrice (AlgebraicClosure (ZMod p)) →
      ArityReduction (ZMod p))
    (F : Type*) [Field F] : omega F = 9 / 4 ∧ Rectangle.Rigidity F := by
  apply Rectangle.of_prime_fields _ F
  intro p _
  apply contact_of_not_shared
  intro sync
  obtain ⟨q, hq, hq', sort⟩ := Routing.sorting_of_shared_price sync
  have shrink := compresses_of_stages hq hq' sort (stage p sync)
  exact incompatible (seed _) (Tagged.manyList_of_tag (hard p)) shrink.lists

end OAI.LinearAlgebra.MatrixExponent
