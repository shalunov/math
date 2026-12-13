/- Adapted from openai/math OAI, Apache-2.0, 0a7d702ba75db81ba09de7600adeefcd637588c1.
   Converted to Lean modules; explicit exports and upstream autoImplicit setting. -/
module

public import OAI.LinearAlgebra.MatrixExponent.Obstruction
public import OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard
public import OAI.LinearAlgebra.MatrixExponent.Rounds.Install

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true


/-!
# Reduction to the compression installation

Exact many-list hardness holds over all finite fields. The arithmetic
equality and the rectangular rigidity therefore reduce to the
compression construction over prime fields under shared prices.
-/

namespace OAI.LinearAlgebra.MatrixExponent

theorem contact_of_installations
    (rounds : ∀ (p : ℕ) [Fact p.Prime], Prices.SharedPrice (AlgebraicClosure (ZMod p)) →
      Rounds.Installable (ZMod p))
    (F : Type*) [Field F] : omega F = 9 / 4 ∧ Rectangle.Rigidity F :=
  contact_of_network_estimates (fun p _ => BatchDescent.hard (ZMod p))
    (fun p _ h => (rounds p h).reduction) F

end OAI.LinearAlgebra.MatrixExponent
