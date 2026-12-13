/- Adapted from openai/math OAI, Apache-2.0, 0a7d702ba75db81ba09de7600adeefcd637588c1.
   Converted to Lean modules; explicit exports and upstream autoImplicit setting. -/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true


/-! # The one-sided coordinate derivatives of an exponent -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Set

def vary (L : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) (e : Fin 3) (t : ℝ) : ℝ :=
  ![L (a + t) b c, L a (b + t) c, L a b (c + t)] e

def partialRight (L : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) (e : Fin 3) : ℝ :=
  derivWithin (vary L a b c e) (Ici 0) 0

end OAI.LinearAlgebra.MatrixExponent.Rectangle
