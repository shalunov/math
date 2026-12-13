/- Adapted from openai/math OAI, Apache-2.0, 0a7d702ba75db81ba09de7600adeefcd637588c1.
   Converted to Lean modules; explicit exports and upstream autoImplicit setting. -/
module

public import OAI.LinearAlgebra.MatrixExponent.FieldFormula
public import OAI.LinearAlgebra.MatrixExponent.Integral.UpperBound

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true


/-! # The division-free exponent over nonzero commutative rings -/

namespace OAI.LinearAlgebra.MatrixExponent.Integral

theorem exponent_eq (A : Type*) [CommRing A] [Nontrivial A] {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    exponent A a b c = Rectangle.U a b c :=
  of_fields A ha hb hc (fun F _ => Rectangle.exponent_eq F ha hb hc)

theorem square_exponent (A : Type*) [CommRing A] [Nontrivial A] : exponent A 1 1 1 = 9 / 4 := by
  rw [exponent_eq A zero_le_one zero_le_one zero_le_one]
  norm_num [Rectangle.U, Rectangle.benchmark]

end OAI.LinearAlgebra.MatrixExponent.Integral
