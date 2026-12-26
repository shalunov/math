import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace PlanarHost

/-- Signed angular difference with a jump across the reference ray. -/
noncomputable def jump (a b : ℝ) : ℝ :=
  if a = b then 0 else if b < a then a - b - Real.pi else a - b + Real.pi

end PlanarHost
