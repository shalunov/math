import Mathlib.MeasureTheory.MeasurableSpace.Basic

namespace RNC

/-- A Borel partial bijection represented by a measurable domain and total extensions
of the forward map and of its inverse on the image. -/
structure Chart (X : Type) [MeasurableSpace X] where
  f : X → X
  g : X → X
  s : Set X
  hf : Measurable f
  hg : Measurable g
  hs : MeasurableSet s
  inv : ∀ x ∈ s, g (f x) = x

end RNC
