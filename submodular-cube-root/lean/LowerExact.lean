import CubeRootTargets
import Randomized

namespace CubeRoot

/-- All three lower bounds, with a separate eventual constant for each
polynomial sketch length or training-sample budget. -/
theorem lowerBounds : theorem3 :=
  ⟨coverage_rate, sketch_rate, learning_rate⟩

end CubeRoot
