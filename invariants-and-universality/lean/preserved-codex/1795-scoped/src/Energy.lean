import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Data.Finset.Lattice.Basic

/-! Partitions on finite supports for §17.9. Omitted coordinates may be
left out: the admissible family is closed under passing to subsets. -/

namespace InvariantsUniversality.Omission

variable {ι : Type*}

/-- A finite packing by disjoint admissible pieces. -/
def Admissible (D : Finset ι → Prop) (s : Finset (Finset ι)) : Prop :=
  (∀ t ∈ s, D t) ∧ (s : Set (Finset ι)).PairwiseDisjoint id

/-- The partition functional on *squared* coordinates. Block weights may be
absorbed into the coordinates before evaluating the functional. -/
noncomputable def energy (p : ℝ) (s : Finset (Finset ι)) (g : ι → ℝ) : ℝ :=
  ∑ t ∈ s, (∑ i ∈ t, g i) ^ (p / 2)

end InvariantsUniversality.Omission
