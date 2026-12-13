module

public import Mathlib

@[expose] public section

namespace OMA.S_mo_258842

def rectangles : Set (Set (ℝ × ℝ)) :=
  {S | ∃ A B : Set ℝ, S = A ×ˢ B}

def AllSetsGeneratedByRectangles : Prop :=
  ∀ S : Set (ℝ × ℝ), @MeasurableSet _ (MeasurableSpace.generateFrom rectangles) S

def AllContinuumFamiliesCountablyGenerated : Prop :=
  ∀ F : Set (Set ℝ), Nonempty (↥F ≃ ℝ) →
    ∃ C : Set (Set ℝ), C.Countable ∧
      ∀ S ∈ F, @MeasurableSet ℝ (MeasurableSpace.generateFrom C) S


end OMA.S_mo_258842
