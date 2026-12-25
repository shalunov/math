module
public import IU1183MapSpace
@[expose] public section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
noncomputable section

/-- The finite simplex of weights supported in `s`, including all its faces. -/
def MixFace {I : Type*} (s : Finset I) : Set (I → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ (∀ i, i ∉ s → w i = 0) ∧ ∑ i ∈ s, w i = 1}

end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
