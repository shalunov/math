import IUHaydonIndex
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Metrizable.Urysohn

/-! The support of a measure concentrated on the zero tail is
homeomorphic to its image in a second-countable stage. -/

open MeasureTheory TopologicalSpace
namespace Haydon

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] (ν : Measure X)

theorem support_metrizable {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] (q : C(X,Y)) (b : Index → C(X,Bool)) (j : Index)
    (h : ∀ᵐ x ∂ν, ∀ i, j < i → b i x = false)
    (hs : ∀ x y, q x = q y → (∀ i, j < i → b i x = b i y) → x = y) :
    MetrizableSpace ν.support := by
  have closed : IsClosed {x : X | ∀ i, j < i → b i x = false} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (b i).continuous continuous_const
  have tail : ν.support ⊆ {x : X | ∀ i, j < i → b i x = false} :=
    Measure.support_subset_of_isClosed closed h
  let f : ν.support → Y := fun x => q x.val
  have hc : Continuous f := q.continuous.comp continuous_subtype_val
  have hi : Function.Injective f := by
    intro x y he
    exact Subtype.ext (hs _ _ he fun i hji =>
      (tail x.property i hji).trans (tail y.property i hji).symm)
  let _ : CompactSpace ν.support := isCompact_iff_compactSpace.mp ν.isClosed_support.isCompact
  let _ : SecondCountableTopology ν.support :=
    (hc.isClosedEmbedding hi).isEmbedding.secondCountableTopology
  exact metrizableSpace_of_t3_secondCountable _

#print axioms support_metrizable
end Haydon
