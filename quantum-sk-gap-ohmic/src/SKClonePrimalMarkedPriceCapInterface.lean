module
public import SKClonePrimalMarkedFiberDisintegration
public import SKGSampled

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped NNReal ENNReal Classical BigOperators
namespace SK

/-- Source-exact sampled interface separating the original marked
strong-support passage from Pass17's bundled duplicated native names.
It is definitionally the existing sampled cap; see the independent
compatibility lemma on the original strong-support import graph. -/
def R102PrimalMarkedPriceCap {Γ β : ℝ} (hb : 0<β)
    (K : Kern) (ρ : ProbabilityMeasure CloneRetained) (j : ℕ) : Prop :=
    ∀ᵐ x ∂ρ.toMeasure, ∃ (w : GridSpace β) (α : ProbabilityMeasure ↥Band) (z : ↥Band),
      GridGood Γ hb w ∧
      unitProfile Γ hb w=ᵐ[clock2] x.1 (j,j) ∧
      (∀ t∈Icc (0:ℝ) β, |profile Γ hb w t|≤1) ∧
      AdmissibleTop hb (x.1 (j,j)) α.toMeasure z ∧
      continuumPrice Γ β (shiftedMark (β^2/4) K (x.1 (j,j))) α.toMeasure =
        physicalF Γ β (shiftedMark (β^2/4) K (x.1 (j,j))) ∧
      z.val≤profile Γ hb w (β/2)

end SK
end
end
