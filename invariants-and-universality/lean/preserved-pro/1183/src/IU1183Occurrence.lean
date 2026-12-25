module
public import IU1183Binary
public import IU1183Bits
public import IU1183Coin
public import IU1183Density
import all IU1183WeakStar
import all MeasureGeometry
import all Solution
@[expose] public section
open MeasureTheory Set Function Topology
open scoped ENNReal Cardinal
open InvariantsAndUniversality.MeasureExtensions
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open Representation
open scoped SignedVariation
attribute [local instance] stoneBorel stoneBorelSpace
set_option maxHeartbeats 1400000
universe u

/-- The example before applying the cited Hilbert-space theorem. The cylinder
algebra has arbitrarily many independent bits. One new binary coordinate
over its measure algebra gives precisely the two-label map space. -/
theorem fair_coin_example (I : Type u) [Infinite I] :
    let μ := stoneLaw (coinCharge I)
    letI : IsProbabilityMeasure μ := stoneLaw_prob (coinCharge_probability I)
    let K := binary (EventMeasureAlgebra μ)
    IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
    DenselyOrdered (EventMeasureAlgebra μ) ∧
    IsLeast {κ : Cardinal.{u} | ∃ D : Set (EventMeasureAlgebra μ), Dense D ∧ #D = κ} (#I) ∧
    ∃ m : FinitePositiveEventCharge (base K),
      m.value ⟨univ,(base K).univ_mem⟩ = 1 ∧ NullSingletonClass (stoneLaw m) ∧
      ∃ e : MapSpace μ Bool ≃ₜ normBoundary (liftLaw m (inclusion K)),
        (∀ a b, dist (e a) (e b) = 2 * dist a b) ∧
        Nonempty (MapSpace μ Bool ≃ₜ weakBoundary (liftLaw m (inclusion K))) := by
  let μ := stoneLaw (coinCharge I)
  let : IsProbabilityMeasure μ := stoneLaw_prob (coinCharge_probability I)
  let : NullSingletonClass μ := coinCharge_atomless I
  let : μ.Regular := (rawChargeRadon (coinCharge I)).2
  let : DenselyOrdered (EventMeasureAlgebra μ) :=
    event_denselyOrdered μ (rawStoneHat_basis_all_clopens (coinAlgebra I))
  have hd := stone_density (coinCharge I) (coinAlgebra_card I) coinEvent
    (fun _ _ h => coinEvent_distance h)
  obtain ⟨m,hm,ha,e,ed,⟨f⟩⟩ := binary_boundary (EventMeasureAlgebra μ)
  obtain ⟨g⟩ := bit_model μ
  refine ⟨inferInstance,inferInstance,inferInstance,hd,m,hm,ha,g.toHomeomorph.trans e,
    fun a b => ?_,⟨g.toHomeomorph.trans f⟩⟩
  exact (ed (g a) (g b)).trans (congrArg (2 * ·) (g.dist_eq a b))

#print axioms fair_coin_example
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
