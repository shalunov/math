module

public import IU1143SumArrow
public import IU1143ChangingTheBaseActualPrincipalCarrierBandTransport
public import IU1143ChangingTheBaseActualMarkedPastingFromPush

@[expose] public section
open MeasureTheory Set Function Filter
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
set_option maxHeartbeats 800000
variable {I J M W Y : Type*} {V : I → Type*} [∀ i, MeasurableSpace (V i)]
variable [MeasurableSpace W] [MeasurableSpace Y]
local instance : MeasurableSpace (Σ i, V i) := SumBandSigma V

/-- The full marked-family conditions from the same chosen isometry on each actual slot.
The index of the family of full lifts is independent of the index of the summands. -/
theorem actualCoupledPhysical_markedFamily
    (R : ∀ i, Measure (V i)) [∀ i, IsFiniteMeasure (R i)]
    (S : I → Measure W) [∀ i, IsFiniteMeasure (S i)]
    (U : ∀ i, Lp ℝ 1 (R i) →ₗᵢ[ℝ] Lp ℝ 1 (S i))
    {p : ∀ i, V i → Y} {q : W → Y} {H : J → Measure W}
    (hp : ∀ i, Measurable (p i)) (hq : Measurable q)
    (_hPos : ∀ i f, 0 ≤ f → 0 ≤ U i f)
    (hMarked : ∀ i (C : Set Y), MeasurableSet C → ∀ f,
      (∫ w in q ⁻¹' C, U i f w ∂(S i)) = ∫ z in p i ⁻¹' C, f z ∂(R i))
    (hS : ∀ i, CountablyGeneratedAC H (S i))
    (hDisjoint : Pairwise (Function.onFun Measure.MutuallySingular S))
    (P : M → Measure (Σ i, V i)) [∀ j, IsFiniteMeasure (P j)] (ν : Measure Y)
    (hP : ∀ j, CountablyGeneratedAC (sumBandReferences R) (P j))
    (hPm : ∀ j, (P j).map (sumBandProjection p) = ν) :
    ∃ T : M → Measure W,
      (∀ j, IsFiniteMeasure (T j) ∧ CountablyGeneratedAC H (T j) ∧ (T j).map q = ν) ∧
      MarkedBasePasting P T (sumBandProjection p) q ∧
      ∀ i j, overlapDistance (T i) (T j) = overlapDistance (P i) (P j) := by
  have hInt (i : I) (f : Lp ℝ 1 (R i)) :
      (∫ w, U i f w ∂(S i)) = ∫ z, f z ∂(R i) := by
    simpa only [preimage_univ, Measure.restrict_univ] using hMarked i univ MeasurableSet.univ f
  let D (i : I) := actualCarrierBandTransport (R i) (S i) (U i) (hInt i)
  have mark (i : I) (v : Measure (V i)) [IsFiniteMeasure v] (hv : v ≪ R i) :
      ((D i).map v).map q = v.map (p i) := by
    ext C hC
    rw [Measure.map_apply hq hC, Measure.map_apply (hp i) hC]
    exact actualCarrierBandTransport_cut (R i) (S i) (U i) (hInt i) v hv
      (hp i hC) (hq hC) (hMarked i C hC)
  have sing (i : I) : PreservesPhysicalSingularity (D i) := by
    intro a b _ _ ha hb h
    obtain ⟨K, _, ha'⟩ := ha
    obtain ⟨L, _, hb'⟩ := hb
    exact actualCarrierBandTransport_singular (R i) (S i) (U i) (hInt i) a b
      (ha'.trans (Measure.absolutelyContinuous_sum_left fun _ : K => Measure.AbsolutelyContinuous.rfl))
      (hb'.trans (Measure.absolutelyContinuous_sum_left fun _ : L => Measure.AbsolutelyContinuous.rfl)) h
  let A := sumImageArrow R S D hp hq mark hS
  have hPush : ∀ (u : Measure (Σ i, V i)) [IsFiniteMeasure u],
      CountablyGeneratedAC (sumBandReferences R) u → (A.map u).map q = u.map (sumBandProjection p) :=
    sumImage_mark R S D hp hq mark
  have hp' := measurable_sumBandProjection p hp
  have hA : PreservesPhysicalSingularity A :=
    sumImageArrow_singular R S D hp hq mark hS hDisjoint sing
  exact ⟨fun j => A.map (P j),
    fun j => ⟨A.finite _ (hP j), A.mem _ (hP j), (hPush _ (hP j)).trans (hPm j)⟩,
    positiveBandArrow_generatedRows_markedBasePasting A hp' hq hPush P hP,
    fun i j => physicalArrow_overlap A hA hp' hq hPush _ _ (hP i) (hP j)⟩

#print axioms actualCoupledPhysical_markedFamily
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
