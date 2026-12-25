module

public import IU1143ChangingTheBaseEssentialStone
public import OriginalFibreMaharamRecovered

@[expose] public section
open MeasureTheory Set Function Topology TopologicalSpace
open scoped MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
noncomputable section
open InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry.RelativeDivisibility
universe u v

/-- Compact clopen cylinders generate the old product field even if
the index set is uncountable. -/
theorem finiteAlphabetTape1143 {ι : Type*} (X : ι → Type*)
    [∀ i, TopologicalSpace (X i)] [∀ i, DiscreteTopology (X i)]
    [∀ i, Finite (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSingletonClass (X i)] :
    IsTopologicalBasis {D : Set (∀ i, X i) | IsClopen D} ∧
      MeasurableSpace.pi = clopenSigma (∀ i, X i) := by
  classical
  let Z := ∀ i, X i
  let D : Set (Set Z) := {S | ∃ (U : ∀ i, Set (X i)) (F : Finset ι),
      (∀ i, i ∈ F → ∃ x : X i, U i = {x}) ∧ S = (F : Set ι).pi U }
  have hb : IsTopologicalBasis D := isTopologicalBasis_pi fun i =>
    isTopologicalBasis_singletons (X i)
  have hD (S : Set Z) (hS : S ∈ D) : IsClopen S ∧ MeasurableSet S := by
    obtain ⟨U,F,hU,rfl⟩ := hS
    constructor
    · rw [Set.pi_def]
      exact isClopen_biInter_finset fun i _ =>
        (isClopen_discrete _).preimage (continuous_apply i)
    · refine MeasurableSet.pi F.countable_toSet (fun i hi => ?_)
      obtain ⟨x,hx⟩ := hU i hi
      rw [hx]
      exact measurableSet_singleton x
  constructor
  · apply isTopologicalBasis_of_isOpen_of_nhds
    · exact fun _ h => (show IsClopen _ from h).isOpen
    · intro x U hx hU
      obtain ⟨V,hV,hxV,hVU⟩ := hb.exists_subset_of_mem_open hx hU
      exact ⟨V,(hD V hV).1,hxV,hVU⟩
  apply le_antisymm
  · have hm : @Measurable Z Z (clopenSigma Z) MeasurableSpace.pi id := by
      refine (@measurable_pi_iff _ _ _ (clopenSigma Z) _ id).mpr (fun i => ?_)
      intro U _
      exact clopenSigma_basic ((isClopen_discrete U).preimage (continuous_apply i))
    exact fun _ h => hm h
  apply MeasurableSpace.generateFrom_le
  intro U hU
  have hC : IsClopen U := hU
  choose V hV hxV hVU using fun x : U => hb.exists_subset_of_mem_open x.2 hC.isOpen
  obtain ⟨J,hJ⟩ := hC.isClosed.isCompact.elim_finite_subcover V
    (fun x => (hD (V x) (hV x)).1.isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hxV ⟨x,hx⟩⟩)
  have e : U = ⋃ x ∈ J, V x := Subset.antisymm hJ (iUnion₂_subset fun x _ => hVU x)
  rw [e]
  exact J.measurableSet_biUnion fun x _ => (hD (V x) (hV x)).2

theorem liftTape1143 {Z : Type v} [TopologicalSpace Z] [m : MeasurableSpace Z]
    (h : IsTopologicalBasis {D : Set Z | IsClopen D} ∧ m = clopenSigma Z) :
    IsTopologicalBasis {D : Set (ULift.{u} Z) | IsClopen D} ∧
      (inferInstance : MeasurableSpace (ULift.{u} Z)) = clopenSigma (ULift.{u} Z) := by
  constructor
  · apply isTopologicalBasis_of_isOpen_of_nhds
    · exact fun _ h' => (show IsClopen _ from h').isOpen
    · intro x U hx hU
      obtain ⟨V,hV,hxV,hVU⟩ := h.1.exists_subset_of_mem_open
        (show x.down ∈ ULift.up ⁻¹' U from hx) (hU.preimage continuous_uliftUp)
      exact ⟨ULift.down ⁻¹' V, (show IsClopen _ from hV).preimage continuous_uliftDown,
        hxV, fun _ hy => hVU hy⟩
  · apply le_antisymm
    · have hd : @Measurable (ULift.{u} Z) Z (clopenSigma _) m ULift.down := by
        rw [h.2]
        let _ : MeasurableSpace (ULift.{u} Z) := clopenSigma _
        apply measurable_generateFrom
        exact fun _ h' => clopenSigma_basic
          ((show IsClopen _ from h').preimage continuous_uliftDown)
      intro U hU
      exact hd (show MeasurableSet (ULift.up ⁻¹' U) from hU)
    · apply MeasurableSpace.generateFrom_le
      intro U hU
      change MeasurableSet[m] (ULift.up ⁻¹' U)
      rw [h.2]
      exact clopenSigma_basic ((show IsClopen _ from hU).preimage continuous_uliftUp)

instance originalFibreTopology (s : RelativeFibreShape.{u}) : TopologicalSpace s.Fibre := by
  cases s
  · exact inferInstanceAs (TopologicalSpace (ULift.{u} Unit))
  · exact inferInstanceAs (TopologicalSpace (ULift.{u} FairTape))
  · exact inferInstanceAs (TopologicalSpace (OrdinalFairTape _))

instance originalFibreCompact (s : RelativeFibreShape.{u}) : CompactSpace s.Fibre := by
  cases s
  · exact inferInstanceAs (CompactSpace (ULift.{u} Unit))
  · exact inferInstanceAs (CompactSpace (ULift.{u} FairTape))
  · exact inferInstanceAs (CompactSpace (OrdinalFairTape _))

instance originalFibreT2 (s : RelativeFibreShape.{u}) : T2Space s.Fibre := by
  cases s
  · exact inferInstanceAs (T2Space (ULift.{u} Unit))
  · exact inferInstanceAs (T2Space (ULift.{u} FairTape))
  · exact inferInstanceAs (T2Space (OrdinalFairTape _))

theorem originalFibreTopology_data (s : RelativeFibreShape.{u}) :
    IsTopologicalBasis {D : Set s.Fibre | IsClopen D} ∧
      relativeFibreMeasurable s = clopenSigma s.Fibre := by
  cases s with
  | point =>
    apply liftTape1143 (Z := Unit)
    constructor
    · exact isTopologicalBasis_of_isOpen_of_nhds
        (fun _ h => (show IsClopen _ from h).isOpen)
        (fun _ U hx _ => ⟨U,isClopen_discrete _,hx,Subset.rfl⟩)
    · apply le_antisymm
      · exact fun _ _ => clopenSigma_basic (isClopen_discrete _)
      exact MeasurableSpace.generateFrom_le fun _ _ => (Set.to_countable _).measurableSet
  | countable =>
    exact liftTape1143.{u} (finiteAlphabetTape1143 (fun j : ℕ => Fin (j+1) → Bool))
  | larger κ =>
    exact finiteAlphabetTape1143 (fun p : κ.ord.ToType × ℕ => Fin (p.2+1) → Bool)

theorem originalFibreClopen_basis (s : RelativeFibreShape.{u}) :
    IsTopologicalBasis {D : Set s.Fibre | IsClopen D} :=
  (originalFibreTopology_data s).1

theorem originalFibreOldSigma_eq_clopen (s : RelativeFibreShape.{u}) :
    relativeFibreMeasurable s = clopenSigma s.Fibre :=
  (originalFibreTopology_data s).2

#print axioms originalFibreOldSigma_eq_clopen
#print axioms finiteAlphabetTape1143
#print axioms liftTape1143
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
