module

public import MeasureGeometry
public import IU1143ChangingTheBaseNominalRadon
public import IU1143ChangingTheBaseOriginalFiniteACRegularity
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
noncomputable section

@[instance_reducible] def clopenSigma (X : Type*) [TopologicalSpace X] : MeasurableSpace X :=
  MeasurableSpace.generateFrom {A : Set X | IsClopen A}

theorem clopenSigma_le_borel {X : Type*} [TopologicalSpace X] :
    clopenSigma X ≤ borel X :=
  MeasurableSpace.generateFrom_mono fun _ h => (show IsClopen _ from h).isOpen

theorem clopenSigma_basic {X : Type*} [TopologicalSpace X] {D : Set X} (hD : IsClopen D) :
    MeasurableSet[clopenSigma X] D :=
  MeasurableSpace.measurableSet_generateFrom hD

section Support
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Support of a finite Radon law, including the case of an empty support. -/
def essentialStoneBase (r : Measure X) : Set X :=
  (⋃ U : {V : Set X // IsOpen V ∧ r V = 0}, U.val)ᶜ

theorem essentialStoneBase_isClosed (r : Measure X) : IsClosed (essentialStoneBase r) :=
  (isOpen_iUnion fun U : {V : Set X // IsOpen V ∧ r V = 0} => U.2.1).isClosed_compl

theorem essentialStoneBase_full [T2Space X] [BorelSpace X]
    (r : Measure X) [IsFiniteMeasure r] [r.Regular] : r (essentialStoneBase r)ᶜ = 0 := by
  rw [essentialStoneBase, compl_compl]
  exact radon_arbitrary_open_union_null r _ (fun U => U.2.1) (fun U => U.2.2)

end Support

variable {B : Type*} [MeasurableSpace B]
abbrev OriginalRawStone (B : Type*) [MeasurableSpace B] :=
  RawStoneSpace (measurableConcreteSetAlgebra B)

local instance coarseRawMS : MeasurableSpace (OriginalRawStone B) := borel _
local instance coarseRawBorel : BorelSpace (OriginalRawStone B) := ⟨rfl⟩

variable (m : Measure B) [IsFiniteMeasure m]

def originalBaseCharge : FinitePositiveEventCharge (measurableConcreteSetAlgebra B) where
  value C := m C.val
  empty := measure_empty
  finite_univ := measure_ne_top _ _
  add_disjoint _ V h := measure_union h V.2

def originalBaseFullRadon : Measure (OriginalRawStone B) :=
  (rawChargeRadon (originalBaseCharge m)).1

instance originalBaseFullRadon_finite : IsFiniteMeasure (originalBaseFullRadon m) :=
  inferInstanceAs (IsFiniteMeasure ((rawChargeRadon (originalBaseCharge m)).1 :
    Measure (OriginalRawStone B)))

instance originalBaseFullRadon_regular : (originalBaseFullRadon m).Regular :=
  (rawChargeRadon (originalBaseCharge m)).2

abbrev OriginalEssentialStone := ↥(essentialStoneBase (originalBaseFullRadon m))

def originalEssentialBaseLaw : Measure (OriginalEssentialStone m) :=
  (originalBaseFullRadon m).comap Subtype.val

instance originalEssentialBaseLaw_finite : IsFiniteMeasure (originalEssentialBaseLaw m) :=
  (closedSubtype_comap_regular (originalBaseFullRadon m)
    (essentialStoneBase_isClosed (originalBaseFullRadon m))).1

instance originalEssentialBaseLaw_regular : (originalEssentialBaseLaw m).Regular :=
  (closedSubtype_comap_regular (originalBaseFullRadon m)
    (essentialStoneBase_isClosed (originalBaseFullRadon m))).2.1

theorem originalEssentialBaseLaw_map :
    (originalEssentialBaseLaw m).map Subtype.val = originalBaseFullRadon m := by
  refine (closedSubtype_comap_regular (originalBaseFullRadon m)
    (essentialStoneBase_isClosed (originalBaseFullRadon m))).2.2.trans ?_
  exact Measure.restrict_eq_self_of_ae_mem
    (ae_iff.mpr (essentialStoneBase_full (originalBaseFullRadon m)))

def originalEssentialClopen (C : (measurableConcreteSetAlgebra B).Event) :
    Clopens (OriginalEssentialStone m) :=
  ⟨Subtype.val ⁻¹' rawStoneHat (measurableConcreteSetAlgebra B) C,
    (rawStoneHat_isClopen _ C).preimage continuous_subtype_val⟩

theorem originalEssentialBaseLaw_hat (C : (measurableConcreteSetAlgebra B).Event) :
    originalEssentialBaseLaw m (originalEssentialClopen m C) = m C.val := by
  change originalEssentialBaseLaw m (Subtype.val ⁻¹' rawStoneHat _ C) = _
  rw [← Measure.map_apply measurable_subtype_coe (rawStoneHat_isClopen _ C).isOpen.measurableSet,
    originalEssentialBaseLaw_map]
  exact rawChargeRadon_hat (originalBaseCharge m) C

theorem originalEssentialBaseLaw_mass : originalEssentialBaseLaw m univ = m univ := by
  have h := originalEssentialBaseLaw_hat m ⟨univ,MeasurableSet.univ⟩
  change originalEssentialBaseLaw m (Subtype.val ⁻¹'
    rawStoneHat (measurableConcreteSetAlgebra B) ⟨univ,MeasurableSet.univ⟩) = m univ at h
  rwa [rawStoneHat_univ, preimage_univ] at h

theorem originalEssentialBase_clopen_basis :
    IsTopologicalBasis {C : Set (OriginalEssentialStone m) | IsClopen C} := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · exact fun _ h => (show IsClopen _ from h).isOpen
  · intro x U hx hU
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      (isTopologicalBasis_subtype (rawStoneHat_basis_all_clopens (measurableConcreteSetAlgebra B))
        (fun x => x ∈ essentialStoneBase (originalBaseFullRadon m))).exists_subset_of_mem_open hx hU
    exact ⟨_, (show IsClopen V from hV).preimage continuous_subtype_val, hxV, hVU⟩

/-- Every clopen of the support is the restriction of one genuine
old hat. Compact separation takes place in the original raw Stone space. -/
theorem originalEssentialClopen_surjective : Surjective (originalEssentialClopen m) := by
  let X := OriginalEssentialStone m
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp
    (essentialStoneBase_isClosed (originalBaseFullRadon m)).isCompact
  intro C
  let j : X → OriginalRawStone B := Subtype.val
  have hj : Continuous j := continuous_subtype_val
  have hi : Injective j := Subtype.val_injective
  have hd : j '' (C : Set X) ⊆ (j '' (C : Set X)ᶜ)ᶜ := by
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hy (hi he ▸ hx)
  obtain ⟨U,hU₁,hU₂⟩ := compact_has_clopen_neighborhood
    (C.isClosed.isCompact.image hj) (C.isOpen.isClosed_compl.isCompact.image hj).isClosed.isOpen_compl
    hd (rawStoneHat_basis_all_clopens _)
  obtain ⟨D,hD⟩ := rawStoneHat_surj_clopen _ U.isClopen
  refine ⟨D, ?_⟩
  apply SetLike.ext'
  change j ⁻¹' rawStoneHat _ D = (C : Set X)
  rw [hD]
  ext x
  constructor
  · intro h
    by_contra hx
    exact hU₂ h ⟨x,hx,rfl⟩
  · exact fun h => hU₁ ⟨x,h,rfl⟩

#print axioms originalEssentialBaseLaw_map
#print axioms originalEssentialBaseLaw_hat
#print axioms originalEssentialBaseLaw_mass
#print axioms originalEssentialClopen_surjective
#print axioms originalEssentialBase_clopen_basis
end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
