module

public import MeasureGeometry
public import IU1143ChangingTheBaseOriginalRadonGridActualEventLpAndDensity
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Bases
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.Tactic.Tauto

@[expose] public section

open MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal symmDiff

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

section OriginalNominalGridBooleans

variable {X Y Z : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

local notation "JGrid" => OriginalRadonGridCell1143 (X := X) (Y := Y) (Z := Z)
local notation "cell" => originalRadonGridCellSet1143
local notation "deck" => originalRadonGridFiniteUnion1143

private theorem RadonGridCell_inter (a b : JGrid) :
    cell (a.1 ⊓ b.1, a.2.1 ⊓ b.2.1, a.2.2 ⊓ b.2.2) = cell a ∩ cell b := by
  ext x
  simp only [originalRadonGridCellSet1143, Clopens.coe_inf, Set.mem_prod, Set.mem_inter_iff]
  tauto

private theorem RadonGridUnion_cons (a : JGrid) (l : List JGrid) :
    deck (a :: l) = cell a ∪ deck l := by
  ext x
  simp only [originalRadonGridFiniteUnion1143, Set.mem_iUnion, List.mem_cons, Set.mem_union]
  constructor
  · rintro ⟨b, hb | hb, hx⟩
    · subst b
      exact Or.inl hx
    · exact Or.inr ⟨b, hb, hx⟩
  · rintro (hx | ⟨b, hb, hx⟩)
    · exact ⟨a, Or.inl rfl, hx⟩
    · exact ⟨b, Or.inr hb, hx⟩

private theorem RadonGridUnion_empty : deck ([] : List JGrid) = ∅ := by
  ext x
  simp [originalRadonGridFiniteUnion1143]

end OriginalNominalGridBooleans

/-! Original §11.4.3 nominal full-law identity from actual clopen grid tests.
Insert after the geometric grid identities, with the strict regular-clopen
uniqueness producer in scope. This proves equality of full Borel measures;
it never asserts that the product measurable space is the full Borel space. -/

section OriginalNominalGridFullLawIdentity

variable {X Y Z : Type*}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable [CompactSpace X] [CompactSpace Y] [CompactSpace Z]
variable [T2Space X] [T2Space Y] [T2Space Z]
variable [MeasurableSpace ((X × Y) × Z)] [BorelSpace ((X × Y) × Z)]

local notation "JGrid" => OriginalRadonGridCell1143 (X := X) (Y := Y) (Z := Z)
local notation "cell" => originalRadonGridCellSet1143
local notation "deck" => originalRadonGridFiniteUnion1143

private theorem gridRealUnion_eq_of_three_reads {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S T : Set Ω} (hT : MeasurableSet T)
    (hS : μ S = ν S) (hT0 : μ T = ν T) (hST : μ (S ∩ T) = ν (S ∩ T)) :
    μ (S ∪ T) = ν (S ∪ T) := by
  have ha := measureReal_union_add_inter (μ := μ) (s := S) hT
  have hb := measureReal_union_add_inter (μ := ν) (s := S) hT
  simp only [Measure.real, hS, hT0, hST] at ha
  simp only [Measure.real] at hb
  exact (measureReal_eq_measureReal_iff (measure_ne_top μ _) (measure_ne_top ν _)).mp
    (add_right_cancel (ha.trans hb.symm))

/-- The old nominal law and any direct regular construction satisfying its
same clipped-grid rectangle formula coincide on the original full Borel
field. Both measures are used as supplied; no representative or product
sigma identity is assumed. -/
theorem original_nominalRegularFullBorel_eq_of_sameGrid1143
    (hX : IsTopologicalBasis {C : Set X | IsClopen C})
    (hY : IsTopologicalBasis {C : Set Y | IsClopen C})
    (hZ : IsTopologicalBasis {C : Set Z | IsClopen C})
    (μ ν : Measure ((X × Y) × Z)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [μ.Regular] [ν.Regular] (hRect : ∀ j : JGrid, μ (cell j) = ν (cell j)) :
    μ = ν := by
  have hRead : ∀ (l : List JGrid) (a : JGrid), μ (cell a ∩ deck l) = ν (cell a ∩ deck l) := by
    intro l
    induction l with
    | nil =>
      intro a
      rw [RadonGridUnion_empty, Set.inter_empty, measure_empty, measure_empty]
    | cons b l ih =>
      intro a
      let d : JGrid := (a.1 ⊓ b.1, a.2.1 ⊓ b.2.1, a.2.2 ⊓ b.2.2)
      have hd : cell d = cell a ∩ cell b := RadonGridCell_inter a b
      have ea : cell a ∩ deck (b :: l) = cell d ∪ (cell a ∩ deck l) := by
        rw [RadonGridUnion_cons, Set.inter_union_distrib_left, hd]
      have eb : cell d ∩ (cell a ∩ deck l) = cell d ∩ deck l := by
        ext x
        rw [hd]
        simp only [Set.mem_inter_iff]
        tauto
      rw [ea]
      apply gridRealUnion_eq_of_three_reads μ ν
        ((originalRadonGridCell_clopen1143 a).isOpen.measurableSet.inter
          (RadonGridUnion_measurable l)) (hRect d) (ih a)
      rw [eb]
      exact ih d
  have hUnion (l : List JGrid) : μ (deck l) = ν (deck l) := by
    let t : JGrid := (⊤, ⊤, ⊤)
    have ht : cell t = Set.univ := by
      simp only [t, originalRadonGridCellSet1143, Clopens.coe_top, Set.univ_prod_univ]
    have h := hRead l t
    rwa [ht, Set.univ_inter] at h
  have hBasis : IsTopologicalBasis {A : Set ((X × Y) × Z) | IsClopen A} := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · exact fun _ h => (show IsClopen _ from h).isOpen
    · intro x U hx hU
      obtain ⟨_, ⟨j, rfl⟩, hxj, hj⟩ :=
        (originalRadonGridCellSet_basis1143 hX hY hZ).exists_subset_of_mem_open hx hU
      exact ⟨cell j, originalRadonGridCell_clopen1143 j, hxj, hj⟩
  apply InvariantsAndUniversality.MeasureGeometry.finiteRegular_eq_of_clopen_basis μ ν hBasis
  intro K hK
  obtain ⟨l, hK₁, hK₂⟩ := originalRadonGridFiniteUnion_between1143 hX hY hZ
    hK.isClosed.isCompact hK.isOpen Subset.rfl
  rw [show K = deck l from Subset.antisymm hK₁ hK₂]
  exact hUnion l

end OriginalNominalGridFullLawIdentity

#print axioms original_nominalRegularFullBorel_eq_of_sameGrid1143

end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
