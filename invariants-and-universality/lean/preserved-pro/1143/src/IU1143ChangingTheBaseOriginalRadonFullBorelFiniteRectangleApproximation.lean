module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Bases
public import Mathlib.Data.Set.SymmDiff

@[expose] public section

open MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal symmDiff

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A cell of the original physical clopen grid. We never replace the
ambient full Borel structure by a product of measurable spaces. -/
abbrev OriginalRadonGridCell1143 := Clopens X × Clopens Y × Clopens Z

def originalRadonGridCellSet1143 (j : OriginalRadonGridCell1143 (X := X) (Y := Y) (Z := Z)) :
    Set ((X × Y) × Z) :=
  ((j.1 : Set X) ×ˢ (j.2.1 : Set Y)) ×ˢ (j.2.2 : Set Z)

theorem originalRadonGridCell_clopen1143
    (j : OriginalRadonGridCell1143 (X := X) (Y := Y) (Z := Z)) :
    IsClopen (originalRadonGridCellSet1143 j) :=
  (j.1.isClopen.prod j.2.1.isClopen).prod j.2.2.isClopen

theorem originalRadonGridCellSet_basis1143
    (hX : IsTopologicalBasis {C : Set X | IsClopen C})
    (hY : IsTopologicalBasis {C : Set Y | IsClopen C})
    (hZ : IsTopologicalBasis {C : Set Z | IsClopen C}) :
    IsTopologicalBasis (Set.range (originalRadonGridCellSet1143 (X := X) (Y := Y) (Z := Z))) := by
  have h := (hX.prod hY).prod hZ
  have e :
      Set.image2 ((· ×ˢ ·) : Set (X × Y) → Set Z → Set ((X × Y) × Z))
        (Set.image2 (· ×ˢ ·) {C : Set X | IsClopen C} {C : Set Y | IsClopen C})
        {C : Set Z | IsClopen C} =
      Set.range (originalRadonGridCellSet1143 (X := X) (Y := Y) (Z := Z)) := by
    ext U
    constructor
    · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, C, hC, rfl⟩
      exact ⟨(⟨A, hA⟩, ⟨B, hB⟩, ⟨C, hC⟩), rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨_, ⟨j.1, j.1.isClopen, j.2.1, j.2.1.isClopen, rfl⟩,
        j.2.2, j.2.2.isClopen, rfl⟩
  exact e ▸ h

def originalRadonGridFiniteUnion1143
    (J : List (OriginalRadonGridCell1143 (X := X) (Y := Y) (Z := Z))) : Set ((X × Y) × Z) :=
  ⋃ j ∈ J, originalRadonGridCellSet1143 j

/-- A compact subset of an open set is covered by finitely many genuine
original clopen rectangles lying in that same open set. -/
theorem originalRadonGridFiniteUnion_between1143
    (hX : IsTopologicalBasis {C : Set X | IsClopen C})
    (hY : IsTopologicalBasis {C : Set Y | IsClopen C})
    (hZ : IsTopologicalBasis {C : Set Z | IsClopen C})
    {K U : Set ((X × Y) × Z)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ J : List (OriginalRadonGridCell1143 (X := X) (Y := Y) (Z := Z)),
      K ⊆ originalRadonGridFiniteUnion1143 J ∧ originalRadonGridFiniteUnion1143 J ⊆ U := by
  classical
  let R := {j : OriginalRadonGridCell1143 (X := X) (Y := Y) (Z := Z) //
    originalRadonGridCellSet1143 j ⊆ U}
  have hR : K ⊆ ⋃ j : R, originalRadonGridCellSet1143 j.1 := by
    intro x hx
    obtain ⟨_, ⟨j, rfl⟩, hxj, hj⟩ :=
      (originalRadonGridCellSet_basis1143 hX hY hZ).exists_subset_of_mem_open (hKU hx) hU
    exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hxj⟩
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover
    (fun j : R => originalRadonGridCellSet1143 j.1)
    (fun j => (originalRadonGridCell_clopen1143 j.1).isOpen) hR
  let Q := J.toList.map Subtype.val
  refine ⟨Q, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hJ hx)
    obtain ⟨hmem, hrect⟩ := Set.mem_iUnion.mp hj
    exact Set.mem_iUnion.mpr ⟨j.1, Set.mem_iUnion.mpr
      ⟨List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hmem, rfl⟩, hrect⟩⟩
  · intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hmem, hrect⟩ := Set.mem_iUnion.mp hj
    obtain ⟨j₀, _, rfl⟩ := List.mem_map.mp hmem
    exact j₀.2 hrect

section FullBorelRegularity

variable [T2Space X] [T2Space Y] [T2Space Z]
variable [MeasurableSpace ((X × Y) × Z)] [BorelSpace ((X × Y) × Z)]

/-- The actual finite regular full-Borel law, on an arbitrary Stone product,
is approximated in symmetric-difference mass by a finite union of original
rectangles. No countable basis or coarse/Borel identification is used. -/
theorem originalRadonGridFiniteUnion_approximates_fullBorel1143
    (hX : IsTopologicalBasis {C : Set X | IsClopen C})
    (hY : IsTopologicalBasis {C : Set Y | IsClopen C})
    (hZ : IsTopologicalBasis {C : Set Z | IsClopen C})
    (m : Measure ((X × Y) × Z)) [IsFiniteMeasure m] [m.Regular]
    {E : Set ((X × Y) × Z)} (hE : MeasurableSet E) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : List (OriginalRadonGridCell1143 (X := X) (Y := Y) (Z := Z)),
      m (E ∆ originalRadonGridFiniteUnion1143 J) < ENNReal.ofReal ε := by
  have hHalf : 0 < ε / 2 := half_pos hε
  have hd : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hHalf).ne'
  obtain ⟨K, hKE, hK, hKm⟩ := hE.exists_isCompact_sdiff_lt (measure_ne_top m E) hd
  obtain ⟨U, hEU, hU, _, hUm⟩ := hE.exists_isOpen_sdiff_lt (measure_ne_top m E) hd
  obtain ⟨J, hKJ, hJU⟩ :=
    originalRadonGridFiniteUnion_between1143 hX hY hZ hK hU (hKE.trans hEU)
  refine ⟨J, ?_⟩
  have hSub : E ∆ originalRadonGridFiniteUnion1143 J ⊆ (E \ K) ∪ (U \ E) := by
    intro x hx
    rcases Set.mem_symmDiff.mp hx with h | h
    · exact Or.inl ⟨h.1, fun hk => h.2 (hKJ hk)⟩
    · exact Or.inr ⟨hJU h.1, h.2⟩
  have hSum : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add hHalf.le hHalf.le, add_halves]
  exact ((measure_mono hSub).trans (measure_union_le _ _)).trans_lt
    ((ENNReal.add_lt_add hKm hUm).trans_eq hSum)

end FullBorelRegularity

#print axioms originalRadonGridCellSet_basis1143
#print axioms originalRadonGridFiniteUnion_between1143
#print axioms originalRadonGridFiniteUnion_approximates_fullBorel1143

end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
