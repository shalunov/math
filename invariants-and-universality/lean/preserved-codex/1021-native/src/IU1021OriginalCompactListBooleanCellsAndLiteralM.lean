module

public import IU1021OriginalAvailabilityFiniteCellSupportAttainmentAndSharpUpper
public import IU1021OriginalFiniteAvailabilityMaximumIntegralExactMass
public import IU1021OriginalSameFixedMarginalFinitePanelRationalPrice

@[expose] public section
open Function Filter MeasureTheory Set
open scoped BigOperators Classical ENNReal MeasureTheory Topology

namespace InvariantsUniversality.InvariantChoice.Concentration1021

open InvariantsUniversality.Transport.Quotas

noncomputable section

variable {W : Type*} {n : ℕ}

def originalListCellProfile_1021 (L : Fin n → Set W) (x : W) : Finset (Fin n) :=
  Finset.univ.filter fun i => x ∈ L i

def originalListBooleanCell_1021 (L : Fin n → Set W) (J : Finset (Fin n)) : Set W :=
  {x | originalListCellProfile_1021 L x = J}

theorem mem_originalListBooleanCell_iff_1021 (L : Fin n → Set W) (J : Finset (Fin n))
    (x : W) : x ∈ originalListBooleanCell_1021 L J ↔ ∀ i, i ∈ J ↔ x ∈ L i := by
  classical
  change originalListCellProfile_1021 L x = J ↔ _
  constructor
  · intro hx i
    rw [← hx]
    simp only [originalListCellProfile_1021,Finset.mem_filter,Finset.mem_univ,true_and]
  · intro h
    ext i
    simpa only [originalListCellProfile_1021,Finset.mem_filter,Finset.mem_univ,true_and] using (h i).symm

theorem originalListBooleanCell_measurable_1021 [MeasurableSpace W]
    (L : Fin n → Set W) (hL : ∀ i, MeasurableSet (L i)) (J : Finset (Fin n)) :
    MeasurableSet (originalListBooleanCell_1021 L J) := by
  classical
  have hForm : originalListBooleanCell_1021 L J = ⋂ i, if i ∈ J then L i else (L i)ᶜ := by
    ext x
    rw [mem_originalListBooleanCell_iff_1021,mem_iInter]
    constructor
    · intro h i
      by_cases hi : i ∈ J
      · rw [ite_eq_left hi]
        exact (h i).mp hi
      · rw [ite_eq_right hi]
        exact fun hxi => hi ((h i).mpr hxi)
    · intro h i
      by_cases hi : i ∈ J
      · exact ⟨fun _ => by simpa only [ite_eq_left hi] using h i, fun _ => hi⟩
      · have hj : x ∈ (L i)ᶜ := by simpa only [ite_eq_right hi] using h i
        change x ∉ L i at hj
        exact ⟨fun h' => (hi h').elim, fun h' => (hj h').elim⟩
  rw [hForm]
  apply MeasurableSet.iInter
  intro i
  by_cases hi : i ∈ J
  · rw [ite_eq_left hi]
    exact hL i
  · rw [ite_eq_right hi]
    exact (hL i).compl

theorem originalListBooleanCell_pairwise_1021 (L : Fin n → Set W) :
    Pairwise (Disjoint on originalListBooleanCell_1021 L) := by
  intro I J hij
  exact Set.disjoint_left.mpr fun _ hx hy => hij (hx.symm.trans hy)

theorem iUnion_originalListBooleanCell_1021 (L : Fin n → Set W) :
    (⋃ J, originalListBooleanCell_1021 L J) = univ := by
  ext x
  exact ⟨fun _ => mem_univ _,fun _ => mem_iUnion.mpr ⟨originalListCellProfile_1021 L x,rfl⟩⟩

def originalListCellScore_1021 (r : Fin n → ℚ) (J : Finset (Fin n)) : ℝ :=
  ∑ i ∈ J, (r i : ℝ)

/-- Exact expansion of the given compact-list score into its literal
Boolean atoms, with the membership weights from the printed formula. -/
theorem originalListScore_eq_booleanCells_1021 [MeasurableSpace W]
    (π : Measure W) [IsFiniteMeasure π] (L : Fin n → Set W)
    (hL : ∀ i, MeasurableSet (L i)) (r : Fin n → ℚ) :
    (∑ i, (r i : ℝ) * π.real (L i)) =
      ∑ J, originalListCellScore_1021 r J * π.real (originalListBooleanCell_1021 L J) := by
  classical
  let C := originalListBooleanCell_1021 L
  have hSplit (i : Fin n) : π.real (L i) = ∑ J : Finset (Fin n),
      if i ∈ J then π.real (C J) else 0 := by
    let D (J : Finset (Fin n)) := if i ∈ J then C J else ∅
    have hUnion : (⋃ J, D J) = L i := by
      ext x
      constructor
      · intro hx
        obtain ⟨J,hJ⟩ := mem_iUnion.mp hx
        by_cases hj : i ∈ J
        · exact ((mem_originalListBooleanCell_iff_1021 L J x).mp
            (by simpa only [D,ite_eq_left hj] using hJ) i).mp hj
        · have he : x ∈ (∅ : Set W) := by simpa only [D,ite_eq_right hj] using hJ
          exact he.elim
      · intro hx
        let J := originalListCellProfile_1021 L x
        have hj : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i,hx⟩
        refine mem_iUnion.mpr ⟨J,?_⟩
        simpa only [D,ite_eq_left hj] using (show x ∈ C J from rfl)
    have hDpair : Pairwise (Disjoint on D) := by
      intro J K hJK
      change Disjoint (D J) (D K)
      by_cases hj : i ∈ J
      · by_cases hk : i ∈ K
        · simpa only [D,ite_eq_left hj,ite_eq_left hk] using
            (show Disjoint (C J) (C K) from originalListBooleanCell_pairwise_1021 L hJK)
        · simp [D,hk]
      · simp [D,hj]
    have hDm (J) : MeasurableSet (D J) := by
      change MeasurableSet (if i ∈ J then C J else ∅)
      by_cases hj : i ∈ J
      · rw [ite_eq_left hj]
        exact originalListBooleanCell_measurable_1021 L hL J
      · rw [ite_eq_right hj]
        exact MeasurableSet.empty
    rw [← hUnion,measureReal_iUnion_fintype hDpair hDm]
    apply Finset.sum_congr rfl
    intro J _
    by_cases hj : i ∈ J <;> simp [D,hj]
  calc
    (∑ i, (r i : ℝ) * π.real (L i)) =
        ∑ i, ∑ J : Finset (Fin n), if i ∈ J then (r i : ℝ) * π.real (C J) else 0 := by
      simp only [hSplit,Finset.mul_sum,mul_ite,mul_zero]
    _ = ∑ J : Finset (Fin n), ∑ i, if i ∈ J then (r i : ℝ) * π.real (C J) else 0 :=
      Finset.sum_comm
    _ = ∑ J, originalListCellScore_1021 r J * π.real (C J) := by
      apply Finset.sum_congr rfl
      intro J _
      have hFilt : Finset.univ.filter (fun i => i ∈ J) = J := by ext i; simp
      rw [← Finset.sum_filter,hFilt,originalListCellScore_1021,Finset.sum_mul]

variable {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]

/-- Formula (sp:lift) for the literal Boolean cells of the supplied
compact list, without changing the original admissible law family.
The maximizing finite piece description integrates to the printed M. -/
theorem originalOneMarginalPrintedM_isGreatest_1021
    (H : Submodule ℝ (SignedMeasure (Z × Y))) (hi : PositiveIdealPart1021 H)
    (hc : SignedTVClosed1021 H) (μ : Measure Z) [IsProbabilityMeasure μ]
    (hne : (originalSignedFixedMarginalFamily1021 H μ).Nonempty)
    (L : Fin n → Set (Z × Y)) (hL : ∀ i, MeasurableSet (L i))
    (A : Finset (Fin n) → Set Z)
    (hA : ∀ J, originalCellAvailability_1021 H μ (originalListBooleanCell_1021 L J) (A J))
    (r : Fin n → ℚ) (hr : ∀ i, 0 ≤ r i) :
    IsGreatest
      (Set.range (fun π : originalSignedFixedMarginalFamily1021 H μ =>
        ∑ i, (r i : ℝ) * π.val.real (L i)))
      (∫ z, originalFiniteAvailabilityMax_1021 A (originalListCellScore_1021 r) z ∂μ) := by
  classical
  let e := Fintype.equivFin (Finset (Fin n))
  let _ : LinearOrder (Finset (Fin n)) := LinearOrder.lift' e e.injective
  let C := originalListBooleanCell_1021 L
  let c := originalListCellScore_1021 r
  have hNonneg (J : Finset (Fin n)) : 0 ≤ c J :=
    Finset.sum_nonneg fun i _ => Rat.cast_nonneg.mpr (hr i)
  have hMass := originalFiniteAvailabilityMax_integral_eq_mass_1021 μ A
    (fun J => (hA J).1) c hNonneg
  obtain ⟨⟨π,hπ,hEq⟩,hUpper⟩ := originalAvailability_actualFiniteCellSupport_1021 H hi hc μ hne
    C (originalListBooleanCell_measurable_1021 L hL) (originalListBooleanCell_pairwise_1021 L)
    (iUnion_originalListBooleanCell_1021 L) A hA c
  have hScore (q : originalSignedFixedMarginalFamily1021 H μ) :
      (∑ i, (r i : ℝ) * q.val.real (L i)) = ∑ J, c J * q.val.real (C J) := by
    obtain ⟨hFin,_⟩ := q.property.2
    let _ : IsFiniteMeasure q.val := hFin
    exact originalListScore_eq_booleanCells_1021 q.val L hL r
  refine ⟨⟨⟨π,hπ⟩,?_⟩,?_⟩
  · exact (hScore ⟨π,hπ⟩).trans (hEq.trans hMass.symm)
  · rintro _ ⟨q,rfl⟩
    exact (hScore q).trans_le ((hUpper q.val q.property).trans_eq hMass.symm)

end

end InvariantsUniversality.InvariantChoice.Concentration1021
