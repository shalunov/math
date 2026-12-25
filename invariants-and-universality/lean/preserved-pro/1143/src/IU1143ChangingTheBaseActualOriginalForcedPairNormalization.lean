module

public import IU1143ChangingTheBaseActualForcedBranchNormalization

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

open InvariantsAndUniversality.StatisticalExperiments

variable {X Y B D I J : Type*}
variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace B] [MeasurableSpace D]

/-- An actual distance range, not the set of index labels and not a closure. -/
def originalOverlapRange (P : I → Measure X) : Set ℝ :=
  {d | ∃ i j, d = overlapDistance (P i) (P j)}

/-- Positivity of the literal real supremum ensures a real source label. -/
theorem originalOverlapRange_nonempty_index (P : I → Measure X) (d : ℝ)
    (hd : 0 < d) (hSup : sSup (originalOverlapRange P) = d) : Nonempty I := by
  by_contra h
  let : IsEmpty I := not_nonempty_iff.mp h
  have he : originalOverlapRange P = ∅ := by
    ext x
    simp [originalOverlapRange]
  rw [he, Real.sSup_empty] at hSup
  exact hd.ne hSup

/-- On a common forced complement the retained law captures the original
law, not necessarily its label. The original rows are genuine measures,
so equality of the retained rows can be pasted with the same forced part. -/
theorem originalRows_eq_iff_eq_of_restrict_common_complement (a b : Measure X)
    {C : Set X} (hC : MeasurableSet C)
    (hCommon : a.restrict Cᶜ = b.restrict Cᶜ) :
    a.restrict C = b.restrict C ↔ a = b := by
  constructor
  · intro h
    calc
      a = a.restrict C + a.restrict Cᶜ := (Measure.restrict_add_restrict_compl hC).symm
      _ = b.restrict C + b.restrict Cᶜ := congrArg₂ (· + ·) h hCommon
      _ = b := Measure.restrict_add_restrict_compl hC
  · rintro rfl
    rfl

/-- Pointwise equality of the retained distances transports the entire
actual range, in particular a maximum and its real witnesses. -/
theorem originalOverlapRange_eq_of_pointwise_restriction (P : I → Measure X)
    (C : Set X)
    (h : ∀ i j, overlapDistance ((P i).restrict C) ((P j).restrict C) =
      overlapDistance (P i) (P j)) :
    originalOverlapRange (fun i => (P i).restrict C) = originalOverlapRange P := by
  ext d
  change (∃ i j, d = overlapDistance ((P i).restrict C) ((P j).restrict C)) ↔
    (∃ i j, d = overlapDistance (P i) (P j))
  constructor
  · rintro ⟨i, j, he⟩
    exact ⟨i, j, he.trans (h i j)⟩
  · rintro ⟨i, j, he⟩
    exact ⟨i, j, he.trans (h i j).symm⟩

/-- Exact common positive supremum of both original and retained actual
law families. The two independent original split theorems give the two
IsGreatest inputs at the retained cut masses; no new extremum assumption
is imposed on the printed theorem. -/
theorem trueSup_and_mass_of_both_actual_forced_removals
    (P : I → Measure X) (T : J → Measure Y)
    (m : Measure B) (n : Measure D) [IsFiniteMeasure m] [IsFiniteMeasure n]
    (p : X → B) (q : Y → D) (A : Set B) (C : Set D)
    (d : ℝ) (hd : 0 < d)
    (hSupP : sSup (originalOverlapRange P) = d)
    (hSupT : sSup (originalOverlapRange T) = d)
    (hMaxP : IsGreatest (originalOverlapRange P) (m A).toReal)
    (hMaxT : IsGreatest (originalOverlapRange T) (n C).toReal)
    (hP : ∀ i j,
      overlapDistance ((P i).restrict (p ⁻¹' A)) ((P j).restrict (p ⁻¹' A)) =
        overlapDistance (P i) (P j))
    (hT : ∀ i j,
      overlapDistance ((T i).restrict (q ⁻¹' C)) ((T j).restrict (q ⁻¹' C)) =
        overlapDistance (T i) (T j)) :
    (m A).toReal = d ∧ (n C).toReal = d ∧
    (m.restrict A) univ = (n.restrict C) univ ∧ (m.restrict A) univ ≠ 0 ∧
    IsGreatest (originalOverlapRange (fun i => (P i).restrict (p ⁻¹' A))) d ∧
    IsGreatest (originalOverlapRange (fun j => (T j).restrict (q ⁻¹' C))) d ∧
    (∀ f : I → J,
      (∀ i j,
        overlapDistance ((T (f i)).restrict (q ⁻¹' C)) ((T (f j)).restrict (q ⁻¹' C)) =
          overlapDistance ((P i).restrict (p ⁻¹' A)) ((P j).restrict (p ⁻¹' A))) ↔
      (∀ i j, overlapDistance (T (f i)) (T (f j)) = overlapDistance (P i) (P j))) := by
  have hA : (m A).toReal = d := hMaxP.csSup_eq.symm.trans hSupP
  have hC : (n C).toReal = d := hMaxT.csSup_eq.symm.trans hSupT
  have hm : (m.restrict A) univ = (n.restrict C) univ := by
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top m A) (measure_ne_top n C)).mp
      (hA.trans hC.symm)
  have hn : (m.restrict A) univ ≠ 0 := by
    rw [Measure.restrict_apply_univ]
    intro h
    rw [h, ENNReal.toReal_zero] at hA
    exact hd.ne hA
  have hRetP : IsGreatest (originalOverlapRange (fun i => (P i).restrict (p ⁻¹' A))) d := by
    rw [originalOverlapRange_eq_of_pointwise_restriction P _ hP]
    exact hA ▸ hMaxP
  have hRetT : IsGreatest (originalOverlapRange (fun j => (T j).restrict (q ⁻¹' C))) d := by
    rw [originalOverlapRange_eq_of_pointwise_restriction T _ hT]
    exact hC ▸ hMaxT
  refine ⟨hA, hC, hm, hn, hRetP, hRetT, fun f => ?_⟩
  constructor
  · intro h i j
    exact (hT (f i) (f j)).symm.trans ((h i j).trans (hP i j))
  · intro h i j
    exact (hT (f i) (f j)).trans ((h i j).trans (hP i j).symm)

/-- Exact range readback through a genuine surjection onto actual laws.
No closure or dense chart replaces full capture. -/
theorem originalOverlapRange_eq_of_surjective_physical_chart
    (P : I → Measure X) (R : J → Measure Y) (f : I → J) (hf : Function.Surjective f)
    (hDist : ∀ i j, overlapDistance (R (f i)) (R (f j)) = overlapDistance (P i) (P j)) :
    originalOverlapRange R = originalOverlapRange P := by
  ext d
  change (∃ i j, d = overlapDistance (R i) (R j)) ↔
    (∃ i j, d = overlapDistance (P i) (P j))
  constructor
  · rintro ⟨a, b, h⟩
    obtain ⟨i, rfl⟩ := hf a
    obtain ⟨j, rfl⟩ := hf b
    exact ⟨i, j, h.trans (hDist i j)⟩
  · rintro ⟨i, j, h⟩
    exact ⟨f i, f j, h.trans (hDist i j).symm⟩

/-- The normalized physical law family has the real greatest distance
and actually contains a pair of laws attaining it. -/
theorem actual_physical_normalized_range_attains
    (P : I → Measure X) (R : J → Measure Y) (f : I → J) (hf : Function.Surjective f)
    (hDist : ∀ i j, overlapDistance (R (f i)) (R (f j)) = overlapDistance (P i) (P j))
    (d : ℝ) (hMax : IsGreatest (originalOverlapRange P) d) :
    sSup (originalOverlapRange R) = d ∧
      IsGreatest (originalOverlapRange R) d ∧ ∃ i j, overlapDistance (R i) (R j) = d := by
  have h : IsGreatest (originalOverlapRange R) d := by
    rw [originalOverlapRange_eq_of_surjective_physical_chart P R f hf hDist]
    exact hMax
  obtain ⟨i, j, he⟩ := h.1
  exact ⟨h.csSup_eq, h, i, j, he.symm⟩

/-- Both independently defined original forced parts, with the exact
full lift families retained. Tuple fields expose physical common trace
restriction, measure-level capture, the actual attained maxima, and
transport for the very same unmarked map in each direction. -/
theorem original_two_forcedParts_normalization_at_common_positive_sup
    (G : I → Measure X) (H : J → Measure Y)
    [∀ i, IsFiniteMeasure (G i)] [∀ j, IsFiniteMeasure (H j)]
    {p : X → B} {q : Y → D} (hp : Measurable p) (hq : Measurable q)
    (m : Measure B) (n : Measure D) [IsFiniteMeasure m] [IsFiniteMeasure n]
    (hm : ∀ i, (G i).map p = m) (hn : ∀ j, (H j).map q = n)
    (hFullG : GeneratedCompleteLiftFamily G p m) (hFullH : GeneratedCompleteLiftFamily H q n)
    (d : ℝ) (hd : 0 < d)
    (hSupG : sSup (originalOverlapRange G) = d)
    (hSupH : sSup (originalOverlapRange H) = d) :
    ∃ (A : Set B) (C : Set D), MeasurableSet A ∧ MeasurableSet C ∧
      UniformForcedTrace G p Aᶜ ∧ UniformForcedTrace H q Cᶜ ∧
      let GP := branchingRows G (p := p) A
      let HQ := branchingRows H (p := q) C
      (∀ i, (GP i).map p = m.restrict A) ∧
      (∀ j, (HQ j).map q = n.restrict C) ∧
      GeneratedCompleteLiftFamily GP p (m.restrict A) ∧
      GeneratedCompleteLiftFamily HQ q (n.restrict C) ∧
      SingularRowsOnCuts (measurablePullbackBase hp) GP ∧
      SingularRowsOnCuts (measurablePullbackBase hq) HQ ∧
      (∀ i j, overlapDistance (GP i) (GP j) = overlapDistance (G i) (G j)) ∧
      (∀ i j, overlapDistance (HQ i) (HQ j) = overlapDistance (H i) (H j)) ∧
      (∀ i j, (G i).restrict (p ⁻¹' Aᶜ) = (G j).restrict (p ⁻¹' Aᶜ)) ∧
      (∀ i j, (H i).restrict (q ⁻¹' Cᶜ) = (H j).restrict (q ⁻¹' Cᶜ)) ∧
      (∀ i j, GP i = GP j ↔ G i = G j) ∧
      (∀ i j, HQ i = HQ j ↔ H i = H j) ∧
      (m A).toReal = d ∧ (n C).toReal = d ∧
      (m.restrict A) univ = (n.restrict C) univ ∧ (m.restrict A) univ ≠ 0 ∧
      IsGreatest (originalOverlapRange GP) d ∧ IsGreatest (originalOverlapRange HQ) d ∧
      (∀ f : I → J,
        (∀ i j, overlapDistance (HQ (f i)) (HQ (f j)) = overlapDistance (GP i) (GP j)) ↔
        (∀ i j, overlapDistance (H (f i)) (H (f j)) = overlapDistance (G i) (G j))) := by
  let : Nonempty I := originalOverlapRange_nonempty_index G d hd hSupG
  let : Nonempty J := originalOverlapRange_nonempty_index H d hd hSupH
  obtain ⟨A, hA, hFA, hAm, hAG, hAB, hAD, hAR⟩ :=
    original_forcedPart_branching_normalization G hp m hm hFullG
  obtain ⟨C, hC, hFC, hCn, hCH, hCB, hCD, hCR⟩ :=
    original_forcedPart_branching_normalization H hq n hn hFullH
  have hCommonG (i j : I) : (G i).restrict (p ⁻¹' Aᶜ) = (G j).restrict (p ⁻¹' Aᶜ) :=
    forcedSourceRows_coincide_via_actual_trace G hp m hm hA.compl hFA i j
  have hCommonH (i j : J) : (H i).restrict (q ⁻¹' Cᶜ) = (H j).restrict (q ⁻¹' Cᶜ) :=
    forcedSourceRows_coincide_via_actual_trace H hq n hn hC.compl hFC i j
  have hCapG (i j : I) :
      branchingRows G (p := p) A i = branchingRows G (p := p) A j ↔ G i = G j := by
    have h := hCommonG i j
    rw [preimage_compl] at h
    exact originalRows_eq_iff_eq_of_restrict_common_complement (G i) (G j) (hp hA) h
  have hCapH (i j : J) :
      branchingRows H (p := q) C i = branchingRows H (p := q) C j ↔ H i = H j := by
    have h := hCommonH i j
    rw [preimage_compl] at h
    exact originalRows_eq_iff_eq_of_restrict_common_complement (H i) (H j) (hq hC) h
  obtain ⟨hAreal, hCreal, hMass, hPos, hMaxG, hMaxH, hIff⟩ :=
    trueSup_and_mass_of_both_actual_forced_removals G H m n p q A C d hd hSupG hSupH
      hAR hCR hAD hCD
  exact ⟨A, C, hA, hC, hFA, hFC, hAm, hCn, hAG, hCH, hAB, hCB, hAD, hCD,
    hCommonG, hCommonH, hCapG, hCapH, hAreal, hCreal, hMass, hPos, hMaxG, hMaxH, hIff⟩

#print axioms original_two_forcedParts_normalization_at_common_positive_sup
#print axioms actual_physical_normalized_range_attains

end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
