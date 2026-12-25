module

public import Solution

@[expose] public section

open MeasureTheory Set Function Filter
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X B Y : Type*} [MeasurableSpace X] [MeasurableSpace B]

/-- A uniform trace supplies the same base representative for the same
physical event in every old row. On the actual common cut this proves
equality of the restricted rows before any norm or signed conversion. -/
theorem forcedSourceRows_coincide_via_actual_trace (P : Y → Measure X) {p : X → B}
    (hp : Measurable p) (m : Measure B) (hm : ∀ y, (P y).map p = m)
    {R : Set B} (hR : MeasurableSet R) (h : UniformForcedTrace P p R) (y z : Y) :
    (P y).restrict (p ⁻¹' R) = (P z).restrict (p ⁻¹' R) := by
  ext C hC
  obtain ⟨D, hD, hRead⟩ := h C hC
  have hEval (i : Y) : ((P i).restrict (p ⁻¹' R)) (p ⁻¹' D) = (m.restrict R) D := by
    rw [← Measure.map_apply hp hD, ← Measure.restrict_map hp hR, hm i]
  exact (measure_congr (hRead y)).trans
    ((hEval y).trans ((hEval z).symm.trans (measure_congr (hRead z)).symm))

/-- Restriction preserves the genuine lattice meet of two measures,
by restricting the actual two-element infimum. -/
theorem restrict_actual_measure_inf (a b : Measure X) {C : Set X}
    (hC : MeasurableSet C) :
    (a ⊓ b).restrict C = a.restrict C ⊓ b.restrict C := by
  have hn : ({a, b} : Set (Measure X)).Nonempty := ⟨a, by simp⟩
  simpa only [Set.image_pair, sInf_pair] using
    (Measure.restrict_sInf_eq_sInf_restrict (m := ({a, b} : Set (Measure X))) hn hC)

/-- When only the complementary cut is common, the literal original
overlap distance stays unchanged on the retained cut. No subtraction of
measures, Jordan decomposition, or change of distance is needed. -/
theorem overlapDistance_eq_restrict_of_common_complement (a b : Measure X)
    [IsFiniteMeasure a] [IsFiniteMeasure b] {C : Set X} (hC : MeasurableSet C)
    (hCommon : b.restrict Cᶜ = a.restrict Cᶜ) :
    overlapDistance (a.restrict C) (b.restrict C) = overlapDistance a b := by
  let e := a.restrict Cᶜ
  have ha : a.restrict C + e = a := Measure.restrict_add_restrict_compl hC
  have hm : (a.restrict C ⊓ b.restrict C) + e = a ⊓ b := by
    have h := Measure.restrict_add_restrict_compl (μ := a ⊓ b) hC
    rw [restrict_actual_measure_inf a b hC, restrict_actual_measure_inf a b hC.compl,
      hCommon, inf_idem] at h
    exact h
  have haMass : a univ = (a.restrict C) univ + e univ := by
    exact (congrArg (fun l : Measure X => l univ) ha).symm.trans (Measure.add_apply _ _ _)
  have hmMass : (a ⊓ b) univ = (a.restrict C ⊓ b.restrict C) univ + e univ := by
    exact (congrArg (fun l : Measure X => l univ) hm).symm.trans (Measure.add_apply _ _ _)
  have hMeetFinite : (a.restrict C ⊓ b.restrict C) univ ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top (a.restrict C) univ)
      ((inf_le_left : a.restrict C ⊓ b.restrict C ≤ a.restrict C) univ)
  simp only [overlapDistance]
  rw [haMass, hmMass, ENNReal.toReal_add (measure_ne_top (a.restrict C) _) (measure_ne_top e _),
    ENNReal.toReal_add hMeetFinite (measure_ne_top e _)]
  exact (add_sub_add_right_eq_sub _ _ _).symm

end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

open InvariantsAndUniversality.StatisticalExperiments

variable {S B I : Type*} [MeasurableSpace S] [MeasurableSpace B]
variable (P : I → Measure S) [∀ i,IsFiniteMeasure (P i)]
variable {p : S → B}

noncomputable def branchingRows (A : Set B) (i : I) : Measure S :=
  (P i).restrict (p ⁻¹' A)

instance branchingRows_finite (A : Set B) (i : I) :
    IsFiniteMeasure (branchingRows P (p := p) A i) := inferInstanceAs
  (IsFiniteMeasure ((P i).restrict (p ⁻¹' A)))

/-- The literal proof after the published availability split has provided its
actual base event, complementary trace, and two original partial rows.
The witness is not postulated in the full printed theorem. -/
theorem original_forcedPart_branching_normalization_of_actual_split [Nonempty I]
    (hp : Measurable p) (m : Measure B) [IsFiniteMeasure m]
    (hm : ∀ i, (P i).map p = m) (hFull : GeneratedCompleteLiftFamily P p m)
    {A : Set B} (hA : MeasurableSet A) (hTrace : UniformForcedTrace P p Aᶜ)
    {ρ η : Measure S} (hρ : PartialAvailableRow P p m A ρ) (hη : PartialAvailableRow P p m A η)
    (hSing : ρ ⟂ₘ η) :
    let Q (i : I) := (P i).restrict (p ⁻¹' A)
    (∀ i, (Q i).map p = m.restrict A) ∧
      GeneratedCompleteLiftFamily Q p (m.restrict A) ∧
      SingularRowsOnCuts (measurablePullbackBase hp) Q ∧
      (∀ i j, overlapDistance (Q i) (Q j) = overlapDistance (P i) (P j)) ∧
      IsGreatest {d : ℝ | ∃ i j, d = overlapDistance (P i) (P j)} (m A).toReal := by
  let Q (i : I) := (P i).restrict (p ⁻¹' A)
  have hMap (i : I) : (Q i).map p = m.restrict A := by
    change ((P i).restrict (p ⁻¹' A)).map p = _
    rw [← Measure.restrict_map hp hA, hm i]
  have hFullQ : GeneratedCompleteLiftFamily Q p (m.restrict A) :=
    generatedComplete_restrictBase P hp m hm hFull hA
  have hBranch : SingularRowsOnCuts (measurablePullbackBase hp) Q :=
    singularRowsOnBranch_restrictBase P hp m hA hFullQ hρ hη hSing
  have hDistance (i j : I) : overlapDistance (Q i) (Q j) = overlapDistance (P i) (P j) := by
    apply overlapDistance_eq_restrict_of_common_complement (P i) (P j) (hp hA)
    rw [← preimage_compl]
    exact forcedSourceRows_coincide_via_actual_trace P hp m hm hA.compl hTrace j i
  have hMass (i : I) : Q i univ = m A := by
    calc
      Q i univ = ((Q i).map p) univ := by
        rw [Measure.map_apply hp MeasurableSet.univ, preimage_univ]
      _ = (m.restrict A) univ := congrArg (fun ν : Measure B => ν univ) (hMap i)
      _ = m A := Measure.restrict_apply_univ A
  have hUpper (i j : I) : overlapDistance (P i) (P j) ≤ (m A).toReal := by
    rw [← hDistance i j]
    unfold overlapDistance
    rw [hMass i]
    exact sub_le_self _ ENNReal.toReal_nonneg
  obtain ⟨i, j, hij₀⟩ := hBranch univ (@MeasurableSet.univ S (measurablePullbackBase hp).sigma)
  have hij : Q i ⟂ₘ Q j := by simpa only [Measure.restrict_univ] using hij₀
  have he : overlapDistance (Q i) (Q j) = (m A).toReal := by
    have h0 : Q i ⊓ Q j = 0 := (Measure.mutuallySingular_iff_disjoint.mp hij).eq_bot
    unfold overlapDistance
    rw [h0, hMass i]
    simp
  refine ⟨hMap, hFullQ, hBranch, hDistance, ⟨⟨i, j, he.symm.trans (hDistance i j)⟩, ?_⟩⟩
  rintro d ⟨i, j, rfl⟩
  exact hUpper i j

/-- Remove the actual common forced measure. The branch support is
the essential union of the original availability tests, obtained
from their literal published construction. The overlap distance is
unchanged. The restricted family is still the full generated
fixed-marginal family, is branching on every measurable cut, and its
diameter is actually attained and equals the remaining base mass. -/
theorem original_forcedPart_branching_normalization [Nonempty I]
    (hp : Measurable p) (m : Measure B) [IsFiniteMeasure m]
    (hm : ∀ i,(P i).map p = m)
    (hFull : GeneratedCompleteLiftFamily P p m) :
    ∃ A : Set B, MeasurableSet A ∧ UniformForcedTrace P p Aᶜ ∧
      (∀ i,(branchingRows P (p := p) A i).map p = m.restrict A) ∧
      GeneratedCompleteLiftFamily (branchingRows P (p := p) A) p (m.restrict A) ∧
      SingularRowsOnCuts (measurablePullbackBase hp) (branchingRows P (p := p) A) ∧
      (∀ i j,overlapDistance (branchingRows P (p := p) A i)
        (branchingRows P (p := p) A j) = overlapDistance (P i) (P j)) ∧
      IsGreatest {d : ℝ | ∃ i j, d = overlapDistance (P i) (P j)} (m A).toReal := by
  obtain ⟨J,_,hA,_,hTrace,ρ,η,hρ,hη,hSing⟩ :=
    availability_rank_one_branch_split P hp m hm
  let A := ⋃ j : J,availabilityCross P p m j.1
  exact ⟨A,hA,hTrace,original_forcedPart_branching_normalization_of_actual_split
    P hp m hm hFull hA hTrace hρ hη hSing⟩

omit [MeasurableSpace B] [∀ i, IsFiniteMeasure (P i)] in
/-- Removing the old forced parts separately on *both* sides does
not presuppose that the given isometry respects any marking. -/
theorem unmarked_restrict_both_branching
    {W D J : Type*} [MeasurableSpace W] [MeasurableSpace D]
    (T : J → Measure W) [∀ j,IsFiniteMeasure (T j)]
    {q : W → D} {A : Set B} {C : Set D}
    (f : I → J)
    (h : ∀ i j,overlapDistance (T (f i)) (T (f j)) = overlapDistance (P i) (P j))
    (hP : ∀ i j,overlapDistance (branchingRows P (p := p) A i)
      (branchingRows P (p := p) A j) = overlapDistance (P i) (P j))
    (hT : ∀ i j,overlapDistance (branchingRows T (p := q) C i)
      (branchingRows T (p := q) C j) = overlapDistance (T i) (T j)) :
    ∀ i j,overlapDistance (branchingRows T (p := q) C (f i))
      (branchingRows T (p := q) C (f j)) =
      overlapDistance (branchingRows P (p := p) A i) (branchingRows P (p := p) A j) :=
  fun i j => (hT (f i) (f j)).trans ((h i j).trans (hP i j).symm)

#print axioms original_forcedPart_branching_normalization
#print axioms unmarked_restrict_both_branching
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
