module

public import IU1143ChangingTheBaseOriginalRadonFullBorelFiniteRectangleApproximation
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Tactic.Tauto

@[expose] public section

open MeasureTheory Set Function Topology TopologicalSpace
open scoped ENNReal symmDiff

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

section ActualEventLpAPI

variable {S : Type*} [MeasurableSpace S]

noncomputable def originalRadonEventLp1143 (m : Measure S) [IsFiniteMeasure m]
    {A : Set S} (hA : MeasurableSet A) : Lp ℝ 1 m :=
  indicatorConstLp 1 hA (measure_ne_top m A) 1

theorem originalRadonEventLp_ae1143 (m : Measure S) [IsFiniteMeasure m]
    {A : Set S} (hA : MeasurableSet A) :
    ⇑(originalRadonEventLp1143 m hA) =ᵐ[m] A.indicator (fun _ => (1 : ℝ)) :=
  indicatorConstLp_coeFn

private theorem eventLp_eq_of_setEq_original (m : Measure S) [IsFiniteMeasure m]
    {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B) (h : A = B) :
    originalRadonEventLp1143 m hA = originalRadonEventLp1143 m hB := by
  subst B
  rfl

private theorem eventLp_union_original (m : Measure S) [IsFiniteMeasure m]
    {A B : Set S} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    originalRadonEventLp1143 m (hA.union hB) =
      originalRadonEventLp1143 m hA + originalRadonEventLp1143 m hB -
        originalRadonEventLp1143 m (hA.inter hB) := by
  classical
  apply Lp.ext
  filter_upwards [originalRadonEventLp_ae1143 m (hA.union hB),
    originalRadonEventLp_ae1143 m hA, originalRadonEventLp_ae1143 m hB,
    originalRadonEventLp_ae1143 m (hA.inter hB),
    Lp.coeFn_add (originalRadonEventLp1143 m hA) (originalRadonEventLp1143 m hB),
    Lp.coeFn_sub (originalRadonEventLp1143 m hA + originalRadonEventLp1143 m hB)
      (originalRadonEventLp1143 m (hA.inter hB))] with x hAB ha hb hab hAdd hSub
  rw [hAB, hSub, Pi.sub_apply, hAdd, Pi.add_apply, ha, hb, hab]
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

private theorem eventLp_empty_original (m : Measure S) [IsFiniteMeasure m] :
    originalRadonEventLp1143 m (MeasurableSet.empty : MeasurableSet (∅ : Set S)) = 0 := by
  apply Lp.ext
  filter_upwards [originalRadonEventLp_ae1143 m (MeasurableSet.empty : MeasurableSet (∅ : Set S)),
    (Lp.coeFn_zero ℝ 1 m)] with x h₁ h₂
  rw [h₁, h₂, Set.indicator_of_notMem (Set.notMem_empty x)]
  rfl

private theorem eventLp_scalar_original (m : Measure S) [IsFiniteMeasure m]
    {A : Set S} (hA : MeasurableSet A) (c : ℝ) :
    indicatorConstLp (μ := m) 1 hA (measure_ne_top m A) c =
      c • originalRadonEventLp1143 m hA := by
  classical
  apply Lp.ext
  filter_upwards [
    (indicatorConstLp_coeFn : ⇑(indicatorConstLp (μ := m) 1 hA (measure_ne_top m A) c) =ᵐ[m]
      A.indicator (fun _ => c)),
    Lp.coeFn_smul c (originalRadonEventLp1143 m hA),
    originalRadonEventLp_ae1143 m hA] with x h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, h₃]
  by_cases hx : x ∈ A <;> simp [hx, smul_eq_mul]

end ActualEventLpAPI

section CompactOriginalGridDensity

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

variable [MeasurableSpace ((X × Y) × Z)] [BorelSpace ((X × Y) × Z)]

theorem RadonGridUnion_measurable (l : List JGrid) : MeasurableSet (deck l) := by
  induction l with
  | nil => rw [RadonGridUnion_empty]; exact MeasurableSet.empty
  | cons a l ih =>
    rw [RadonGridUnion_cons]
    exact (originalRadonGridCell_clopen1143 a).isOpen.measurableSet.union ih

noncomputable def originalRadonGridLpCombination1143
    (m : Measure ((X × Y) × Z)) [IsFiniteMeasure m] :
    (JGrid →₀ ℝ) →ₗ[ℝ] Lp ℝ 1 m :=
  Finsupp.linearCombination ℝ
    (fun j => originalRadonEventLp1143 m (originalRadonGridCell_clopen1143 j).isOpen.measurableSet)

private theorem RadonGridCell_event_mem_range
    (m : Measure ((X × Y) × Z)) [IsFiniteMeasure m] (j : JGrid) :
    originalRadonEventLp1143 m (originalRadonGridCell_clopen1143 j).isOpen.measurableSet ∈
      LinearMap.range (originalRadonGridLpCombination1143 m) := by
  classical
  exact ⟨Finsupp.single j (1 : ℝ), by
    simp only [originalRadonGridLpCombination1143, Finsupp.linearCombination_single, one_smul]⟩

/-- Finite unions of grid cells belong to the actual coefficient range.
Intersect the head cell with a common grid; no disjoint refinement needs
to be chosen. -/
theorem originalRadonGridUnion_event_mem_range1143
    (m : Measure ((X × Y) × Z)) [IsFiniteMeasure m] (l : List JGrid) :
    originalRadonEventLp1143 m (RadonGridUnion_measurable l) ∈
      LinearMap.range (originalRadonGridLpCombination1143 m) := by
  let R := LinearMap.range (originalRadonGridLpCombination1143 m)
  have help : ∀ (l₀ : List JGrid) (a : JGrid), ∀ h : MeasurableSet (cell a ∩ deck l₀),
      originalRadonEventLp1143 m h ∈ R := by
    intro l₀
    induction l₀ with
    | nil =>
      intro a ha
      have e : cell a ∩ deck ([] : List JGrid) = ∅ := by rw [RadonGridUnion_empty, Set.inter_empty]
      rw [eventLp_eq_of_setEq_original m ha MeasurableSet.empty e, eventLp_empty_original]
      exact R.zero_mem
    | cons b l₀ ih =>
      intro a ha
      let d : JGrid := (a.1 ⊓ b.1, a.2.1 ⊓ b.2.1, a.2.2 ⊓ b.2.2)
      have hd : cell d = cell a ∩ cell b := RadonGridCell_inter a b
      have ea : cell a ∩ deck (b :: l₀) = cell d ∪ (cell a ∩ deck l₀) := by
        rw [RadonGridUnion_cons, Set.inter_union_distrib_left, hd]
      have eb : cell d ∩ (cell a ∩ deck l₀) = cell d ∩ deck l₀ := by
        ext x
        rw [hd]
        simp only [Set.mem_inter_iff]
        tauto
      let hmD := (originalRadonGridCell_clopen1143 d).isOpen.measurableSet
      let hmA := (originalRadonGridCell_clopen1143 a).isOpen.measurableSet
      let hmL := RadonGridUnion_measurable l₀
      have ha' : originalRadonEventLp1143 m (hmA.inter hmL) ∈ R :=
        ih a (hmA.inter hmL)
      have hd' : originalRadonEventLp1143 m (hmD.inter (hmA.inter hmL)) ∈ R := by
        rw [eventLp_eq_of_setEq_original m (hmD.inter (hmA.inter hmL)) (hmD.inter hmL) eb]
        exact ih d (hmD.inter hmL)
      have hsum := R.sub_mem (R.add_mem (RadonGridCell_event_mem_range m d) ha') hd'
      rw [← eventLp_union_original m hmD (hmA.inter hmL)] at hsum
      rw [eventLp_eq_of_setEq_original m ha (hmD.union (hmA.inter hmL)) ea]
      exact hsum
  let topCell : JGrid := (⊤, ⊤, ⊤)
  have ht : cell topCell = Set.univ := by
    simp only [topCell, originalRadonGridCellSet1143, Clopens.coe_top, Set.univ_prod_univ]
  have hTop := help l topCell ((originalRadonGridCell_clopen1143 topCell).isOpen.measurableSet.inter
    (RadonGridUnion_measurable l))
  have hEq : cell topCell ∩ deck l = deck l := by rw [ht, Set.univ_inter]
  rw [eventLp_eq_of_setEq_original m _ (RadonGridUnion_measurable l) hEq] at hTop
  exact hTop

variable [T2Space X] [T2Space Y] [T2Space Z]

/-- The original compact clopen grid spans a dense set in real L¹ of
the actual full Borel Radon law, without a countable basis. -/
theorem originalRadonGridLpCombination_dense1143
    (hX : IsTopologicalBasis {C : Set X | IsClopen C})
    (hY : IsTopologicalBasis {C : Set Y | IsClopen C})
    (hZ : IsTopologicalBasis {C : Set Z | IsClopen C})
    (m : Measure ((X × Y) × Z)) [IsFiniteMeasure m] [m.Regular] :
    DenseRange (originalRadonGridLpCombination1143 m) := by
  let e := originalRadonGridLpCombination1143 m
  let R := LinearMap.range e
  let H := R.topologicalClosure
  have hEvent {A : Set ((X × Y) × Z)} (hA : MeasurableSet A) :
      originalRadonEventLp1143 m hA ∈ H := by
    change originalRadonEventLp1143 m hA ∈ (R.topologicalClosure : Set (Lp ℝ 1 m))
    rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨l, hl⟩ := originalRadonGridFiniteUnion_approximates_fullBorel1143 hX hY hZ m hA hε
    refine ⟨originalRadonEventLp1143 m (RadonGridUnion_measurable l),
      originalRadonGridUnion_event_mem_range1143 m l, ?_⟩
    unfold originalRadonEventLp1143
    rw [dist_indicatorConstLp_eq_norm, norm_indicatorConstLp (by simp) (by simp)]
    simp only [norm_one, one_mul, ENNReal.toReal_one, div_one, Real.rpow_one]
    have h := (ENNReal.toReal_lt_toReal (measure_ne_top m _) ENNReal.ofReal_ne_top).mpr hl
    rwa [ENNReal.toReal_ofReal hε.le] at h
  have all : ∀ x : Lp ℝ 1 m, x ∈ H := by
    let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
    apply Lp.induction (by simp : (1 : ℝ≥0∞) ≠ ∞) (fun x => x ∈ H)
    · intro c A hA hMass
      rw [Lp.simpleFunc.coe_indicatorConst]
      rw [eventLp_scalar_original m hA c]
      exact H.smul_mem c (hEvent hA)
    · intro f g hf hg _ h₁ h₂
      exact H.add_mem h₁ h₂
    · exact R.isClosed_topologicalClosure
  change Dense (Set.range e)
  rw [← LinearMap.coe_range]
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  exact top_unique fun x _ => all x

end CompactOriginalGridDensity

#print axioms originalRadonEventLp_ae1143
#print axioms originalRadonGridUnion_event_mem_range1143
#print axioms originalRadonGridLpCombination_dense1143

end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
