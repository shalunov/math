module

public import Solution
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

@[expose] public section

open MeasureTheory Set Function
open scoped ENNReal NNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
open InvariantsAndUniversality.StatisticalExperiments

noncomputable section

/-- The coproduct σ-algebra. Each summand has its original measurable structure. -/
abbrev SumBandSigma {I : Type*} (V : I → Type*) [∀ i, MeasurableSpace (V i)] :
    MeasurableSpace (Σ i, V i) := inferInstance

section Coproduct

variable {I : Type*} {V : I → Type*}

def sumBandProjection {X : Type*} (p : ∀ i, V i → X) : (Σ i, V i) → X := fun u => p u.1 u.2

variable [∀ i, MeasurableSpace (V i)]

theorem measurableSet_sumBand_iff {s : Set (Σ i, V i)} :
    MeasurableSet s ↔ ∀ i, MeasurableSet (Sigma.mk i ⁻¹' s) := by
  change MeasurableSet[⨅ i, MeasurableSpace.map (Sigma.mk i) _] s ↔ _
  exact MeasurableSpace.measurableSet_iInf

theorem measurable_sumBandMk (i : I) : Measurable (Sigma.mk i : V i → Σ j, V j) :=
  fun _ h => measurableSet_sumBand_iff.mp h i

theorem measurableEmbedding_sumBandMk (i : I) :
    MeasurableEmbedding (Sigma.mk i : V i → Σ j, V j) := by
  refine ⟨sigma_mk_injective, measurable_sumBandMk i, ?_⟩
  intro A hA
  apply measurableSet_sumBand_iff.mpr
  intro j
  by_cases hij : i = j
  · subst j
    rwa [sigma_mk_injective.preimage_image]
  · have e : (Sigma.mk j : V j → Σ k, V k) ⁻¹' (Sigma.mk i '' A) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨y, _, h⟩
      exact hij (congrArg Sigma.fst h)
    rw [e]
    exact MeasurableSet.empty

theorem measurable_sumBandProjection {X : Type*} [MeasurableSpace X]
    (p : ∀ i, V i → X) (hp : ∀ i, Measurable (p i)) :
    Measurable (sumBandProjection p) :=
  fun _ h => measurableSet_sumBand_iff.mpr (fun i => hp i h)

def sumBandReferences (r : ∀ i, Measure (V i)) (i : I) : Measure (Σ j, V j) :=
  (r i).map (Sigma.mk i)

instance sumBandReferences_finite (r : ∀ i, Measure (V i)) [∀ i, IsFiniteMeasure (r i)] (i : I) :
    IsFiniteMeasure (sumBandReferences r i) := Measure.isFiniteMeasure_map _ _

theorem sumBandReferences_singular (r : ∀ i, Measure (V i)) :
    Pairwise (Function.onFun Measure.MutuallySingular (sumBandReferences r)) := by
  intro i j hne
  let s := range (Sigma.mk j : V j → Σ k, V k)
  have hs : MeasurableSet s := (measurableEmbedding_sumBandMk j).measurableSet_range
  have hi : (Sigma.mk i : V i → Σ k, V k) ⁻¹' s = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨y, h⟩
    exact hne (congrArg Sigma.fst h).symm
  have hj : (Sigma.mk j : V j → Σ k, V k) ⁻¹' sᶜ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x h => h (mem_range_self x)
  refine ⟨s, hs, ?_, ?_⟩
  · rw [sumBandReferences, Measure.map_apply (measurable_sumBandMk i) hs, hi, measure_empty]
  · rw [sumBandReferences, Measure.map_apply (measurable_sumBandMk j) hs.compl, hj, measure_empty]

end Coproduct

/-- The physical image lies in the given host band. Its index type can differ
from the source index type, in particular for restriction to one slot. -/
def PreservesPhysicalSingularity {S W I J : Type*} [MeasurableSpace S] [MeasurableSpace W]
    {G : I → Measure S} {H : J → Measure W} (F : PositiveBandArrow G H) : Prop :=
  ∀ (a b : Measure S) [IsFiniteMeasure a] [IsFiniteMeasure b],
    CountablyGeneratedAC G a → CountablyGeneratedAC G b → a ⟂ₘ b → F.map a ⟂ₘ F.map b

def channelRestriction {X Y K : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y)
    (L : PositiveBandArrow (fun _ : K => μ) (fun _ : K => ν)) (A : Set X) : Measure Y :=
  L.map (μ.restrict A)

/-- Both parts use the separator for the original pair even after domination. -/
theorem dominated_sum_restrict_original_singular_separator {W : Type*} [MeasurableSpace W]
    {a b u v : Measure W} (h : a ⟂ₘ b) (hu : u ≤ a) (hv : v ≤ b) :
    (u + v).restrict h.nullSetᶜ = u ∧ (u + v).restrict h.nullSet = v := by
  have hu₀ : u.restrict h.nullSet = 0 :=
    Measure.restrict_eq_zero.mpr (hu.absolutelyContinuous h.measure_nullSet)
  have hv₀ : v.restrict h.nullSetᶜ = 0 :=
    Measure.restrict_eq_zero.mpr (hv.absolutelyContinuous h.measure_compl_nullSet)
  have hu₁ := Measure.restrict_add_restrict_compl (μ := u) h.measurableSet_nullSet
  have hv₁ := Measure.restrict_add_restrict_compl (μ := v) h.measurableSet_nullSet
  rw [hu₀, zero_add] at hu₁
  rw [hv₀, add_zero] at hv₁
  constructor
  · rw [Measure.restrict_add, hu₁, hv₀, add_zero]
  · rw [Measure.restrict_add, hu₀, hv₁, zero_add]

end
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
