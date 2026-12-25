module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal MeasureTheory

namespace InvariantsAndUniversality.MeasureGeometry.ChangingBase1143

/-- Finite absolute continuity directly controls the measures of small
measurable sets. The two input measures are used as given: no RN
density, product measurable structure, or second countability. -/
theorem finiteAC_small_measurable_sets {Ω : Type*} [MeasurableSpace Ω]
    {ν ρ : Measure Ω} [IsFiniteMeasure ν] (h : ν ≪ ρ)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ : ℝ≥0∞, δ ≠ 0 ∧
      ∀ A : Set Ω, MeasurableSet A → ρ A < δ → ν A < ε := by
  classical
  by_contra hGood
  have hBad (δ : ℝ≥0∞) (hδ : δ ≠ 0) :
      ∃ A : Set Ω, MeasurableSet A ∧ ρ A < δ ∧ ε ≤ ν A := by
    by_contra hn
    apply hGood
    refine ⟨δ, hδ, ?_⟩
    intro A hA hρ
    exact lt_of_not_ge (fun hν => hn ⟨A, hA, hρ, hν⟩)
  obtain ⟨δ, hδ, hδsum⟩ :=
    ENNReal.exists_pos_sum_of_countable' (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
  choose S hS hρ hν using fun n : ℕ => hBad (δ n) (hδ n).ne'
  have hsum : (∑' n, ρ (S n)) < 1 :=
    (ENNReal.tsum_le_tsum (fun n => (hρ n).le)).trans_lt hδsum
  have hNull : ν (limsup S atTop) = 0 :=
    h (measure_limsup_atTop_eq_zero (ne_top_of_lt hsum))
  let T (n : ℕ) : Set Ω := ⋃ j ≥ n, S j
  have hT (n : ℕ) : MeasurableSet (T n) :=
    MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ : j ≥ n => hS j))
  have hAnti : Antitone T := by
    intro i j hij x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨hjk, hxS⟩ := mem_iUnion.mp hk
    exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hij.trans hjk, hxS⟩⟩
  have hLim : limsup S atTop = ⋂ n, T n :=
    Filter.limsup_eq_iInf_iSup_of_nat
  have hInf : ν (⋂ n, T n) = ⨅ n, ν (T n) :=
    hAnti.measure_iInter (fun n => (hT n).nullMeasurableSet) ⟨0, measure_ne_top ν _⟩
  have hLower : ε ≤ ν (limsup S atTop) := by
    rw [hLim, hInf]
    refine le_iInf (fun n => (hν n).trans (measure_mono ?_))
    intro x hx
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨le_rfl, hx⟩⟩
  rw [hNull] at hLower
  exact hε (nonpos_iff_eq_zero.mp hLower)

/-- The same finite regularity conclusion used by the original
OrdinaryJoin L400–440, through compact approximation and the preceding
finite absolute-continuity lemma rather than an RN representation. -/
theorem finiteAC_regular_of_finite_regular {K : Type*}
    [TopologicalSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    {ν ρ : Measure K} [IsFiniteMeasure ν] [IsFiniteMeasure ρ] [ρ.Regular]
    (h : ν ≪ ρ) : ν.Regular := by
  have hIn : ν.InnerRegularCompactLTTop := ⟨by
    intro A hA c hc
    obtain ⟨δ, hδ, hsmall⟩ := finiteAC_small_measurable_sets h (tsub_pos_of_lt hc).ne'
    obtain ⟨K, hKA, hK, hDiff⟩ :=
      hA.1.exists_isCompact_sdiff_lt (measure_ne_top ρ A) hδ
    have hGap : ν (A \ K) < ν A - c :=
      hsmall (A \ K) (hA.1.diff hK.isClosed.measurableSet) hDiff
    have hTail : ν A - ν K ≤ ν (A \ K) := le_measure_sdiff
    exact ⟨K, hKA, hK, lt_of_tsub_lt_tsub_left (hTail.trans_lt hGap)⟩⟩
  let _ : ν.InnerRegularCompactLTTop := hIn
  infer_instance

#print axioms finiteAC_small_measurable_sets
#print axioms finiteAC_regular_of_finite_regular
end InvariantsAndUniversality.MeasureGeometry.ChangingBase1143
