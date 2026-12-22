module

public import QuotaHall
public import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fixed compact schedule: exact Tietze approximation and continuous moments. -/

public section

open scoped BigOperators Classical Topology
open Set Filter MeasureTheory
open InvariantsUniversality.Transport.Quotas

namespace InvariantsUniversality.Transport.MomentSchedule

variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- On a prescribed closed set a bounded Borel payoff has a bounded
continuous extension of exactly the stipulated bound, and the expectation
error over every probability law is bounded by twice the missing mass. -/
theorem exists_tietze_payoff_extension_and_integral_bound
    (u : Z → ℝ) (hu : Measurable u) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ z, |u z| ≤ M)
    (D : Set Z) (hD : IsClosed D) (hcont : ContinuousOn u D) :
    ∃ v : BoundedContinuousFunction Z ℝ, (∀ z, |v z| ≤ M) ∧ EqOn v u D ∧
      ∀ p : ProbabilityMeasure Z,
        |(∫ z, u z ∂(p : Measure Z)) - ∫ z, v z ∂(p : Measure Z)| ≤
          2 * M * (1 - (p : Measure Z).real D) := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
  let f : BoundedContinuousFunction D ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨u ∘ Subtype.val, continuousOn_iff_continuous_domRestrict.mp hcont⟩
  have hf (x : D) : f x ∈ Icc (-M) M := abs_le.mp (hb x)
  obtain ⟨v,hv,hvu⟩ := f.exists_extension_forall_mem_Icc_of_isClosedEmbedding hf
    (by linarith : -M ≤ M) hD.isClosedEmbedding_subtypeVal
  have hEq : EqOn v u D := fun z hz => congrFun hvu ⟨z,hz⟩
  have hvb (z : Z) : |v z| ≤ M := abs_le.mpr (hv z)
  refine ⟨v,hvb,hEq,fun p => ?_⟩
  let μ := (p : Measure Z)
  have huI : Integrable u μ := Integrable.of_bound hu.aestronglyMeasurable M
    (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z)
  have hvI : Integrable (fun z => v z) μ :=
    Integrable.of_bound v.continuous.measurable.aestronglyMeasurable M
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hvb z)
  let h : Z → ℝ := fun z => u z - v z
  have hhI : Integrable h μ := huI.sub hvI
  have hnorm (z : Z) : ‖h z‖ ≤ 2 * M := by
    change ‖u z - v z‖ ≤ _
    have h1 : ‖u z‖ ≤ M := by simpa only [Real.norm_eq_abs] using hb z
    have h2 : ‖v z‖ ≤ M := by simpa only [Real.norm_eq_abs] using hvb z
    linarith [norm_sub_le (u z) (v z)]
  have hzero : (∫ z in D, h z ∂μ) = 0 := by
    have hz : (∫ z in D, h z ∂μ) = ∫ _z in D, (0 : ℝ) ∂μ := by
      apply setIntegral_congr_fun hD.measurableSet
      intro z hz
      exact sub_eq_zero.mpr (hEq hz).symm
    simpa using hz
  have herr := norm_integral_sub_setIntegral_le (Eventually.of_forall hnorm) hD.measurableSet hhI
  rw [hzero, sub_zero] at herr
  have hμc : μ.real Dᶜ = 1 - μ.real D := by
    rw [measureReal_compl hD.measurableSet, probReal_univ]
  change |(∫ z, u z ∂μ) - ∫ z, v z ∂μ| ≤ 2 * M * (1 - μ.real D)
  rw [← integral_sub huI hvI, ← Real.norm_eq_abs]
  rw [hμc, mul_comm] at herr
  exact herr

/-- Tietze extensions converge uniformly in expectation on the actual
probability laws satisfying the entire compact schedule. Thus arbitrary
bounded Borel moments restrict to continuous observations there. -/
theorem continuousOn_integral_of_compact_schedule
    (u : Z → ℝ) (hu : Measurable u) (M : ℝ) (hM : 0 ≤ M) (hb : ∀ z, |u z| ≤ M)
    (D : ℕ → Set Z) (hD : ∀ n, IsClosed (D n)) (hcont : ∀ n, ContinuousOn u (D n))
    (α : ℕ → ℝ) (hα : Tendsto α atTop (𝓝 1)) :
    ContinuousOn (fun p : ProbabilityMeasure Z => ∫ z, u z ∂(p : Measure Z))
      {p | ∀ n, α n ≤ (p : Measure Z).real (D n)} := by
  let Q : Set (ProbabilityMeasure Z) := {p | ∀ n, α n ≤ (p : Measure Z).real (D n)}
  choose f hf hEq hdiff using fun n =>
    exists_tietze_payoff_extension_and_integral_bound u hu M hM hb (D n) (hD n) (hcont n)
  let U : ProbabilityMeasure Z → ℝ := fun p => ∫ z, u z ∂(p : Measure Z)
  let F : ℕ → ProbabilityMeasure Z → ℝ := fun n p => ∫ z, f n z ∂(p : Measure Z)
  have hα0 : Tendsto (fun n => 2 * M * (1 - α n)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n => (1 : ℝ) - α n) atTop (𝓝 (1-1)) :=
      (tendsto_const_nhds (f := atTop) (x := (1 : ℝ))).sub hα
    have hmul : Tendsto (fun n => 2 * M * (1 - α n)) atTop (𝓝 (2*M*(1-1))) :=
      (tendsto_const_nhds (f := atTop) (x := 2*M)).mul hsub
    simpa only [sub_self, mul_zero] using hmul
  have ht : TendstoUniformlyOn F U atTop Q := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hα0.eventually_lt_const hε] with n hn p hp
    have herr := hdiff n p
    have hαp := (show ∀ n, α n ≤ (p : Measure Z).real (D n) from hp) n
    have hstep : 2 * M * (1 - (p : Measure Z).real (D n)) ≤ 2 * M * (1 - α n) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left hαp _) (by linarith)
    have hsmall := (herr.trans hstep).trans_lt hn
    simpa only [F,U,Real.dist_eq,abs_sub_comm] using hsmall
  have hc : ∀ᶠ n in atTop, ContinuousOn (F n) Q := Eventually.of_forall fun n =>
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (f n)).continuousOn
  exact ht.continuousOn hc.frequently

end InvariantsUniversality.Transport.MomentSchedule

