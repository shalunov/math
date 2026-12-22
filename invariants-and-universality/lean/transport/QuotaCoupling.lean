module

public import QuotaDual
public import HallOpen
import CompactMoving
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compact two-marginal laws instantiate the abstract quota body. -/

public section

open scoped ENNReal BigOperators Classical Topology
open Set Filter MeasureTheory
open InvariantsUniversality.Transport.FiniteObservable

namespace InvariantsUniversality.Transport.Quotas

variable {X Y J : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- A narrow probability law with the two exact prescribed marginals. -/
abbrev CompactQuotaLaw (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :=
  {γ : ProbabilityMeasure (X × Y) // γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν}

instance compactSpace_compactQuotaLaw (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    CompactSpace (CompactQuotaLaw μ ν) :=
  isCompact_iff_compactSpace.mp (isCompact_probabilityCouplings μ ν)

instance nonempty_compactQuotaLaw (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    Nonempty (CompactQuotaLaw μ ν) := by
  let γ : ProbabilityMeasure (X × Y) := ⟨(μ : Measure X).prod (ν : Measure Y), inferInstance⟩
  refine ⟨⟨γ,Subtype.ext ?_,Subtype.ext ?_⟩⟩
  · change ((μ : Measure X).prod (ν : Measure Y)).map Prod.fst = (μ : Measure X)
    simp
  · change ((μ : Measure X).prod (ν : Measure Y)).map Prod.snd = (ν : Measure Y)
    simp

/-- Actual countably additive coupling underlying a narrow compact law. -/
@[expose] def CompactQuotaLaw.measure {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (p : CompactQuotaLaw μ ν) : Measure (X × Y) := (p.val : Measure (X × Y))

instance isProbabilityMeasure_compactQuotaLaw {μ : ProbabilityMeasure X}
    {ν : ProbabilityMeasure Y} (p : CompactQuotaLaw μ ν) : IsProbabilityMeasure p.measure := by
  change IsProbabilityMeasure (p.val : Measure (X × Y))
  infer_instance

omit [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y] [BorelSpace X] [BorelSpace Y] in
theorem compactQuotaLaw_map_fst {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (p : CompactQuotaLaw μ ν) : p.measure.map Prod.fst = (μ : Measure X) :=
  congrArg (fun r : ProbabilityMeasure X => (r : Measure X)) p.property.1

omit [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y] [BorelSpace X] [BorelSpace Y] in
theorem compactQuotaLaw_map_snd {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (p : CompactQuotaLaw μ ν) : p.measure.map Prod.snd = (ν : Measure Y) :=
  congrArg (fun r : ProbabilityMeasure Y => (r : Measure Y)) p.property.2

omit [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y] [BorelSpace X] [BorelSpace Y] in
theorem compactQuotaLaw_exists_convex_mix {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (p q : CompactQuotaLaw μ ν) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ r : CompactQuotaLaw μ ν, ∀ E : Set (X × Y),
      r.measure.real E = a * p.measure.real E + b * q.measure.real E := by
  let σ := ENNReal.ofReal a • p.measure + ENNReal.ofReal b • q.measure
  have hcoef : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  have hσ : IsProbabilityMeasure σ := by
    constructor
    simp only [σ, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, hcoef]
  let γ : ProbabilityMeasure (X × Y) := ⟨σ,hσ⟩
  have hfst : γ.map Prod.fst = μ := by
    apply Subtype.ext
    change σ.map Prod.fst = (μ : Measure X)
    dsimp only [σ]
    rw [Measure.map_add _ _ measurable_fst,
      Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_smul _ measurable_fst.aemeasurable,
      compactQuotaLaw_map_fst, compactQuotaLaw_map_fst, ← add_smul, hcoef, one_smul]
  have hsnd : γ.map Prod.snd = ν := by
    apply Subtype.ext
    change σ.map Prod.snd = (ν : Measure Y)
    dsimp only [σ]
    rw [Measure.map_add _ _ measurable_snd,
      Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_smul _ measurable_snd.aemeasurable,
      compactQuotaLaw_map_snd, compactQuotaLaw_map_snd, ← add_smul, hcoef, one_smul]
  refine ⟨⟨γ,hfst,hsnd⟩, fun E => ?_⟩
  change σ.real E = _
  simp only [σ, measureReal_def, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

omit [CompactSpace X] in
/-- A closed-set mass is upper semicontinuous as a real quantity. -/
theorem probability_measureReal_closed_usc (E : Set (X × Y)) (hE : IsClosed E) :
    UpperSemicontinuous (fun p : ProbabilityMeasure (X × Y) => (p : Measure (X × Y)).real E) := by
  intro p y hy
  have ht : 0 < y - (p : Measure (X × Y)).real E := sub_pos.mpr hy
  have H := eventually_measureReal_cthickening_lt_of_tendsto
    (tendsto_id (x := 𝓝 p)) hE (r := fun _ => (0 : ℝ)) tendsto_const_nhds ht
  have hc : (p : Measure (X × Y)).real E + (y - (p : Measure (X × Y)).real E) = y := by linarith
  simpa only [id_eq, Metric.cthickening_zero, hE.closure_eq, hc] using H

/-- Closed-event quotas meet the exact hypotheses of the general compact result. -/
theorem compact_coupling_quotas_iff_rational_tests (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) (H : J → Set (X × Y)) (hH : ∀ j, IsClosed (H j)) (b : J → ℝ) :
    (∃ p : CompactQuotaLaw μ ν, ∀ j, b j ≤ p.measure.real (H j)) ↔
      ∀ r : J →₀ ℚ, (∀ j, 0 ≤ r j) → quotaMass r = 1 →
        quotaWeight r b ≤ quotaSupport
          (fun p : CompactQuotaLaw μ ν => quotaWeight r (fun j => p.measure.real (H j))) := by
  apply compact_quotas_iff_rational_support_tests
  · intro j
    exact (probability_measureReal_closed_usc (H j) (hH j)).comp continuous_subtype_val
  · intro p q a d ha hd had
    obtain ⟨m,hm⟩ := compactQuotaLaw_exists_convex_mix p q a d ha hd had
    exact ⟨m,fun j => (hm (H j)).ge⟩

/-- Literal compact-transport specialization of the quota price formula.
The objective is the finite sum of the masses of its compact superlevels;
the established finite integer layer-cake theorem rewrites it to the
ordinary integral of the score. -/
theorem compact_coupling_quota_max_eq_rational_inf (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) (H : J → Set (X × Y)) (hH : ∀ j, IsClosed (H j)) (b : J → ℝ)
    (W : ℕ) (K : Fin W → Set (X × Y)) (hK : ∀ j, IsClosed (K j))
    (hf : ∃ p : CompactQuotaLaw μ ν, ∀ j, b j ≤ p.measure.real (H j)) :
    ∃ p : CompactQuotaLaw μ ν, (∀ j, b j ≤ p.measure.real (H j)) ∧
      (∀ q : CompactQuotaLaw μ ν, (∀ j, b j ≤ q.measure.real (H j)) →
        (∑ i, q.measure.real (K i)) ≤ ∑ i, p.measure.real (K i)) ∧
      IsGLB {v : ℝ | ∃ r : J →₀ ℚ, (∀ j, 0 ≤ r j) ∧
        quotaSupport (fun q : CompactQuotaLaw μ ν => (∑ i, q.measure.real (K i)) +
          quotaWeight r (fun j => q.measure.real (H j))) - quotaWeight r b = v}
        (∑ i, p.measure.real (K i)) := by
  let g : J → CompactQuotaLaw μ ν → ℝ := fun j p => p.measure.real (H j)
  let w : CompactQuotaLaw μ ν → ℝ := fun p => ∑ i, p.measure.real (K i)
  have hg (j : J) : UpperSemicontinuous (g j) :=
    (probability_measureReal_closed_usc (H j) (hH j)).comp continuous_subtype_val
  have hw : UpperSemicontinuous w := by
    let u : Fin W → CompactQuotaLaw μ ν → ℝ := fun i p => p.measure.real (K i)
    have hu (s : Finset (Fin W)) : UpperSemicontinuous (fun p => ∑ i ∈ s, u i p) := by
      induction s using Finset.induction_on with
      | empty => simpa using (upperSemicontinuous_const :
          UpperSemicontinuous (fun _ : CompactQuotaLaw μ ν => (0 : ℝ)))
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((probability_measureReal_closed_usc (K i) (hK i)).comp
          continuous_subtype_val).add ih
    exact hu Finset.univ
  have hmix : JointQuotaMix (fun j : Option J => j.elim w g) := by
    intro p q a d ha hd had
    obtain ⟨m,hm⟩ := compactQuotaLaw_exists_convex_mix p q a d ha hd had
    refine ⟨m,fun j => ?_⟩
    cases j with
    | none =>
      change a * (∑ i, p.measure.real (K i)) + d * (∑ i, q.measure.real (K i)) ≤
        ∑ i, m.measure.real (K i)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => (hm (K i)).ge
    | some j => exact (hm (H j)).ge
  exact compact_quota_constrained_max_eq_rational_inf g b w hg hw hmix hf

end InvariantsUniversality.Transport.Quotas

