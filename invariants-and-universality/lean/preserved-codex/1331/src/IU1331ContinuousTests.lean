module

public import IU1331OneMoment
public import E0CompactConverse
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-! Invariants and Universality, Theorem 13.3.1 (geo:const-smooth). -/

public section

open Set MeasureTheory
open InvariantsUniversality.HKLColoring
open InvariantsUniversality.Transport.Quotas InvariantsUniversality.Transport.SmoothAgreement
open InvariantsUniversality.Transport.E0Converse InvariantsUniversality.Transport.E0CompactConverse

namespace InvariantsUniversality.Transport.ContinuousTests

universe u v

variable {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Continuous tests, in printed order. Fix any metric inducing the specified
product topology. The family index universe is independent of the space.
An attained score in (2)–(4) includes a witnessing admissible coupling.
Condition (5) requires only equality of the two values. -/
theorem chapter_13_3_1_continuous_tests
    (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (d : MetricSpace (X × X))
    (hd : d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (X × X))) :
    List.TFAE [
      Smooth E,
      ∀ (I : Type v) (μ ν : ProbabilityMeasure X) (F : I → X × X → ℝ) (C r : I → ℝ),
        (∀ i, Continuous (F i)) → (∀ i z, |F i z| ≤ C i) →
        (∃ p : CompactQuotaLaw μ ν, ∀ i, (∫ z, F i z ∂p.measure) = r i) →
        ∃ w, IsGreatest (scores E μ ν F r) w,
      ∀ (μ ν : ProbabilityMeasure X) (F : X × X → ℝ) (C : ℝ) (L : NNReal),
        @LipschitzWith (X × X) ℝ d.toPseudoMetricSpace.toPseudoEMetricSpace _ L F →
        (∀ z, 0 ≤ F z ∧ F z ≤ C) →
        (∃ p : CompactQuotaLaw μ ν, (∫ z, F z ∂p.measure) = 0) →
        ∃ w, IsGreatest {a : ℝ | ∃ p : CompactQuotaLaw μ ν,
          (∫ z, F z ∂p.measure) = 0 ∧ p.measure.real (graphOf E) = a} w,
      ∀ (μ : ProbabilityMeasure X) (H : Set (X × X)),
        NullSingletonClass (μ : Measure X) → IsCompact H →
        (∃ p : CompactQuotaLaw μ μ, p.measure H = 1) →
        ∃ w, IsGreatest {a : ℝ | ∃ p : CompactQuotaLaw μ μ,
          p.measure H = 1 ∧ p.measure.real (graphOf E) = a} w,
      ContinuousPrices.{u,v} E] := by
  have forward : Smooth E →
      ∀ (I : Type v) (μ ν : ProbabilityMeasure X) (F : I → X × X → ℝ) (C r : I → ℝ),
        (∀ i, Continuous (F i)) → (∀ i z, |F i z| ≤ C i) →
        (∃ p : CompactQuotaLaw μ ν, ∀ i, (∫ z, F i z ∂p.measure) = r i) →
        ∃ w, IsGreatest (scores E μ ν F r) w ∧ IsGLB (prices E μ ν F r) w := by
    rintro ⟨q,hq,he⟩ I μ ν F C r hc hb hf
    obtain ⟨⟨p,hp,hm,hg⟩,_⟩ := smooth_agreement_attains_and_has_exact_ordinary_moment_dual
      (graphOf E) q hq (fun x y => (he x y).symm) μ ν F hc C hb r hf
    rw [prices_eq_signed_values E hE μ ν F C r hc hb]
    refine ⟨_,⟨⟨p,hp,rfl⟩,?_⟩,hg⟩
    rintro _ ⟨p',hp',rfl⟩
    exact hm p' hp'
  -- The public converse modules use a metrization of X. Its topology
  -- is the given one. The metric for clause (3) remains d throughout.
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  tfae_have 1 → 2 := by
    intro hs I μ ν F C r hc hb hf
    obtain ⟨w,hw,_⟩ := forward hs I μ ν F C r hc hb hf
    exact ⟨w,hw⟩
  tfae_have 2 → 3 := lipschitz_zero_attainment_of_continuous_moments E d hd
  tfae_have 3 → 4 := by
    intro h3 μ H _ hH hf
    exact compact_allowed_attainment_of_lipschitz_zero_attainment E d hd
      (fun ρ σ F C => h3 ρ σ F C 1) μ μ H hH hf
  tfae_have 4 → 1 := smooth_of_compact_allowed_attainment E hE
  tfae_have 1 → 5 := by
    intro hs I μ ν F C r hc hb hf
    obtain ⟨w,hw,hg⟩ := forward hs I μ ν F C r hc hb hf
    have hn : (prices E μ ν F r).Nonempty := ⟨_,0,rfl⟩
    exact hw.csSup_eq.trans (hg.csInf_eq hn).symm
  tfae_have 5 → 1 := by
    intro h5
    apply smooth_of_exact_ordinary_prices_for_one_lipschitz_zero_moment E hE
    intro μ F hL hb hf
    exact single_zero_of_continuous_prices E hE h5 μ F 1 hL.continuous
      (fun z => (abs_of_nonneg (hb z).1).trans_le (hb z).2) hf
  tfae_finish

#print axioms chapter_13_3_1_continuous_tests

end InvariantsUniversality.Transport.ContinuousTests
