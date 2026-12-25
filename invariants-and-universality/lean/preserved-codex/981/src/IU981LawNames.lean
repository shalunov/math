import IU981Base
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! Theorem 9.8.1, upper bound (InvariantChoice.tex, lines 2425–2430).
Name a variable law by one Baire real. The names cover every probability
law, and evaluation on Borel sections is jointly Borel in the name and
the section parameter. -/
namespace InvariantsUniversality.DoubleLarge

open MeasureTheory ProbabilityTheory TopologicalSpace

theorem lawNames :
    ∃ law : B → ProbabilityMeasure B, Function.Surjective law ∧
      ∀ {X : Type} [MeasurableSpace X], ∀ U : Set (X × B), MeasurableSet U →
        Measurable (fun p : B × X => (law p.1 : Measure B) {y | (p.2, y) ∈ U}) := by
  -- Embed Borel Baire space in Cantor space and retract measurably.
  obtain ⟨e, he, hi⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated B
  have emb := he.measurableEmbedding hi
  -- The weak space of Cantor laws is compact metrizable.
  let : MetricSpace (ProbabilityMeasure (ℕ → Bool)) := metrizableSpaceMetric _
  obtain ⟨q, hq, hsurj⟩ :=
    PolishSpace.exists_nat_nat_continuous_surjective (ProbabilityMeasure (ℕ → Bool))
  let law (c : B) := (q c).map emb.invFun
  refine ⟨law, ?_, ?_⟩
  · intro μ
    obtain ⟨c, hc⟩ := hsurj (μ.map e)
    refine ⟨c, ProbabilityMeasure.toMeasure_injective ?_⟩
    unfold law
    rw [hc, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map emb.measurable_invFun he, emb.leftInverse_invFun.id, Measure.map_id]
  · -- Clopens generate the Cantor Borel field and have empty boundary.
    have hqμ : Measurable (fun c : B => (q c : Measure (ℕ → Bool))) := by
      refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
        (BorelSpace.measurable_eq.trans
          (borel_eq_generateFrom_of_subbasis isTopologicalBasis_isClopen.eq_generateFrom))
        (fun _ hs _ ht _ => IsClopen.inter hs ht) ?_
      intro s hs
      have h : IsClopen s := hs
      apply Continuous.measurable
      refine continuous_iff_continuousAt.mpr fun c =>
        ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
          (hq.continuousAt (x := c)) ?_
      rw [h.frontier_eq, measure_empty]
    have hlaw : Measurable (fun c : B => (law c : Measure B)) :=
      (Measure.measurable_map emb.invFun emb.measurable_invFun).comp hqμ
    intro X mX U hU
    let K : Kernel (B × X) B := ⟨fun p => law p.1, hlaw.comp measurable_fst⟩
    exact Kernel.measurable_kernel_prodMk_left_of_finite (κ := K)
      ((measurable_fst.snd.prodMk measurable_snd) hU)
      (fun p => inferInstanceAs (IsFiniteMeasure (law p.1 : Measure B)))

#print axioms lawNames

end InvariantsUniversality.DoubleLarge
