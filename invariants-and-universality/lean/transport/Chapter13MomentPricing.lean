module

public import KellererBorel
public import Mathlib.Data.EReal.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Metrizable.Uniformity

public section

open scoped Classical BigOperators Topology ENNReal
open Set Filter MeasureTheory
open InvariantsUniversality.Transport.Quotas InvariantsUniversality.Transport.Capacity

namespace InvariantsUniversality.Transport.MomentSchedule

/-- The printed threshold 1-2^(-n), with Lean's n=0 corresponding to printed n=1. -/
@[expose] noncomputable def chapterMomentThreshold (n : ℕ) : ℝ := 1 - (1/2 : ℝ)^(n+1)

private theorem chapterMomentThreshold_lt (n : ℕ) : chapterMomentThreshold n < 1 :=
  sub_lt_self _ (pow_pos (by norm_num) _)

private theorem chapterMomentThreshold_tendsto : Tendsto chapterMomentThreshold atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    (show StrictMono (fun n : ℕ => n+1) from fun _ _ h => Nat.add_lt_add_right h 1).tendsto_atTop
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num)
    (show (1/2 : ℝ) < 1 by norm_num)).comp hn
  change Tendsto (fun n : ℕ => 1 - (1/2 : ℝ)^(n+1)) atTop (𝓝 1)
  simpa only [Function.comp_apply,sub_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub hp

private theorem ereal_sSup_real_of_isLUB {S : Set ℝ} {v : ℝ} (h : IsLUB S v) :
    sSup ((fun z : ℝ => (z : EReal)) '' S) = (v : EReal) := by
  have hn : S.Nonempty := by
    by_contra h0
    have H := h.2 (show v-1 ∈ upperBounds S from fun z hz => (h0 ⟨z,hz⟩).elim)
    linarith
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨z,hz,rfl⟩
    exact EReal.coe_le_coe_iff.mpr (h.1 hz)
  · have H : sSup ((fun z : ℝ => (z : EReal)) '' S) ∈
        upperBounds ((fun z : ℝ => (z : EReal)) '' S) := fun _ h => le_sSup h
    generalize he : sSup ((fun z : ℝ => (z : EReal)) '' S) = b at H ⊢
    cases b using EReal.rec with
    | bot =>
      obtain ⟨z,hz⟩ := hn
      exact ((EReal.bot_lt_coe z).not_ge (H (mem_image_of_mem _ hz))).elim
    | coe b => exact EReal.coe_le_coe_iff.mpr (h.2 (fun z hz =>
        EReal.coe_le_coe_iff.mp (H (mem_image_of_mem _ hz))))
    | top => exact le_top

private theorem ereal_sInf_real_of_isGLB {S : Set ℝ} {v : ℝ} (h : IsGLB S v) :
    sInf ((fun z : ℝ => (z : EReal)) '' S) = (v : EReal) := by
  have hn : S.Nonempty := by
    by_contra h0
    have H := h.2 (show v+1 ∈ lowerBounds S from fun z hz => (h0 ⟨z,hz⟩).elim)
    linarith
  apply le_antisymm
  · have H : sInf ((fun z : ℝ => (z : EReal)) '' S) ∈
        lowerBounds ((fun z : ℝ => (z : EReal)) '' S) := fun _ h => sInf_le h
    generalize he : sInf ((fun z : ℝ => (z : EReal)) '' S) = b at H ⊢
    cases b using EReal.rec with
    | bot => exact bot_le
    | coe b => exact EReal.coe_le_coe_iff.mpr (h.2 (fun z hz =>
        EReal.coe_le_coe_iff.mp (H (mem_image_of_mem _ hz))))
    | top =>
      obtain ⟨z,hz⟩ := hn
      exact ((EReal.coe_lt_top z).not_ge (H (mem_image_of_mem _ hz))).elim
  · apply le_sInf
    rintro _ ⟨z,hz,rfl⟩
    exact EReal.coe_le_coe_iff.mpr (h.1 hz)

private theorem ereal_sSup_real_eq_top_of_unbounded (S : Set ℝ)
    (h : ∀ b : ℝ, ∃ v ∈ S, b < v) : sSup ((fun z : ℝ => (z : EReal)) '' S) = ⊤ := by
  apply sSup_eq_top.mpr
  intro b hb
  cases b using EReal.rec with
  | bot =>
    obtain ⟨z,hz,_⟩ := h 0
    exact ⟨z,mem_image_of_mem _ hz,EReal.bot_lt_coe z⟩
  | coe b =>
    obtain ⟨z,hz,hbz⟩ := h b
    exact ⟨z,mem_image_of_mem _ hz,EReal.coe_lt_coe_iff.mpr hbz⟩
  | top => exact (lt_irrefl _ hb).elim

/-- The schedule contains an increasing compact chain for each actual payoff. -/
structure ChapterBorelMomentSchedule {I Z : Type*} [TopologicalSpace Z] (u : Option I → Z → ℝ) where
  sets : Option I → ℕ → Set Z
  monotone_sets : ∀ i, Monotone (sets i)
  isCompact_sets : ∀ i n, IsCompact (sets i n)
  continuousOn_sets : ∀ i n, ContinuousOn (u i) (sets i n)

/-- Only finite nonnegative schedule prices enter the middle supremum. -/
abbrev ChapterSchedulePrices (I : Type*) :=
  {θ : (Option I × ℕ) →₀ ℝ // ∀ j, 0 ≤ θ j}

section CompactJoin

variable {X Y I : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- Unrestricted inner probability infimum for one exact pair of finite prices. -/
@[expose] noncomputable def chapterUnrestrictedInnerValue (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) (u : Option I → X × Y → ℝ) (c : I → ℝ)
    (D : ChapterBorelMomentSchedule u) (m : I →₀ ℝ) (θ : ChapterSchedulePrices I) : ℝ :=
  schedulePricedInf (compactScheduleMomentCost (μ := μ) (ν := ν) u c m)
    (fun j p => physicalScheduleDeficit D.sets chapterMomentThreshold j p.val) θ.val

/-- The ordinary pointwise Borel marginal dual for the same inner problem. -/
@[expose] noncomputable def chapterInnerMarginalValue (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) (u : Option I → X × Y → ℝ) (c : I → ℝ)
    (D : ChapterBorelMomentSchedule u) (m : I →₀ ℝ) (θ : ChapterSchedulePrices I) : EReal :=
  sSup ((fun z : ℝ => (z : EReal)) '' realMarginalMinorantCosts μ ν
    (physicalPricedMomentIntegrand u c D.sets chapterMomentThreshold m θ.val))

private theorem chapterInnerValue_dual (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (u : Option I → X × Y → ℝ) (hu : ∀ i, Measurable (u i))
    (M : Option I → ℝ) (hb : ∀ i z, |u i z| ≤ M i) (c : I → ℝ)
    (D : ChapterBorelMomentSchedule u) (m : I →₀ ℝ) (θ : ChapterSchedulePrices I) :
    chapterInnerMarginalValue μ ν u c D m θ =
       (chapterUnrestrictedInnerValue μ ν u c D m θ : EReal) := by
  exact ereal_sSup_real_of_isLUB
    (schedule_priced_inf_has_bounded_borel_marginal_dual μ ν u hu M hb c D.sets
      (fun i n => (D.isCompact_sets i n).isClosed.measurableSet) chapterMomentThreshold m θ.val)

omit [CompactSpace X] [CompactSpace Y] [BorelSpace X] [BorelSpace Y] in
private theorem chapterSup_prices (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (u : Option I → X × Y → ℝ) (c : I → ℝ) (D : ChapterBorelMomentSchedule u) :
    (⨆ m : I →₀ ℝ, ⨆ θ : ChapterSchedulePrices I,
      (chapterUnrestrictedInnerValue μ ν u c D m θ : EReal)) =
      sSup ((fun z : ℝ => (z : EReal)) ''
        compactScheduleUnrestrictedValues μ ν D.sets chapterMomentThreshold u c) := by
  apply le_antisymm
  · apply iSup_le
    intro m
    apply iSup_le
    rintro ⟨θ,hθ⟩
    exact le_sSup ⟨_,⟨m,θ,hθ,rfl⟩,rfl⟩
  · apply sSup_le
    rintro _ ⟨z,⟨m,θ,hθ,rfl⟩,rfl⟩
    exact (le_iSup
      (fun t => (chapterUnrestrictedInnerValue μ ν u c D m t : EReal)) (⟨θ,hθ⟩ : ChapterSchedulePrices I)).trans
      (le_iSup (fun m => ⨆ θ : ChapterSchedulePrices I,
        (chapterUnrestrictedInnerValue μ ν u c D m θ : EReal)) m)

private theorem chapterOuterPriceValue_eq (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (u : Option I → X × Y → ℝ) (hu : ∀ i, Measurable (u i))
    (M : Option I → ℝ) (hM : ∀ i, 0 ≤ M i) (hb : ∀ i z, |u i z| ≤ M i) (c : I → ℝ) :
    (⨅ D : ChapterBorelMomentSchedule u, ⨆ m : I →₀ ℝ, ⨆ θ : ChapterSchedulePrices I,
      (chapterUnrestrictedInnerValue μ ν u c D m θ : EReal)) =
      sInf ((fun z : ℝ => (z : EReal)) '' outerCompactScheduleFiniteValues μ ν chapterMomentThreshold u c) := by
  let A := outerCompactScheduleFiniteValues μ ν chapterMomentThreshold u c
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨z,⟨D,hDm,hDc,hD,hz⟩,rfl⟩
    let D' : ChapterBorelMomentSchedule u := ⟨D,hDm,hDc,hD⟩
    exact (iInf_le _ D').trans_eq ((chapterSup_prices μ ν u c D').trans
      (ereal_sSup_real_of_isLUB hz))
  · apply le_iInf
    intro D
    rw [chapterSup_prices]
    have H := fixed_compact_schedule_borel_moment_unrestricted_dual μ ν D.sets chapterMomentThreshold
      chapterMomentThreshold_tendsto u hu M hM hb (fun i n => (D.isCompact_sets i n).isClosed)
      D.continuousOn_sets c
    by_cases hf : ∃ p : ScheduleLaw μ ν D.sets chapterMomentThreshold, ∀ i,
        (∫ z, u (some i) z ∂p.val.measure) = c i
    · obtain ⟨p,_,_,hV⟩ := H.1 hf
      rw [ereal_sSup_real_of_isLUB hV]
      exact sInf_le ⟨_,⟨D.sets,D.monotone_sets,D.isCompact_sets,D.continuousOn_sets,hV⟩,rfl⟩
    · rw [ereal_sSup_real_eq_top_of_unbounded _ (H.2 hf)]
      exact le_top

end CompactJoin

private theorem ereal_sInf_of_lower_cofinal {A P : Set ℝ} (hAP : A ⊆ P)
    (hco : ∀ v ∈ P, ∃ w ∈ A, w ≤ v) :
    sInf ((fun x : ℝ => (x : EReal)) '' A) = sInf ((fun x : ℝ => (x : EReal)) '' P) := by
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,hwv⟩ := hco v hv
    exact (sInf_le (mem_image_of_mem (fun x : ℝ => (x : EReal)) hw)).trans
      (EReal.coe_le_coe_iff.mpr hwv)
  · apply le_sInf
    rintro _ ⟨v,hv,rfl⟩
    exact sInf_le (mem_image_of_mem (fun x : ℝ => (x : EReal)) (hAP hv))

section StandardBorelJoin

variable {A B I : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace A] [StandardBorelSpace B]

noncomputable local instance : MetricSpace (ℕ → Bool) :=
  TopologicalSpace.metrizableSpaceMetric _

/-- Edition VII, Theorem 13.4.1 (Compact restrictions and modified prices).
On genuine compact metric presentations of arbitrary standard Borel
marginals, the physical constrained infimum equals the infimum over
schedules of the supremum over signed moment and nonnegative schedule
prices of the unrestricted coupling infimum. Every such inner value
equals its ordinary pointwise Borel measurable marginal dual. This
pointwise identity is substituted only at that inner level. The
extended-real convention assigns +infinity to an infeasible physical
problem, and the last clause is the exact finite attainment equivalence. -/
theorem chapter_13_4_1_compact_restrictions_and_modified_prices
    (μ : ProbabilityMeasure A) (ν : ProbabilityMeasure B)
    (u : Option I → A × B → ℝ) (hu : ∀ i, Measurable (u i))
    (M : Option I → ℝ) (hM : ∀ i, 0 ≤ M i) (hb : ∀ i z, |u i z| ≤ M i) (c : I → ℝ) :
    ∃ (K L : Set (ℕ → Bool)) (e : A ≃ᵐ ↥K) (f : B ≃ᵐ ↥L),
      IsClosed K ∧ IsClosed L ∧
      let μ' := μ.map e
      let ν' := ν.map f
      let U := fun i => u i ∘ Prod.map e.symm f.symm
      let P := feasiblePhysicalMomentValues μ ν u c
      let S := outerCompactScheduleFiniteValues μ' ν' chapterMomentThreshold U c
      let val : EReal := sInf ((fun x : ℝ => (x : EReal)) '' P)
      (val = ⨅ D : ChapterBorelMomentSchedule U, ⨆ m : I →₀ ℝ, ⨆ θ : ChapterSchedulePrices I,
        (chapterUnrestrictedInnerValue μ' ν' U c D m θ : EReal)) ∧
      (∀ (D : ChapterBorelMomentSchedule U) (m : I →₀ ℝ) (θ : ChapterSchedulePrices I),
        (chapterUnrestrictedInnerValue μ' ν' U c D m θ : EReal) =
          chapterInnerMarginalValue μ' ν' U c D m θ) ∧
      (val = ⨅ D : ChapterBorelMomentSchedule U, ⨆ m : I →₀ ℝ, ⨆ θ : ChapterSchedulePrices I,
        chapterInnerMarginalValue μ' ν' U c D m θ) ∧
      (val = ⊤ ↔ P = ∅) ∧
      (∀ v : ℝ, IsLeast S v ↔ IsLeast P v) := by
  obtain ⟨K,hK,⟨e⟩⟩ := exists_closed_cantor_measurable_presentation A
  obtain ⟨L,hL,⟨f⟩⟩ := exists_closed_cantor_measurable_presentation B
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK.isCompact
  let : CompactSpace ↥L := isCompact_iff_compactSpace.mp hL.isCompact
  refine ⟨K,L,e,f,hK,hL,?_⟩
  dsimp only
  let μ' := μ.map e
  let ν' := ν.map f
  let U : Option I → ↥K × ↥L → ℝ := fun i => u i ∘ Prod.map e.symm f.symm
  have hU (i : Option I) : Measurable (U i) :=
    (hu i).comp (e.symm.measurable.prodMap f.symm.measurable)
  have hUb (i : Option I) (z : ↥K × ↥L) : |U i z| ≤ M i :=
    hb i (Prod.map e.symm f.symm z)
  have hP : feasiblePhysicalMomentValues μ ν u c = feasiblePhysicalMomentValues μ' ν' U c :=
    feasible_physical_moment_values_eq_of_measurable_retractions μ ν u hu c
      e.measurable f.measurable e.symm.measurable f.symm.measurable e.left_inv f.left_inv
  have hCo := outer_compact_schedule_prices_physical_and_lower_cofinal μ' ν' chapterMomentThreshold
    chapterMomentThreshold_tendsto chapterMomentThreshold_lt U hU M hM hUb c
  have hEq :=
    (chapterOuterPriceValue_eq μ' ν' U hU M hM hUb c).trans
      ((ereal_sInf_of_lower_cofinal hCo.1 hCo.2).trans (congrArg (fun P : Set ℝ =>
        sInf ((fun x : ℝ => (x : EReal)) '' P)) hP.symm))
  have hIn (D : ChapterBorelMomentSchedule U) (m : I →₀ ℝ) (θ : ChapterSchedulePrices I) :
      (chapterUnrestrictedInnerValue μ' ν' U c D m θ : EReal) =
        chapterInnerMarginalValue μ' ν' U c D m θ :=
    (chapterInnerValue_dual μ' ν' U hU M hUb c D m θ).symm
  refine ⟨hEq.symm,hIn,?_,?_,?_⟩
  · exact hEq.symm.trans (by simp only [hIn]; rfl)
  · constructor
    · intro h
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro r hr
      have H := sInf_le (mem_image_of_mem (fun x : ℝ => (x : EReal)) hr)
      rw [h] at H
      exact (EReal.coe_lt_top r).not_ge H
    · intro h
      simp [h]
  · intro v
    rw [hP]
    exact (outer_compact_schedule_price_infimum_and_attainment μ' ν' chapterMomentThreshold
      chapterMomentThreshold_tendsto chapterMomentThreshold_lt U hU M hM hUb c).2.2 v

end StandardBorelJoin

/-- A Borel support constraint in Theorem 13.4.1 means measure one, not
topological support contained in an arbitrary Borel set. -/
theorem chapter_borel_support_iff_zero_indicator_moment {Z : Type*} [MeasurableSpace Z]
    (p : ProbabilityMeasure Z) (H : Set Z) (hH : MeasurableSet H) :
    (p : Measure Z) H = 1 ↔ (∫ z, Hᶜ.indicator (1 : Z → ℝ) z ∂(p : Measure Z)) = 0 := by
  rw [integral_indicator_one hH.compl,probReal_compl_eq_one_sub hH]
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top (p : Measure Z) H) ENNReal.one_ne_top]
  change (p : Measure Z).real H = (1 : ℝ≥0∞).toReal ↔ _
  rw [ENNReal.toReal_one]
  constructor <;> intro h <;> linarith


end InvariantsUniversality.Transport.MomentSchedule


