module

public import ScheduleFixed
public import CompactMoving
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The exact smooth forward direction of VII 13.3.1 on noncompact Polish spaces. -/

public section

open scoped Classical Topology ENNReal BigOperators
open Set Filter MeasureTheory
open InvariantsUniversality.Transport.Quotas InvariantsUniversality.Transport.MomentSchedule
open InvariantsUniversality.Transport.FiniteObservable

namespace InvariantsUniversality.Transport.SmoothAgreement

section PolishCoupling

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace X] [PolishSpace Y] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- The entire narrow coupling body of fixed Polish probability marginals
is compact, without compactness of either original space. -/
theorem isCompact_probabilityCouplings_polish (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    IsCompact {p : ProbabilityMeasure (X × Y) | p.map Prod.fst = μ ∧ p.map Prod.snd = ν} := by
  let S := {p : ProbabilityMeasure (X × Y) | p.map Prod.fst = μ ∧ p.map Prod.snd = ν}
  have hF : IsClosed {p : ProbabilityMeasure (X × Y) | p.map Prod.fst = μ} :=
    isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const
  have hG : IsClosed {p : ProbabilityMeasure (X × Y) | p.map Prod.snd = ν} :=
    isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const
  have hS : IsClosed S := hF.inter hG
  have hμ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton_of_innerRegular (μ := (μ : Measure X)))
  have hν := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_singleton_of_innerRegular (μ := (ν : Measure Y)))
  have ht : IsTightMeasureSet {((p : ProbabilityMeasure (X × Y)) : Measure (X × Y)) | p ∈ S} := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    have hh := ENNReal.half_pos hε.ne'
    obtain ⟨K,hK,hKμ⟩ := hμ (ε/2) hh
    obtain ⟨L,hL,hLν⟩ := hν (ε/2) hh
    refine ⟨K ×ˢ L,hK.prod hL,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    have hx : (p : Measure (X × Y)).map Prod.fst = (μ : Measure X) :=
      congrArg (fun q : ProbabilityMeasure X => (q : Measure X)) hp.1
    have hy : (p : Measure (X × Y)).map Prod.snd = (ν : Measure Y) :=
      congrArg (fun q : ProbabilityMeasure Y => (q : Measure Y)) hp.2
    have he : (K ×ˢ L)ᶜ = (Prod.fst ⁻¹' Kᶜ) ∪ (Prod.snd ⁻¹' Lᶜ) := by
      ext z
      simp only [mem_compl_iff,mem_prod,mem_union,mem_preimage,not_and_or]
    rw [he]
    apply (measure_union_le _ _).trans
    rw [← Measure.map_apply measurable_fst hK.isClosed.measurableSet.compl,
      ← Measure.map_apply measurable_snd hL.isClosed.measurableSet.compl,hx,hy]
    exact (add_le_add (hKμ _ (mem_singleton _)) (hLν _ (mem_singleton _))).trans_eq
      (ENNReal.add_halves ε)
  have H := isCompact_closure_of_isTightMeasureSet ht
  rwa [hS.closure_eq] at H

end PolishCoupling

section ClosedMass

variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]

/-- Real closed-event mass is narrow upper semicontinuous even on a
noncompact space; specialize the existing moving-neighborhood lemma. -/
theorem probability_closed_mass_usc (E : Set Z) (hE : IsClosed E) :
    UpperSemicontinuous (fun p : ProbabilityMeasure Z => (p : Measure Z).real E) := by
  intro p y hy
  have ht : 0 < y - (p : Measure Z).real E := sub_pos.mpr hy
  have H := eventually_measureReal_cthickening_lt_of_tendsto
    (tendsto_id (x := 𝓝 p)) hE (r := fun _ => (0 : ℝ)) tendsto_const_nhds ht
  have hc : (p : Measure Z).real E + (y - (p : Measure Z).real E) = y := by linarith
  simpa only [id_eq,Metric.cthickening_zero,hE.closure_eq,hc] using H

end ClosedMass

section Refine

variable {X : Type*} [t : TopologicalSpace X] [pX : PolishSpace X]
    [mX : MeasurableSpace X] [bX : BorelSpace X]

/-- The same Borel sigma-algebra is explicitly retained when a smooth
Cantor-valued classifier is made continuous by a finer Polish topology. -/
theorem smooth_classifier_finer_polish_same_borel (q : X → ℕ → Bool) (hq : Measurable q) :
    ∃ t' : TopologicalSpace X, t' ≤ t ∧ @PolishSpace X t' ∧
      @borel X t' = mX ∧ @Continuous X (ℕ → Bool) t' _ q := by
  obtain ⟨t',hlt,hc,hp⟩ := hq.exists_continuous
  refine ⟨t',hlt,hp,?_,hc⟩
  exact (borel_eq_borel_of_le hp pX hlt).trans bX.measurable_eq.symm

end Refine

section AbstractSignedMaximum

variable {S I : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]

private theorem quotaWeight_two_signs (m : (I ⊕ I) →₀ ℚ) (a : I → ℝ) :
    quotaWeight m (Sum.elim a (fun i => -a i)) = momentPrice (mergeMomentPrices m) a := by
  have H := quotaWeight_opposite_eq_neg_momentPrice m (fun i => -a i)
  have he : (Sum.elim (fun i => - -a i) (fun i => -a i) : I ⊕ I → ℝ) =
      Sum.elim a (fun i => -a i) := by
    funext i
    cases i with
    | inl i => simp only [Sum.elim_inl,neg_neg]
    | inr i => rfl
  rw [he] at H
  simpa only [momentPrice,Finsupp.sum,mul_neg,Finset.sum_neg_distrib,neg_neg] using H

/-- Exact equality-constrained maximum for an upper semicontinuous score
and continuous exact moments. The objective need not be continuous. -/
theorem compact_usc_max_eq_signed_moment_inf
    (g : I → S → ℝ) (r : I → ℝ) (w : S → ℝ)
    (hg : ∀ i, Continuous (g i)) (hw : UpperSemicontinuous w)
    (hmix : ∀ (x y : S) (a b : ℝ), 0 ≤ a → 0 ≤ b → a+b=1 →
      ∃ z : S, a*w x+b*w y ≤ w z ∧ ∀ j, g j z = a*g j x+b*g j y)
    (hf : ∃ x, ∀ i, g i x = r i) :
    (∃ x : S, (∀ i, g i x = r i) ∧
      (∀ y : S, (∀ i, g i y = r i) → w y ≤ w x) ∧
      IsGLB {v : ℝ | ∃ m : I →₀ ℝ,
        quotaSupport (fun y => w y + momentPrice m (fun i => g i y)) - momentPrice m r = v}
        (w x)) ∧
    ∀ m : I →₀ ℝ, IsGreatest (range fun y : S => w y + momentPrice m (fun i => g i y))
      (quotaSupport (fun y : S => w y + momentPrice m (fun i => g i y))) := by
  let G : (I ⊕ I) → S → ℝ := Sum.elim g (fun i x => -g i x)
  let C : (I ⊕ I) → ℝ := Sum.elim r (fun i => -r i)
  have hG (j : I ⊕ I) : UpperSemicontinuous (G j) := by
    cases j with
    | inl j => exact (hg j).upperSemicontinuous
    | inr j => exact (hg j).neg.upperSemicontinuous
  have hMix : JointQuotaMix (fun j : Option (I ⊕ I) => j.elim w G) := by
    intro x y a b ha hb hab
    obtain ⟨z,hz,hEq⟩ := hmix x y a b ha hb hab
    refine ⟨z,fun i => ?_⟩
    cases i with
    | none => exact hz
    | some i =>
      cases i with
      | inl i => exact (hEq i).ge
      | inr i =>
        change a * (-g i x) + b * (-g i y) ≤ -g i z
        linarith [hEq i]
  have hiff (x : S) : (∀ i, g i x = r i) ↔ ∀ j, C j ≤ G j x := by
    constructor
    · intro h j
      cases j with
      | inl j => exact (h j).ge
      | inr j => exact neg_le_neg (h j).le
    · intro h j
      exact le_antisymm (neg_le_neg_iff.mp (h (Sum.inr j))) (h (Sum.inl j))
  obtain ⟨p,hp,hmax,hdual⟩ := compact_quota_constrained_max_eq_rational_inf G C w hG hw hMix
    (hf.imp fun x => (hiff x).mp)
  have hp' := (hiff p).mpr hp
  have hat (m : I →₀ ℝ) : IsGreatest (range fun y => w y + momentPrice m (fun i => g i y))
      (quotaSupport (fun y => w y + momentPrice m (fun i => g i y))) := by
    obtain ⟨x,hx,hm⟩ := quotaSupport_attained _ (hw.add
      (momentPrice_continuous g hg m).upperSemicontinuous)
    refine ⟨⟨x,hx⟩,?_⟩
    rintro y ⟨z,hz⟩
    rw [← hz]
    exact hm z
  refine ⟨⟨p,hp',fun y hy => hmax y ((hiff y).mp hy),⟨?_,?_⟩⟩,hat⟩
  · rintro _ ⟨m,rfl⟩
    have H := (hat m).2 (mem_range_self p)
    rw [show (fun i => g i p) = r from funext hp'] at H
    linarith
  · intro b hb
    apply hdual.2
    rintro _ ⟨m,_,rfl⟩
    have h1 (y : S) : quotaWeight m (fun j => G j y) =
         momentPrice (mergeMomentPrices m) (fun i => g i y) := by
      have H : (fun j => G j y) = Sum.elim (fun i => g i y) (fun i => -g i y) := by
        funext j
        cases j <;> rfl
      rw [H,quotaWeight_two_signs]
    have h2 : quotaWeight m C = momentPrice (mergeMomentPrices m) r := quotaWeight_two_signs m r
    rw [h2]
    simp only [h1]
    exact hb ⟨mergeMomentPrices m,rfl⟩

end AbstractSignedMaximum

section SmoothApplication

variable {X I : Type*} [t : TopologicalSpace X] [PolishSpace X]
    [mX : MeasurableSpace X] [BorelSpace X]

/-- The positive direction of VII 13.3.1: smooth agreement has an attained
optimum for every feasible family of bounded continuous exact moments;
its ordinary real signed finite-moment dual is exact and every inner
unrestricted supremum is attained. The refinement changes no Borel
sets or probability budgets. No continuous-potential marginal
representation or converse is part of this statement. -/
theorem smooth_agreement_attains_and_has_exact_ordinary_moment_dual
    (E : Set (X × X)) (q : X → ℕ → Bool) (hq : Measurable q)
    (hE : ∀ x y, (x,y) ∈ E ↔ q x = q y)
    (μ ν : ProbabilityMeasure X) (f : I → X × X → ℝ) (hf : ∀ i, Continuous (f i))
    (M : I → ℝ) (hb : ∀ i z, |f i z| ≤ M i) (r : I → ℝ)
    (hF : ∃ p : CompactQuotaLaw μ ν, ∀ i, (∫ z, f i z ∂p.measure) = r i) :
    (∃ p : CompactQuotaLaw μ ν,
      (∀ i, (∫ z, f i z ∂p.measure) = r i) ∧
      (∀ p' : CompactQuotaLaw μ ν, (∀ i, (∫ z, f i z ∂p'.measure) = r i) →
        p'.measure.real E ≤ p.measure.real E) ∧
      IsGLB {v : ℝ | ∃ m : I →₀ ℝ,
        quotaSupport (fun p' : CompactQuotaLaw μ ν =>
          p'.measure.real E + momentPrice m (fun i => ∫ z, f i z ∂p'.measure)) - momentPrice m r = v}
        (p.measure.real E)) ∧
    ∀ m : I →₀ ℝ, IsGreatest (range fun p' : CompactQuotaLaw μ ν =>
      p'.measure.real E + momentPrice m (fun i => ∫ z, f i z ∂p'.measure))
      (quotaSupport (fun p' : CompactQuotaLaw μ ν =>
        p'.measure.real E + momentPrice m (fun i => ∫ z, f i z ∂p'.measure))) := by
  obtain ⟨t',hlt,hp,hB,hcq⟩ := smooth_classifier_finer_polish_same_borel q hq
  have hC (i : I) : @Continuous (X × X) ℝ (@instTopologicalSpaceProd X X t' t') _ (f i) := by
    have H : @Continuous (X × X) (X × X) (@instTopologicalSpaceProd X X t' t')
      (@instTopologicalSpaceProd X X t t) id :=
      continuous_id_of_le (TopologicalSpace.prod_mono hlt hlt)
    have HH := @Continuous.comp (X × X) (X × X) ℝ (@instTopologicalSpaceProd X X t' t')
      (@instTopologicalSpaceProd X X t t) _ id (f i) (hf i) H
    simpa only [Function.comp_id] using HH
  let : TopologicalSpace X := t'
  let : PolishSpace X := hp
  let : BorelSpace X := ⟨hB.symm⟩
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric _
  have hEc : IsClosed E := by
    have H := isClosed_eq (hcq.comp continuous_fst) (hcq.comp continuous_snd)
    convert H using 1
    ext z
    exact hE z.1 z.2
  let : CompactSpace (CompactQuotaLaw μ ν) :=
    isCompact_iff_compactSpace.mp (isCompact_probabilityCouplings_polish μ ν)
  let : Nonempty (CompactQuotaLaw μ ν) := hF.elim fun p _ => ⟨p⟩
  let g (i : I) (p : CompactQuotaLaw μ ν) := ∫ z, f i z ∂p.measure
  let w (p : CompactQuotaLaw μ ν) := p.measure.real E
  have hg (i : I) : Continuous (g i) := by
    let V := BoundedContinuousFunction.ofNormedAddCommGroup (f i) (hC i) (M i)
      (fun z => by simpa only [Real.norm_eq_abs] using hb i z)
    exact (ProbabilityMeasure.continuous_integral_boundedContinuousFunction V).comp
      continuous_subtype_val
  have hw : UpperSemicontinuous w := (probability_closed_mass_usc E hEc).comp continuous_subtype_val
  have hmix : ∀ (x y : CompactQuotaLaw μ ν) (a b : ℝ), 0 ≤ a → 0 ≤ b → a+b=1 →
      ∃ z : CompactQuotaLaw μ ν, a*w x+b*w y ≤ w z ∧ ∀ j, g j z = a*g j x+b*g j y := by
    intro x y a b ha hb' hab
    let D : Option I → ℕ → Set (X × X) := fun _ _ => univ
    let α : ℕ → ℝ := fun _ => 0
    let u : Option I → X × X → ℝ := fun i => i.elim (E.indicator (fun _ => 1)) f
    let M' : Option I → ℝ := fun i => i.elim 1 M
    have hu (j : Option I) : Measurable (u j) := by
      cases j with
      | none => exact measurable_const.indicator hEc.measurableSet
      | some i => exact (hC i).measurable
    have hub (j : Option I) (z : X × X) : |u j z| ≤ M' j := by
      cases j with
      | none =>
        change |E.indicator (fun _ => (1 : ℝ)) z| ≤ 1
        by_cases hz : z ∈ E <;> simp [hz]
      | some i => exact hb i z
    let emb (p : CompactQuotaLaw μ ν) : ScheduleLaw μ ν D α := ⟨p,fun _ _ => measureReal_nonneg⟩
    obtain ⟨z,hz⟩ := scheduled_convex_mix_integrals μ ν D α u hu M' hub (emb x) (emb y) a b ha hb' hab
    refine ⟨z.val,?_,fun i => hz (some i)⟩
    have H := hz none
    change (∫ p, E.indicator 1 p ∂z.val.measure) =
      a * (∫ p, E.indicator 1 p ∂x.measure) + b * (∫ p, E.indicator 1 p ∂y.measure) at H
    simp only [integral_indicator_one hEc.measurableSet] at H
    exact H.ge
  exact compact_usc_max_eq_signed_moment_inf g r w hg hw hmix hF

end SmoothApplication

section PositiveSpecializations

variable {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The smooth forward assertion for one bounded nonnegative Lipschitz
zero moment, the printed condition (3). -/
theorem smooth_agreement_attains_one_lipschitz_zero_moment
    (E : Set (X × X)) (q : X → ℕ → Bool) (hq : Measurable q)
    (hE : ∀ x y, (x,y) ∈ E ↔ q x = q y)
    (μ ν : ProbabilityMeasure X) (F : X × X → ℝ) (d : MetricSpace (X × X))
    (hd : d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (X × X)))
    (L : NNReal) (hF : @LipschitzWith (X × X) ℝ d.toPseudoMetricSpace.toPseudoEMetricSpace _ L F)
    (b : ℝ) (hFn : ∀ z, 0 ≤ F z) (hFb : ∀ z, F z ≤ b)
    (hex : ∃ p : CompactQuotaLaw μ ν, (∫ z, F z ∂p.measure) = 0) :
    ∃ p : CompactQuotaLaw μ ν, (∫ z, F z ∂p.measure) = 0 ∧
      ∀ y : CompactQuotaLaw μ ν, (∫ z, F z ∂y.measure) = 0 →
        y.measure.real E ≤ p.measure.real E := by
  have hFc : Continuous F := by
    have HH := @LipschitzWith.continuous (X × X) ℝ
      d.toPseudoMetricSpace.toPseudoEMetricSpace _ L F hF
    change @Continuous (X × X) ℝ d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ F at HH
    rwa [hd] at HH
  obtain ⟨⟨p,hp,hm,_⟩,_⟩ := smooth_agreement_attains_and_has_exact_ordinary_moment_dual E q hq hE
    μ ν (fun _ : Unit => F) (fun _ => hFc) (fun _ => b)
    (fun _ z => (abs_of_nonneg (hFn z)).trans_le (hFb z)) (fun _ => 0)
    (hex.imp fun p hp => fun _ => hp)
  exact ⟨p,hp (),fun y hy => hm y (fun _ => hy)⟩

/-- The smooth forward assertion for a closed support quota. In particular
it covers the printed condition (4), including identical atomless marginals
and compact allowed sets. Equal marginals and atomlessness are not needed. -/
theorem smooth_agreement_attains_on_closed_allowed_set
    (E : Set (X × X)) (q : X → ℕ → Bool) (hq : Measurable q)
    (hE : ∀ x y, (x,y) ∈ E ↔ q x = q y)
    (μ ν : ProbabilityMeasure X) (H : Set (X × X)) (hH : IsClosed H)
    (hex : ∃ p : CompactQuotaLaw μ ν, p.measure H = 1) :
    ∃ p : CompactQuotaLaw μ ν, p.measure H = 1 ∧
      ∀ y : CompactQuotaLaw μ ν, y.measure H = 1 → y.measure.real E ≤ p.measure.real E := by
  have hN : H.Nonempty := by
    by_contra hn
    obtain ⟨p,hp⟩ := hex
    rw [not_nonempty_iff_eq_empty.mp hn,measure_empty] at hp
    exact zero_ne_one hp
  let F (z : X × X) : ℝ := min 1 (Metric.infDist z H)
  have hF : Continuous F := continuous_const.min (Metric.continuous_infDist_pt H)
  have hn (z : X × X) : 0 ≤ F z := le_min zero_le_one Metric.infDist_nonneg
  have hb (z : X × X) : |F z| ≤ 1 := (abs_of_nonneg (hn z)).trans_le (min_le_left _ _)
  have hzero (z : X × X) : F z = 0 ↔ z ∈ H := by
    have hh := Metric.mem_closure_iff_infDist_zero (x := z) hN
    rw [hH.closure_eq] at hh
    change min (1 : ℝ) (Metric.infDist z H) = 0 ↔ z ∈ H
    rw [hh]
    by_cases hs : Metric.infDist z H ≤ 1
    · rw [min_eq_right hs]
    · rw [min_eq_left (le_of_not_ge hs)]
      exact ⟨fun h => (one_ne_zero h).elim,fun h => (hs (h ▸ zero_le_one)).elim⟩
  have heq (p : CompactQuotaLaw μ ν) : (∫ z, F z ∂p.measure) = 0 ↔ p.measure H = 1 := by
    have hFI := Integrable.of_bound (μ := p.measure) hF.measurable.aestronglyMeasurable 1
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z)
    have he := integral_eq_zero_iff_of_nonneg hn hFI
    have hh : (F =ᵐ[p.measure] 0) ↔ ∀ᵐ z ∂p.measure, z ∈ H := by
      constructor <;> intro hp
      · filter_upwards [hp] with z hz
        exact (hzero z).mp hz
      · filter_upwards [hp] with z hz
        exact (hzero z).mpr hz
    rw [he,hh,ae_iff]
    exact prob_compl_eq_zero_iff hH.measurableSet
  obtain ⟨⟨p,hp,hm,_⟩,_⟩ := smooth_agreement_attains_and_has_exact_ordinary_moment_dual E q hq hE
    μ ν (fun _ : Unit => F) (fun _ => hF) (fun _ => 1) (fun _ => hb) (fun _ => 0)
    (hex.imp fun p hp => fun _ => (heq p).mpr hp)
  exact ⟨p,(heq p).mp (hp ()),fun y hy => hm y (fun _ => (heq y).mpr hy)⟩

end PositiveSpecializations

end InvariantsUniversality.Transport.SmoothAgreement

