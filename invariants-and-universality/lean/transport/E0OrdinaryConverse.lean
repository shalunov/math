module

public import HKLEmbedding
public import SmoothAgreement
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! An invariant Cantor probability and the ordinary-price E0 obstruction. -/

public section

open scoped Classical Topology BigOperators ENNReal
open Set Filter MeasureTheory Metric Function
open InvariantsUniversality.Transport.Quotas InvariantsUniversality.Transport.MomentSchedule
open InvariantsUniversality.Transport.SmoothAgreement
open InvariantsUniversality.HKLEmbedding InvariantsUniversality.HKLColoring

namespace InvariantsUniversality.Transport.E0Converse

abbrev Tape := ℕ → Bool

/-- Complement coordinates strictly before n, retaining the tail. -/
@[expose] def prefixFlip (n : ℕ) (x : Tape) : Tape := fun j => if j < n then !(x j) else x j

/-- Complement each coordinate. -/
@[expose] def everywhereFlip (x : Tape) : Tape := fun j => !(x j)

theorem prefixFlip_continuous (n : ℕ) : Continuous (prefixFlip n) := by
  apply continuous_pi
  intro j
  by_cases h : j < n
  · have he : (fun x : Tape => prefixFlip n x j) = Bool.not ∘ (fun a : Tape => a j) := by
      funext x
      simp [prefixFlip,h]
    rw [he]
    exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply j)
  · simpa only [prefixFlip,ite_eq_right h] using (continuous_apply (A := fun _ : ℕ => Bool) j)

theorem everywhereFlip_continuous : Continuous everywhereFlip :=
  continuous_pi fun j => (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply j)

theorem prefixFlip_tendsto_everywhereFlip (x : Tape) :
    Tendsto (fun n => prefixFlip n x) atTop (𝓝 (everywhereFlip x)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  exact tendsto_const_nhds.congr'
    ((eventually_ge_atTop (j+1)).mono fun n hn => by
      simp only [prefixFlip,everywhereFlip,ite_eq_left (show j < n from hn)])

theorem eZero_prefixFlip (n : ℕ) (x : Tape) : TauCeti.eZero x (prefixFlip n x) :=
  TauCeti.eZero_iff.mpr ((eventually_ge_atTop n).mono fun j hj => by simp [prefixFlip,not_lt.mpr hj])

theorem not_eZero_everywhereFlip (x : Tape) : ¬ TauCeti.eZero x (everywhereFlip x) := by
  intro h
  obtain ⟨n,hn⟩ := eventually_atTop.mp (TauCeti.eZero_iff.mp h)
  have ht := hn n le_rfl
  change x n = !(x n) at ht
  cases hx : x n <;> simp [hx] at ht

section FiniteCounts

variable {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z] [Fintype Z] [Nonempty Z]

/-- Uniform counting probability, needing no countable product library. -/
noncomputable def finiteCountingProbability (Z : Type*) [MeasurableSpace Z]
    [MeasurableSingletonClass Z] [Fintype Z] [Nonempty Z] : ProbabilityMeasure Z := by
  refine ⟨(Fintype.card Z : ℝ≥0∞)⁻¹ • Measure.count,⟨?_⟩⟩
  rw [Measure.smul_apply,smul_eq_mul,← Finset.coe_univ,Measure.count_apply_finset,Finset.card_univ]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

theorem finiteCountingProbability_map_equiv (e : Z ≃ Z) :
    (finiteCountingProbability Z).map e = finiteCountingProbability Z := by
  have he : Measurable e := measurable_of_countable e
  have hes : Measurable e.symm := measurable_of_countable e.symm
  have hm : (Measure.count : Measure Z).map e = Measure.count := by
    apply le_antisymm (e.injective.map_count_le he)
    have H := Measure.map_mono (e.symm.injective.map_count_le hes) he
    rw [Measure.map_map he hes] at H
    simpa only [Equiv.self_comp_symm,Measure.map_id] using H
  apply Subtype.ext
  change ((Fintype.card Z : ℝ≥0∞)⁻¹ • Measure.count).map e = _ 
  rw [Measure.map_smul _ he.aemeasurable,hm]
  rfl

end FiniteCounts

section InvariantLimits

variable {Z A : Type*} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [HasOuterApproxClosed Z]
    [MeasurableSpace Z] [BorelSpace Z]

/-- A common invariant probability for a family of continuous maps
whenever a sequence is eventually invariant under each fixed map. -/
theorem exists_common_fixed_probability_of_eventually_fixed
    (P : ℕ → ProbabilityMeasure Z) (T : A → Z → Z) (hT : ∀ i, Continuous (T i))
    (hP : ∀ i, ∀ᶠ n in atTop, (P n).map (T i) = P n) :
    ∃ p : ProbabilityMeasure Z, ∀ i, p.map (T i) = p := by
  let C (i : A) : Set (ProbabilityMeasure Z) := {p | p.map (T i) = p}
  have hc (i : A) : IsClosed (C i) := isClosed_eq (ProbabilityMeasure.continuous_map (hT i)) continuous_id
  obtain ⟨p,_,hp⟩ := isCompact_univ.inter_iInter_nonempty C hc (fun s => by
    have H : ∀ᶠ n in atTop, ∀ i : ↥s, (P n).map (T i.val) = P n :=
      eventually_all.2 fun i => hP i.val
    obtain ⟨n,hn⟩ := H.exists
    refine ⟨P n,mem_univ _,mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_⟩
    exact hn ⟨i,hi⟩)
  exact ⟨p,fun i => mem_iInter.mp hp i⟩

end InvariantLimits

private abbrev Sample (n : ℕ) := (Fin n → Bool) × Bool

private def sampleTape (n : ℕ) (x : Sample n) : Tape :=
  fun j => if hj : j < n then x.1 ⟨j,hj⟩ else x.2

private def samplePrefixFlip (n k : ℕ) : Sample n ≃ Sample n where
  toFun x := (fun i => if i.val < k then !(x.1 i) else x.1 i,x.2)
  invFun x := (fun i => if i.val < k then !(x.1 i) else x.1 i,x.2)
  left_inv x := Prod.ext (funext fun i => by by_cases h : i.val < k <;> simp [h]) rfl
  right_inv x := Prod.ext (funext fun i => by by_cases h : i.val < k <;> simp [h]) rfl

private def sampleEverywhereFlip (n : ℕ) : Sample n ≃ Sample n where
  toFun x := (fun i => !(x.1 i),!x.2)
  invFun x := (fun i => !(x.1 i),!x.2)
  left_inv _x := Prod.ext (funext fun _ => Bool.not_not _) (Bool.not_not _)
  right_inv _x := Prod.ext (funext fun _ => Bool.not_not _) (Bool.not_not _)

private theorem sampleTape_prefixFlip (n k : ℕ) (h : k ≤ n) :
    prefixFlip k ∘ sampleTape n = sampleTape n ∘ samplePrefixFlip n k := by
  funext x j
  by_cases hn : j < n
  · by_cases hk : j < k <;> simp [prefixFlip,sampleTape,samplePrefixFlip,hn,hk]
  · have hk : ¬ j < k := fun hj => hn (lt_of_lt_of_le hj h)
    simp [prefixFlip,sampleTape,samplePrefixFlip,hn,hk]

private theorem sampleTape_everywhereFlip (n : ℕ) :
    everywhereFlip ∘ sampleTape n = sampleTape n ∘ sampleEverywhereFlip n := by
  funext x j
  by_cases h : j < n <;> simp [everywhereFlip,sampleTape,sampleEverywhereFlip,h]

/-- A probability on entire Cantor space invariant under every finite
prefix complement and under the total complement. It is produced from
finite uniform tapes by compactness, not postulated as an iid input. -/
theorem exists_tape_probability_invariant_prefix_and_everywhereFlip :
    ∃ p : ProbabilityMeasure Tape, (∀ n, p.map (prefixFlip n) = p) ∧ p.map everywhereFlip = p := by
  let P (n : ℕ) := (finiteCountingProbability (Sample n)).map (sampleTape n)
  let T (k : Option ℕ) := k.elim everywhereFlip prefixFlip
  have hT (k : Option ℕ) : Continuous (T k) := by
    cases k with
    | none => exact everywhereFlip_continuous
    | some k => exact prefixFlip_continuous k
  have hP (k : Option ℕ) : ∀ᶠ n in atTop, (P n).map (T k) = P n := by
    have H (n : ℕ) (e : Sample n ≃ Sample n) (g : Tape → Tape) (hg : Measurable g)
        (he : g ∘ sampleTape n = sampleTape n ∘ e) : (P n).map g = P n := by
      have hm : Measurable (sampleTape n) := measurable_of_countable _
      apply Subtype.ext
      change Measure.map g (Measure.map (sampleTape n) ((finiteCountingProbability (Sample n)) : Measure _)) = _
      rw [Measure.map_map hg hm,he,← Measure.map_map hm (measurable_of_countable e)]
      exact congrArg (fun p : ProbabilityMeasure (Sample n) =>
        (p.map (sampleTape n) : Measure Tape)) (finiteCountingProbability_map_equiv e)
    cases k with
    | none =>
      exact Eventually.of_forall fun n => H n (sampleEverywhereFlip n) everywhereFlip
        everywhereFlip_continuous.measurable (sampleTape_everywhereFlip n)
    | some k =>
      exact (eventually_ge_atTop k).mono fun n hn => H n (samplePrefixFlip n k) (prefixFlip k)
        (prefixFlip_continuous k).measurable (sampleTape_prefixFlip n k hn)
  obtain ⟨p,hp⟩ := exists_common_fixed_probability_of_eventually_fixed P T hT hP
  exact ⟨p,fun k => hp (some k),hp none⟩

/-- Prefix-flip invariance already forces the Cantor law to have no atoms. -/
theorem nullSingleton_of_prefixFlip_invariant (p : ProbabilityMeasure Tape)
    (hpres : ∀ n, p.map (prefixFlip n) = p) : NullSingletonClass (p : Measure Tape) := by
  constructor
  intro x
  let Y (n : ℕ) := prefixFlip n x
  have hinj : Function.Injective Y := by
    intro n m he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have H := congrFun he n
      simp [Y,prefixFlip,h] at H
    · have H := congrFun he m
      simp [Y,prefixFlip,h] at H
  have hinv (n : ℕ) : Function.Involutive (prefixFlip n) := by
    intro a
    funext j
    by_cases h : j < n <;> simp [prefixFlip,h]
  have hm (n : ℕ) : (p : Measure Tape) ({Y n}) = (p : Measure Tape) {x} := by
    have he := congrArg (fun q : ProbabilityMeasure Tape => (q : Measure Tape) {Y n}) (hpres n)
    change ((p : Measure Tape).map (prefixFlip n)) {Y n} = _ at he
    rw [Measure.map_apply (prefixFlip_continuous n).measurable (measurableSet_singleton _)] at he
    have hpre : prefixFlip n ⁻¹' {Y n} = {x} := by
      ext z
      change prefixFlip n z = prefixFlip n x ↔ z = x
      exact (hinv n).injective.eq_iff
    rw [hpre] at he
    exact he.symm
  by_contra hx
  have hu : (p : Measure Tape) (⋃ n, ({Y n} : Set Tape)) = ∞ := by
    rw [measure_iUnion (fun n m h => disjoint_singleton.mpr fun hh => h (hinj hh))
      (fun _ => measurableSet_singleton _)]
    simp only [hm]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hx
  exact measure_ne_top (p : Measure Tape) _ hu


section OrdinaryGap

variable {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Two graph plans built from one sample, with the exact same two
marginals whenever the graph map preserves the tape law. -/
private noncomputable def tapeGraphCoupling (p : ProbabilityMeasure Tape) (j : Tape → X)
    (hj : Measurable j) (T : Tape → Tape) (hT : Measurable T) (hpres : p.map T = p) :
    CompactQuotaLaw (p.map j) (p.map j) := by
  let J (x : Tape) := (j x,j (T x))
  have hJ : Measurable J := hj.prodMk (hj.comp hT)
  refine ⟨p.map J,Subtype.ext ?_,Subtype.ext ?_⟩
  · change ((p : Measure Tape).map J).map Prod.fst = (p : Measure Tape).map j
    rw [Measure.map_map measurable_fst hJ]
    rfl
  · change ((p : Measure Tape).map J).map Prod.snd = (p : Measure Tape).map j
    rw [Measure.map_map measurable_snd hJ]
    change (p : Measure Tape).map (j ∘ T) = _
    rw [← Measure.map_map hj hT]
    exact congrArg (fun q : ProbabilityMeasure Tape => (q : Measure Tape).map j) hpres

/-- The literal ordinary signed price values in the one-zero-moment
case of (13.1), not the modified schedule prices. -/
@[expose] def oneZeroMomentOrdinaryValues (μ : ProbabilityMeasure X) (E : Set (X × X))
    (F : X × X → ℝ) : Set ℝ :=
  {v | ∃ m : Unit →₀ ℝ, quotaSupport (fun p : CompactQuotaLaw μ μ =>
    p.measure.real E + momentPrice m (fun _ => ∫ z, F z ∂p.measure)) = v}

private theorem singleton_momentPrice (m : Unit →₀ ℝ) (s : ℝ) :
    momentPrice m (fun _ => s) = m () * s := by
  rw [momentPrice,Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  simp

private theorem closed_allowance_zero_moment {H : Set (X × X)} (hH : IsClosed H) (hN : H.Nonempty)
    (p : ProbabilityMeasure (X × X)) :
    (∫ z, min (1 : ℝ) (Metric.infDist z H) ∂(p : Measure (X × X))) = 0 ↔
      (p : Measure (X × X)) H = 1 := by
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
  have hFI := Integrable.of_bound (μ := (p : Measure (X × X))) hF.measurable.aestronglyMeasurable 1
    (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z)
  have he := integral_eq_zero_iff_of_nonneg hn hFI
  have hh : (F =ᵐ[(p : Measure (X × X))] 0) ↔ ∀ᵐ z ∂(p : Measure (X × X)), z ∈ H := by
    constructor <;> intro hp
    · filter_upwards [hp] with z hz
      exact (hzero z).mp hz
    · filter_upwards [hp] with z hz
      exact (hzero z).mpr hz
  change (∫ z, F z ∂(p : Measure (X × X))) = 0 ↔ _
  rw [he,hh,ae_iff]
  exact prob_compl_eq_zero_iff hH.measurableSet

/-- The exact ordinary-price gap from a topological E0 reduction.
Finite-prefix complements already witness this direction, without an
odometer or a conditional split. -/
theorem ordinary_moment_price_gap_of_eZero_reduction
    (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (j : Tape → X) (hj : Continuous j) (hji : Injective j)
    (hred : ∀ x y, TauCeti.eZero x y ↔ E (j x) (j y)) :
    ∃ (μ : ProbabilityMeasure X) (F : X × X → ℝ),
      NullSingletonClass (μ : Measure X) ∧ LipschitzWith 1 F ∧ (∀ z, 0 ≤ F z ∧ F z ≤ 1) ∧
      IsGreatest {v : ℝ | ∃ p : CompactQuotaLaw μ μ,
        (∫ z, F z ∂p.measure) = 0 ∧ p.measure.real (graphOf E) = v} 0 ∧
      IsLeast (oneZeroMomentOrdinaryValues μ (graphOf E) F) 1 := by
  obtain ⟨p,hpres,hpresInf⟩ := exists_tape_probability_invariant_prefix_and_everywhereFlip
  let μ := p.map j
  let : NullSingletonClass (p : Measure Tape) := nullSingleton_of_prefixFlip_invariant p hpres
  have hμ : NullSingletonClass (μ : Measure X) := by
    constructor
    intro x
    change ((p : Measure Tape).map j) {x} = 0
    rw [Measure.map_apply hj.measurable (measurableSet_singleton _)]
    by_cases hx : x ∈ range j
    · obtain ⟨y,rfl⟩ := hx
      have he : j ⁻¹' {j y} = {y} := by
        ext z
        exact hji.eq_iff
      rw [he,measure_singleton]
    · have he : j ⁻¹' {x} = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => hx ⟨z,hz⟩
      rw [he,measure_empty]
  let J (x : Tape) := (j x,j (everywhereFlip x))
  have hJ : Continuous J := hj.prodMk (hj.comp everywhereFlip_continuous)
  let H := range J
  have hH : IsClosed H := (isCompact_range hJ).isClosed
  have hN : H.Nonempty := range_nonempty _
  have hdisj : H ⊆ (graphOf E)ᶜ := by
    rintro _ ⟨x,rfl⟩ hx
    exact not_eZero_everywhereFlip x ((hred x _).mpr hx)
  let F (z : X × X) : ℝ := min 1 (Metric.infDist z H)
  have hLip : LipschitzWith 1 F := (Metric.lipschitz_infDist_pt H).const_min _
  have hb (z : X × X) : 0 ≤ F z ∧ F z ≤ 1 :=
    ⟨le_min zero_le_one Metric.infDist_nonneg,min_le_left _ _⟩
  have heq (p' : CompactQuotaLaw μ μ) :
      (∫ z, F z ∂p'.measure) = 0 ↔ p'.measure H = 1 :=
    closed_allowance_zero_moment hH hN p'.val
  have hz (p' : CompactQuotaLaw μ μ) (hp' : (∫ z, F z ∂p'.measure) = 0) :
      p'.measure.real (graphOf E) = 0 := by
    have hn : p'.measure Hᶜ = 0 := (prob_compl_eq_zero_iff hH.measurableSet).mpr ((heq p').mp hp')
    have hg : graphOf E ⊆ Hᶜ := fun x hx hHx => hdisj hHx hx
    simp only [measureReal_def,measure_mono_null hg hn,ENNReal.toReal_zero]
  let pInf : CompactQuotaLaw μ μ :=
    tapeGraphCoupling p j hj.measurable everywhereFlip everywhereFlip_continuous.measurable hpresInf
  have hpInf : pInf.measure H = 1 := by
    change ((p : Measure Tape).map J) H = 1
    rw [Measure.map_apply hJ.measurable hH.measurableSet]
    have he : J ⁻¹' H = univ := eq_univ_of_forall fun x => mem_range_self x
    rw [he,measure_univ]
  let Jn (n : ℕ) (x : Tape) := (j x,j (prefixFlip n x))
  have hJn (n : ℕ) : Continuous (Jn n) := hj.prodMk (hj.comp (prefixFlip_continuous n))
  let P (n : ℕ) : CompactQuotaLaw μ μ :=
    tapeGraphCoupling p j hj.measurable (prefixFlip n) (prefixFlip_continuous n).measurable (hpres n)
  have hP (n : ℕ) : (P n).measure.real (graphOf E) = 1 := by
    change (((p : Measure Tape).map (Jn n)) (graphOf E)).toReal = 1
    rw [Measure.map_apply (hJn n).measurable hE]
    have he : Jn n ⁻¹' graphOf E = univ := eq_univ_of_forall fun x =>
      (hred x _).mp (eZero_prefixFlip n x)
    rw [he,measure_univ,ENNReal.toReal_one]
  have hlim : Tendsto (fun n => ∫ z, F z ∂(P n).measure) atTop (𝓝 0) := by
    have hI (n : ℕ) : (∫ z, F z ∂(P n).measure) = ∫ x, F (Jn n x) ∂(p : Measure Tape) := by
      change (∫ z, F z ∂(p : Measure Tape).map (Jn n)) = _
      exact integral_map (hJn n).measurable.aemeasurable hLip.continuous.measurable.aestronglyMeasurable
    have H := tendsto_integral_of_dominated_convergence (μ := (p : Measure Tape))
      (F := fun n x => F (Jn n x)) (fun _ => (1 : ℝ))
      (fun n => (hLip.continuous.comp (hJn n)).measurable.aestronglyMeasurable)
      (integrable_const 1)
      (fun n => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hb _).1]
        exact (hb _).2)
      (f := fun _ => (0 : ℝ))
      (Eventually.of_forall fun x => by
        have H₀ : Tendsto (fun n => Jn n x) atTop (𝓝 (J x)) :=
          tendsto_const_nhds.prodMk_nhds ((hj.tendsto _).comp (prefixFlip_tendsto_everywhereFlip x))
        have h0 : F (J x) = 0 := by
          change min 1 (Metric.infDist (J x) H) = 0
          rw [Metric.infDist_zero_of_mem (mem_range_self x),min_eq_right zero_le_one]
        rw [← h0]
        exact (hLip.continuous.tendsto (J x)).comp H₀)
    simpa only [hI,integral_zero] using H
  refine ⟨μ,F,hμ,hLip,hb,?_,?_⟩
  · have hh := (heq pInf).mpr hpInf
    refine ⟨⟨pInf,hh,hz pInf hh⟩,?_⟩
    rintro v ⟨p',hF,hv⟩
    rw [← hv,hz p' hF]
  · constructor
    · refine ⟨0,?_⟩
      simp only [singleton_momentPrice,Finsupp.zero_apply,zero_mul,add_zero]
      apply le_antisymm (csSup_le ⟨_,mem_range_self pInf⟩ (by
        rintro _ ⟨p',rfl⟩
        exact measureReal_le_one))
      have HB : BddAbove (range (fun p' : CompactQuotaLaw μ μ => p'.measure.real (graphOf E))) := by
        refine ⟨1,?_⟩
        rintro _ ⟨p',rfl⟩
        exact measureReal_le_one
      have H := le_csSup HB (mem_range_self (P 0))
      simpa only [hP] using H
    · rintro v ⟨m,rfl⟩
      simp only [singleton_momentPrice]
      let G (p' : CompactQuotaLaw μ μ) :=
        p'.measure.real (graphOf E) + m () * ∫ z, F z ∂p'.measure
      have hG : BddAbove (range G) := by
        refine ⟨1+|m ()|,?_⟩
        rintro _ ⟨p',rfl⟩
        have H : |∫ z, F z ∂p'.measure| ≤ 1 := by
          simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
            (norm_integral_le_of_norm_le_const (μ := p'.measure) (f := F)
              (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hb z).1]; exact (hb z).2))
        have H' : m () * (∫ z, F z ∂p'.measure) ≤ |m ()| := by
          exact (le_abs_self _).trans (by
            rw [abs_mul]
            exact (mul_le_mul_of_nonneg_left H (abs_nonneg _)).trans_eq (mul_one _))
        exact add_le_add measureReal_le_one H'
      have Hlim : Tendsto (fun n => G (P n)) atTop (𝓝 1) := by
        simpa only [G,hP,mul_zero,add_zero] using
          (tendsto_const_nhds (x := (1 : ℝ))).add (hlim.const_mul (m ()))
      exact le_of_tendsto' Hlim (fun n => le_csSup hG (mem_range_self (P n)))


/-- The nonsmooth half of the printed ordinary-prices criterion, using
only the existing checked HKL reduction and a one-Lipschitz zero test. -/
theorem nonsmooth_ordinary_moment_price_gap
    (E : Setoid X) (hE : MeasurableSet (graphOf E)) (hns : ¬ Smooth E) :
    ∃ (μ : ProbabilityMeasure X) (F : X × X → ℝ),
      NullSingletonClass (μ : Measure X) ∧ LipschitzWith 1 F ∧ (∀ z, 0 ≤ F z ∧ F z ≤ 1) ∧
      IsGreatest {v : ℝ | ∃ p : CompactQuotaLaw μ μ,
        (∫ z, F z ∂p.measure) = 0 ∧ p.measure.real (graphOf E) = v} 0 ∧
      IsLeast (oneZeroMomentOrdinaryValues μ (graphOf E) F) 1 := by
  rcases (hkl_dichotomy E hE.analyticSet hE.compl.analyticSet).1 with hs | ⟨j,hj,hred⟩
  · exact (hns hs).elim
  · exact ordinary_moment_price_gap_of_eZero_reduction E hE j hj.continuous hj.injective hred

/-- Converse of the ordinary-price assertion (5) in VII 13.3.1.
Even on the restricted family of identical marginals and a single
nonnegative bounded one-Lipschitz zero moment, universal exactness
forces smoothness. -/
theorem smooth_of_exact_ordinary_prices_for_one_lipschitz_zero_moment
    (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (hexact : ∀ (μ : ProbabilityMeasure X) (F : X × X → ℝ),
      LipschitzWith 1 F → (∀ z, 0 ≤ F z ∧ F z ≤ 1) →
      (∃ p : CompactQuotaLaw μ μ, (∫ z, F z ∂p.measure) = 0) →
      sSup {v : ℝ | ∃ p : CompactQuotaLaw μ μ,
        (∫ z, F z ∂p.measure) = 0 ∧ p.measure.real (graphOf E) = v} =
      sInf (oneZeroMomentOrdinaryValues μ (graphOf E) F)) : Smooth E := by
  by_contra h
  obtain ⟨μ,F,_,hL,hB,hP,hD⟩ := nonsmooth_ordinary_moment_price_gap E hE h
  have hf : ∃ p : CompactQuotaLaw μ μ, (∫ z, F z ∂p.measure) = 0 := by
    obtain ⟨p,hp,_⟩ := hP.1
    exact ⟨p,hp⟩
  have H := hexact μ F hL hB hf
  rw [hP.csSup_eq,hD.csInf_eq] at H
  exact zero_ne_one H

end OrdinaryGap

end InvariantsUniversality.Transport.E0Converse

