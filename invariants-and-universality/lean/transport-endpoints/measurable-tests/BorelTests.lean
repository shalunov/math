module

public import E0CompactConverse
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Data.Nat.Pairing

public section

open scoped Classical Topology BigOperators ENNReal
open Set Filter MeasureTheory Metric Function Topology
open InvariantsUniversality.Transport.Quotas InvariantsUniversality.Transport.SmoothAgreement
open InvariantsUniversality.HKLColoring

namespace InvariantsUniversality.Transport.BorelTests

/-- The positive bounded-Borel attainment assertion for a countable
space. Work in the discrete Polish presentation of the same sigma-field,
in which every pair test is continuous, not just the relation. -/
theorem countable_space_borel_moment_agreement_attains
    {X I : Type*} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (E : Setoid X) (μ ν : ProbabilityMeasure X) (f : I → X × X → ℝ) (M c : I → ℝ)
    (hM : ∀ i z, |f i z| ≤ M i)
    (hf : ∃ q : CompactQuotaLaw μ ν, ∀ i, (∫ z, f i z ∂q.measure) = c i) :
    ∃ q : CompactQuotaLaw μ ν, (∀ i, (∫ z, f i z ∂q.measure) = c i) ∧
      ∀ r : CompactQuotaLaw μ ν, (∀ i, (∫ z, f i z ∂r.measure) = c i) →
        r.measure.real (graphOf E) ≤ q.measure.real (graphOf E) := by
  obtain ⟨e,hei⟩ := Countable.exists_injective_nat X
  let : TopologicalSpace X := TopologicalSpace.induced e inferInstance
  have he : IsEmbedding e := ⟨⟨rfl⟩,hei⟩
  let : DiscreteTopology X := he.discreteTopology
  let : PolishSpace X := (show IsClosedEmbedding e from ⟨he,isClosed_discrete _⟩).polishSpace
  let : BorelSpace X := ⟨by
    rw [borel_eq_top_of_discrete]
    apply le_antisymm le_top
    exact fun s _ => (Set.to_countable s).measurableSet⟩
  have hQ : IsClosed (graphOf E) := isClosed_discrete _
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric _
  let : CompactSpace (CompactQuotaLaw μ ν) :=
    isCompact_iff_compactSpace.mp (isCompact_probabilityCouplings_polish μ ν)
  have lsc : UpperSemicontinuous
      (fun p : CompactQuotaLaw μ ν => p.measure.real (graphOf E)) :=
    (probability_closed_mass_usc _ hQ).comp continuous_subtype_val
  let V : Set (CompactQuotaLaw μ ν) := {q | ∀ i, (∫ z, f i z ∂q.measure) = c i}
  have hV : IsClosed V := by
    have heq : V = ⋂ i, {q : CompactQuotaLaw μ ν | (∫ z, f i z ∂q.measure) = c i} := by
      ext q
      simp [V]
    rw [heq]
    apply isClosed_iInter
    intro i
    let F := BoundedContinuousFunction.ofNormedAddCommGroup (f i) continuous_of_discreteTopology (M i)
      (fun z => by simpa only [Real.norm_eq_abs] using hM i z)
    exact isClosed_eq ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp
      continuous_subtype_val) continuous_const
  have hC : IsCompact V := hV.isCompact
  obtain ⟨q,hq,hQ⟩ := UpperSemicontinuousOn.exists_isMaxOn hf hC (lsc.upperSemicontinuousOn V)
  exact ⟨q,hq,fun r hr => hQ hr⟩

/-- If the relation has one co-countable class, every coupling of
atomless marginals has agreement one; no constraint regularity is needed. -/
theorem diffuse_cocountable_class_score_one {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (E : Setoid X) (x : X)
    (hc : ({z : X | E x z}ᶜ : Set X).Countable) (μ ν : ProbabilityMeasure X)
    [NullSingletonClass (μ : Measure X)] [NullSingletonClass (ν : Measure X)]
    (q : CompactQuotaLaw μ ν) : q.measure.real (graphOf E) = 1 := by
  have he₁ := congrArg (fun p : ProbabilityMeasure X => (p : Measure X)) q.property.1
  have he₂ := congrArg (fun p : ProbabilityMeasure X => (p : Measure X)) q.property.2
  change q.measure.map Prod.fst = (μ : Measure X) at he₁
  change q.measure.map Prod.snd = (ν : Measure X) at he₂
  let D : Set X := {z | E x z}ᶜ
  have hm₁ : q.measure (Prod.fst ⁻¹' D) = 0 := by
    rw [← Measure.map_apply measurable_fst hc.measurableSet,he₁]
    exact hc.measure_zero _
  have hm₂ : q.measure (Prod.snd ⁻¹' D) = 0 := by
    rw [← Measure.map_apply measurable_snd hc.measurableSet,he₂]
    exact hc.measure_zero _
  have hd : (graphOf E)ᶜ ⊆ (Prod.fst ⁻¹' D) ∪ (Prod.snd ⁻¹' D) := by
    rintro ⟨a,b⟩ h
    by_contra h'
    have h1 : E x a := not_not.mp (fun ha => h' (Or.inl ha))
    have h2 : E x b := not_not.mp (fun hb => h' (Or.inr hb))
    exact h (E.trans (E.symm h1) h2)
  have hz : q.measure (graphOf E)ᶜ = 0 :=
    measure_mono_null hd (measure_union_null hm₁ hm₂)
  have hu : q.measure (graphOf E) = 1 := by
    apply le_antisymm (prob_le_one)
    simpa only [hz,add_zero,union_compl_self,measure_univ] using
      (measure_union_le (μ := q.measure) (graphOf E) (graphOf E)ᶜ)
  rw [measureReal_def,hu,ENNReal.toReal_one]

/-- Unrestricted positive branch: if every pair is equivalent, there is
nothing to optimize, regardless of the measurable constraints. -/
theorem universal_relation_any_feasible_attains {X : Type*} [MeasurableSpace X]
    (E : Setoid X) (hE : ∀ x y, E x y) (μ ν : ProbabilityMeasure X)
    (A : CompactQuotaLaw μ ν → Prop) (h : ∃ q, A q) :
    ∃ q, A q ∧ ∀ r, A r → r.measure.real (graphOf E) ≤ q.measure.real (graphOf E) := by
  obtain ⟨q,hq⟩ := h
  have he : graphOf E = univ := eq_univ_of_forall fun z => hE z.1 z.2
  exact ⟨q,hq,fun r _ => by simp only [he,probReal_univ,le_rfl]⟩

section Relay

variable {X : Type*} [MeasurableSpace X]

/-- The prescribed identical budget of the reservoir argument. -/
noncomputable def halfMixture (η ρ : ProbabilityMeasure X) : ProbabilityMeasure X := by
  refine ⟨(2 : ℝ≥0∞)⁻¹ • ((η : Measure X) + (ρ : Measure X)),⟨?_⟩⟩
  rw [Measure.smul_apply,Measure.add_apply,measure_univ,measure_univ,smul_eq_mul]
  rw [show (1 : ℝ≥0∞)+1 = 2 from one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private def diag (x : X) : X × X := (x,x)

private theorem measurable_diag : Measurable (diag : X → X × X) :=
  measurable_id.prodMk measurable_id

private theorem map_diag_fst (ρ : Measure X) :
    (ρ.map diag).map Prod.fst = ρ := by
  rw [Measure.map_map measurable_fst measurable_diag]
  exact Measure.map_id

private theorem map_diag_snd (ρ : Measure X) :
    (ρ.map diag).map Prod.snd = ρ := by
  rw [Measure.map_map measurable_snd measurable_diag]
  exact Measure.map_id

/-- Keep the good part of a self-coupling. Its removed input and
output are repaired through an independent reservoir, and the
remaining reservoir is put on its diagonal. -/
noncomputable def reservoirMeasure (ρ : ProbabilityMeasure X)
    (s : Measure (X × X)) (G : Set (X × X)) : Measure (X × X) :=
  let bad := s.restrict Gᶜ
  let δ := bad univ
  (2 : ℝ≥0∞)⁻¹ • (s.restrict G + (bad.map Prod.fst).prod (ρ : Measure X) +
    (ρ : Measure X).prod (bad.map Prod.snd) + (1 - δ) • (ρ : Measure X).map diag)

private theorem reservoirMeasure_marginals (η ρ : ProbabilityMeasure X)
    (q : CompactQuotaLaw η η) (G : Set (X × X)) (hG : MeasurableSet G) :
    (reservoirMeasure ρ q.measure G).map Prod.fst = (halfMixture η ρ : Measure X) ∧
    (reservoirMeasure ρ q.measure G).map Prod.snd = (halfMixture η ρ : Measure X) := by
  let bad := q.measure.restrict Gᶜ
  let δ := bad univ
  have hδ : δ ≤ 1 := by
    rw [show δ = q.measure Gᶜ by simp [δ,bad]]
    exact prob_le_one
  have hgood := Measure.restrict_add_restrict_compl (μ := q.measure) hG
  have hdF : (bad.map Prod.fst) univ = δ := by
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ]
  have hdS : (bad.map Prod.snd) univ = δ := by
    rw [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ]
  have hF := congrArg (fun p : ProbabilityMeasure X => (p : Measure X)) q.property.1
  have hS := congrArg (fun p : ProbabilityMeasure X => (p : Measure X)) q.property.2
  change q.measure.map Prod.fst = (η : Measure X) at hF
  change q.measure.map Prod.snd = (η : Measure X) at hS
  have Hf : (q.measure.restrict G).map Prod.fst + bad.map Prod.fst = (η : Measure X) := by
    rw [← Measure.map_add _ _ measurable_fst,hgood,hF]
  have Hs : (q.measure.restrict G).map Prod.snd + bad.map Prod.snd = (η : Measure X) := by
    rw [← Measure.map_add _ _ measurable_snd,hgood,hS]
  have hr : δ • (ρ : Measure X) + (1-δ) • (ρ : Measure X) = ρ := by
    rw [← add_smul,add_tsub_cancel_of_le hδ,one_smul]
  constructor
  · change ((2 : ℝ≥0∞)⁻¹ • (q.measure.restrict G +
      (bad.map Prod.fst).prod (ρ : Measure X) + (ρ : Measure X).prod (bad.map Prod.snd) +
      (1-δ) • (ρ : Measure X).map diag)).map Prod.fst = _
    rw [Measure.map_smul _ measurable_fst.aemeasurable]
    simp only [Measure.map_add _ _ measurable_fst,Measure.map_smul _ measurable_fst.aemeasurable,
      Measure.map_fst_prod,measure_univ,one_smul,hdS,map_diag_fst]
    congr 1
    calc
      _ = ((q.measure.restrict G).map Prod.fst + bad.map Prod.fst) +
          (δ • (ρ : Measure X) + (1-δ) • (ρ : Measure X)) := by abel
      _ = _ := by rw [Hf,hr]
  · change ((2 : ℝ≥0∞)⁻¹ • (q.measure.restrict G +
      (bad.map Prod.fst).prod (ρ : Measure X) + (ρ : Measure X).prod (bad.map Prod.snd) +
      (1-δ) • (ρ : Measure X).map diag)).map Prod.snd = _
    rw [Measure.map_smul _ measurable_snd.aemeasurable]
    simp only [Measure.map_add _ _ measurable_snd,Measure.map_smul _ measurable_snd.aemeasurable,
      Measure.map_snd_prod,measure_univ,one_smul,hdF,map_diag_snd]
    congr 1
    calc
      _ = ((q.measure.restrict G).map Prod.snd + bad.map Prod.snd) +
          (δ • (ρ : Measure X) + (1-δ) • (ρ : Measure X)) := by abel
      _ = _ := by rw [Hs,hr]

/-- The four-piece reservoir construction is an actual coupling of
the same probability law on both coordinates. -/
noncomputable def reservoirCoupling (η ρ : ProbabilityMeasure X)
    (q : CompactQuotaLaw η η) (G : Set (X × X)) (hG : MeasurableSet G) :
    CompactQuotaLaw (halfMixture η ρ) (halfMixture η ρ) := by
  have hm := reservoirMeasure_marginals η ρ q G hG
  have hu : reservoirMeasure ρ q.measure G univ = 1 := by
    rw [← show Prod.fst ⁻¹' (univ : Set X) = univ from preimage_univ,
      ← Measure.map_apply measurable_fst MeasurableSet.univ,hm.1,measure_univ]
  exact ⟨⟨reservoirMeasure ρ q.measure G,⟨hu⟩⟩,Subtype.ext hm.1,Subtype.ext hm.2⟩

end Relay

section Allowance

variable {X : Type*} [MeasurableSpace X]

private theorem marginal_left_real {μ ν : ProbabilityMeasure X} (q : CompactQuotaLaw μ ν)
    {B : Set X} (hB : MeasurableSet B) : q.measure.real (Prod.fst ⁻¹' B) = (μ : Measure X).real B := by
  have h := congrArg (fun m : ProbabilityMeasure X => (m : Measure X)) q.property.1
  change q.measure.map Prod.fst = (μ : Measure X) at h
  rw [measureReal_def,← Measure.map_apply measurable_fst hB,h,measureReal_def]

private theorem marginal_right_real {μ ν : ProbabilityMeasure X} (q : CompactQuotaLaw μ ν)
    {B : Set X} (hB : MeasurableSet B) : q.measure.real (Prod.snd ⁻¹' B) = (ν : Measure X).real B := by
  have h := congrArg (fun m : ProbabilityMeasure X => (m : Measure X)) q.property.2
  change q.measure.map Prod.snd = (ν : Measure X) at h
  rw [measureReal_def,← Measure.map_apply measurable_snd hB,h,measureReal_def]

private theorem mass_one_ae {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    {B : Set Y} (hB : MeasurableSet B) (h : μ B = 1) : ∀ᵐ x ∂μ, x ∈ B :=
  ae_iff.mpr ((prob_compl_eq_zero_iff hB).mpr h)

private theorem coupling_carrier {μ ν : ProbabilityMeasure X} (q : CompactQuotaLaw μ ν)
    {B C : Set X} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hμ : (μ : Measure X) B = 1) (hν : (ν : Measure X) C = 1) :
    q.measure (B ×ˢ C)ᶜ = 0 := by
  have h1 := congrArg (fun m : ProbabilityMeasure X => (m : Measure X)) q.property.1
  have h2 := congrArg (fun m : ProbabilityMeasure X => (m : Measure X)) q.property.2
  change q.measure.map Prod.fst = (μ : Measure X) at h1
  change q.measure.map Prod.snd = (ν : Measure X) at h2
  have hl : q.measure (Prod.fst ⁻¹' Bᶜ) = 0 := by
    rw [← Measure.map_apply measurable_fst hB.compl,h1]
    exact (prob_compl_eq_zero_iff hB).mpr hμ
  have hr : q.measure (Prod.snd ⁻¹' Cᶜ) = 0 := by
    rw [← Measure.map_apply measurable_snd hC.compl,h2]
    exact (prob_compl_eq_zero_iff hC).mpr hν
  exact measure_mono_null (fun z hz => by
    change ¬ (z.1 ∈ B ∧ z.2 ∈ C) at hz
    exact not_and_or.mp hz) (measure_union_null hl hr)

/-- Exact reservoir feasibility for any Borel open-allowance candidate
containing the retained good pairs and all pairs incident to the reservoir. -/
theorem reservoir_coupling_allowed (η ρ : ProbabilityMeasure X)
    (q : CompactQuotaLaw η η) {G O : Set (X × X)}
    (hG : MeasurableSet G) (hO : MeasurableSet O) (hGO : G ⊆ O)
    (C : Set X) (hC : MeasurableSet C) (hρ : (ρ : Measure X) C = 1)
    (h₁ : Prod.fst ⁻¹' C ⊆ O) (h₂ : Prod.snd ⁻¹' C ⊆ O) :
    (reservoirCoupling η ρ q G hG).measure O = 1 := by
  let bad := q.measure.restrict Gᶜ
  let δ := bad univ
  let α := bad.map Prod.fst
  let β := bad.map Prod.snd
  have hρc := (prob_compl_eq_zero_iff hC).mpr hρ
  have hg : q.measure.restrict G Oᶜ = 0 := by
    rw [Measure.restrict_apply hO.compl,show Oᶜ ∩ G = ∅ from
      eq_empty_iff_forall_notMem.mpr fun _ h => h.1 (hGO h.2),measure_empty]
  have hl : (α.prod (ρ : Measure X)) Oᶜ = 0 := by
    refine measure_mono_null (compl_subset_compl.mpr h₂) ?_
    rw [← univ_prod]
    exact Measure.measure_prod_compl_eq_zero (by simp) hρc
  have hr : ((ρ : Measure X).prod β) Oᶜ = 0 := by
    refine measure_mono_null (compl_subset_compl.mpr h₁) ?_
    rw [← prod_univ]
    exact Measure.measure_prod_compl_eq_zero hρc (by simp)
  have hd : ((ρ : Measure X).map diag) Oᶜ = 0 := by
    rw [Measure.map_apply measurable_diag hO.compl]
    exact measure_mono_null (fun x hx hc => hx (h₁ hc)) hρc
  apply (prob_compl_eq_zero_iff hO).mp
  change ((2 : ℝ≥0∞)⁻¹ • (q.measure.restrict G + α.prod (ρ : Measure X) +
    (ρ : Measure X).prod β + (1-δ) • (ρ : Measure X).map diag)) Oᶜ = 0
  simp only [Measure.smul_apply,Measure.add_apply,hg,hl,hr,hd,smul_eq_mul,mul_zero,add_zero]

/-- Approximating agreement: the remaining reservoir is diagonal;
when the retained part is an agreement event, it contributes its
full mass as well. The parameter is the actual discarded probability. -/
theorem reservoir_coupling_agreement_lower (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (η ρ : ProbabilityMeasure X) (q : CompactQuotaLaw η η) {G : Set (X × X)}
    (hG : MeasurableSet G) :
    let r := reservoirCoupling η ρ q G hG
    let δ := q.measure.real Gᶜ
    (1-δ)/2 ≤ r.measure.real (graphOf E) ∧
    (G ⊆ graphOf E → 1-δ ≤ r.measure.real (graphOf E)) := by
  let r := reservoirCoupling η ρ q G hG
  let bad := q.measure.restrict Gᶜ
  let δ := bad univ
  let α := bad.map Prod.fst
  let β := bad.map Prod.snd
  have hδdef : δ = q.measure Gᶜ := by simp [δ,bad]
  have hδ : δ ≤ 1 := hδdef ▸ prob_le_one
  have hd : ((ρ : Measure X).map diag) (graphOf E) = 1 := by
    rw [Measure.map_apply measurable_diag hE,show diag ⁻¹' graphOf E = univ from
      eq_univ_of_forall fun x => E.refl x,measure_univ]
  have hm : r.measure (graphOf E) = (2 : ℝ≥0∞)⁻¹ *
      (q.measure.restrict G (graphOf E) + (α.prod (ρ : Measure X)) (graphOf E) +
        ((ρ : Measure X).prod β) (graphOf E) + (1-δ)) := by
    change ((2 : ℝ≥0∞)⁻¹ • (q.measure.restrict G + α.prod (ρ : Measure X) +
      (ρ : Measure X).prod β + (1-δ) • (ρ : Measure X).map diag)) (graphOf E) = _
    simp only [Measure.smul_apply,smul_eq_mul,Measure.add_apply,hd,mul_one]
  have hk : ((2 : ℝ≥0∞)⁻¹ * (1-δ)).toReal = (1-q.measure.real Gᶜ)/2 := by
    rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_sub_of_le hδ ENNReal.one_ne_top,
      hδdef,← measureReal_def,ENNReal.toReal_one,ENNReal.toReal_ofNat,div_eq_mul_inv,mul_comm]
  constructor
  · rw [← hk,measureReal_def]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [hm]
    gcongr
    exact le_add_left le_rfl
  · intro hsub
    have hg : q.measure.restrict G (graphOf E) = 1-δ := by
      rw [Measure.restrict_apply hE,inter_eq_right.mpr hsub, hδdef]
      have he := measure_compl (μ := q.measure) hG.compl (measure_ne_top _ _)
      rw [compl_compl,measure_univ] at he
      exact he
    have hle : (2 : ℝ≥0∞)⁻¹ * ((1-δ)+(1-δ)) ≤ r.measure (graphOf E) := by
      rw [hm,hg]
      gcongr
      exact le_self_add.trans le_self_add
    have hr := ENNReal.toReal_mono (measure_ne_top r.measure _) hle
    rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
      ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_sub_of_le hδ ENNReal.one_ne_top,ENNReal.toReal_one,hδdef,← measureReal_def,
      ← measureReal_def] at hr
    linarith

end Allowance

section Obstruction

variable {X : Type*} [MeasurableSpace X]

private theorem halfMixture_mass (η ρ : ProbabilityMeasure X) {B : Set X}
    (hη : (η : Measure X) B = 1) (hρ : (ρ : Measure X) B = 0) :
    (halfMixture η ρ : Measure X).real B = 1/2 := by
  change ((2 : ℝ≥0∞)⁻¹ • ((η : Measure X) + (ρ : Measure X))).real B = _
  rw [measureReal_def,Measure.smul_apply,smul_eq_mul,Measure.add_apply,hη,hρ,add_zero,mul_one,
    ENNReal.toReal_inv,ENNReal.toReal_ofNat]
  norm_num

private theorem support_halves (η ρ : ProbabilityMeasure X) {B R : Set X}
    (hB : MeasurableSet B) (hR : MeasurableSet R)
    (hη : (η : Measure X) B = 1) (hρ : (ρ : Measure X) R = 1) (hD : Disjoint B R) :
    (halfMixture η ρ : Measure X).real B = 1/2 ∧
    (halfMixture η ρ : Measure X).real R = 1/2 ∧
    (halfMixture η ρ : Measure X) (B ∪ R) = 1 := by
  have hm₁ : (ρ : Measure X) B = 0 :=
    measure_mono_null (disjoint_left.mp hD) ((prob_compl_eq_zero_iff hR).mpr hρ)
  have hm₂ : (η : Measure X) R = 0 :=
    measure_mono_null (disjoint_left.mp hD.symm) ((prob_compl_eq_zero_iff hB).mpr hη)
  have hb : (η : Measure X) (B ∪ R) = 1 :=
    le_antisymm prob_le_one (hη ▸ measure_mono subset_union_left)
  have hr : (ρ : Measure X) (B ∪ R) = 1 :=
    le_antisymm prob_le_one (hρ ▸ measure_mono subset_union_right)
  refine ⟨halfMixture_mass η ρ hη hm₁,?_,?_⟩
  · have H := halfMixture_mass ρ η hρ hm₂
    simpa only [halfMixture,add_comm] using H
  · change ((2 : ℝ≥0∞)⁻¹ • ((η : Measure X) + (ρ : Measure X))) (B ∪ R) = _
    rw [Measure.smul_apply,smul_eq_mul,Measure.add_apply,hb,hr,one_add_one_eq_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private theorem row_split {μ ν : ProbabilityMeasure X} (q : CompactQuotaLaw μ ν)
    {A B R : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hR : MeasurableSet R)
    (hD : Disjoint B R) (hν : (ν : Measure X) (B ∪ R) = 1) :
    q.measure.real (A ×ˢ B) + q.measure.real (A ×ˢ R) = (μ : Measure X).real A := by
  have hS := congrArg (fun p : ProbabilityMeasure X => (p : Measure X)) q.property.2
  change q.measure.map Prod.snd = (ν : Measure X) at hS
  have hUnion : q.measure (Prod.snd ⁻¹' (B ∪ R)) = 1 := by
    rw [← Measure.map_apply measurable_snd (hB.union hR),hS,hν]
  have he : (A ×ˢ B) ∪ (A ×ˢ R) =ᵐ[q.measure] Prod.fst ⁻¹' A := by
    filter_upwards [mass_one_ae q.measure (measurable_snd (hB.union hR)) hUnion] with z hz
    simp only [eq_iff_iff,mem_union,mem_prod,mem_preimage]
    exact ⟨fun h => h.elim And.left And.left,fun h => hz.elim (fun hb => Or.inl ⟨h,hb⟩) (fun hr => Or.inr ⟨h,hr⟩)⟩
  have HD : Disjoint (A ×ˢ B) (A ×ˢ R) :=
    disjoint_left.mpr fun _ hz hw => disjoint_left.mp hD hz.2 hw.2
  have hm := congrArg ENNReal.toReal (measure_congr he)
  change q.measure.real ((A ×ˢ B) ∪ (A ×ˢ R)) = q.measure.real (Prod.fst ⁻¹' A) at hm
  rw [measureReal_union HD (hA.prod hR),marginal_left_real q hA] at hm
  exact hm

private theorem col_split {μ ν : ProbabilityMeasure X} (q : CompactQuotaLaw μ ν)
    {A B R : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hR : MeasurableSet R)
    (hD : Disjoint B R) (hμ : (μ : Measure X) (B ∪ R) = 1) :
    q.measure.real (B ×ˢ A) + q.measure.real (R ×ˢ A) = (ν : Measure X).real A := by
  have hF := congrArg (fun p : ProbabilityMeasure X => (p : Measure X)) q.property.1
  change q.measure.map Prod.fst = (μ : Measure X) at hF
  have hUnion : q.measure (Prod.fst ⁻¹' (B ∪ R)) = 1 := by
    rw [← Measure.map_apply measurable_fst (hB.union hR),hF,hμ]
  have he : (B ×ˢ A) ∪ (R ×ˢ A) =ᵐ[q.measure] Prod.snd ⁻¹' A := by
    filter_upwards [mass_one_ae q.measure (measurable_fst (hB.union hR)) hUnion] with z hz
    simp only [eq_iff_iff,mem_union,mem_prod,mem_preimage]
    exact ⟨fun h => h.elim And.right And.right,fun h => hz.elim (fun hb => Or.inl ⟨hb,h⟩) (fun hr => Or.inr ⟨hr,h⟩)⟩
  have HD : Disjoint (B ×ˢ A) (R ×ˢ A) :=
    disjoint_left.mpr fun _ hz hw => disjoint_left.mp hD hz.1 hw.1
  have hm := congrArg ENNReal.toReal (measure_congr he)
  change q.measure.real ((B ×ˢ A) ∪ (R ×ˢ A)) = q.measure.real (Prod.snd ⁻¹' A) at hm
  rw [measureReal_union HD (hR.prod hA),marginal_right_real q hA] at hm
  exact hm

/-- Equal budgets forbid a strictly increasing carrier from retaining
its full half-mass without sending mass to the reservoir. -/
theorem reservoir_crossing_pos (η ρ : ProbabilityMeasure X) {B R : Set X}
    {O : Set (X × X)} (hB : MeasurableSet B) (hR : MeasurableSet R) (hO : MeasurableSet O)
    (hη : (η : Measure X) B = 1) (hρ : (ρ : Measure X) R = 1) (hD : Disjoint B R)
    (f : ℕ → X → ℝ) (hf : ∀ n, Measurable (f n)) (M : ℕ → ℝ) (hM : ∀ n x, |f n x| ≤ M n)
    (hstep : ∀ z ∈ O ∩ (B ×ˢ B),
      (∀ n, f n z.1 ≤ f n z.2) ∧ (∃ n, f n z.1 < f n z.2))
    (q : CompactQuotaLaw (halfMixture η ρ) (halfMixture η ρ)) (hq : q.measure O = 1) :
    0 < q.measure.real (B ×ˢ R) := by
  obtain ⟨hhalfB,_,hV⟩ := support_halves η ρ hB hR hη hρ hD
  have hrow := row_split q hB hB hR hD hV
  have hcol := col_split q hB hB hR hD hV
  by_contra hn
  have hz : q.measure.real (B ×ˢ R) = 0 := le_antisymm (le_of_not_gt hn) measureReal_nonneg
  have hz' : q.measure.real (R ×ˢ B) = 0 := by linarith
  have hz₀ : q.measure (B ×ˢ R) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz
  have hz₁ : q.measure (R ×ˢ B) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz'
  have hmpos : q.measure (B ×ˢ B) ≠ 0 := by
    intro H
    have HH : q.measure.real (B ×ˢ B) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr H
    linarith
  have hc := coupling_carrier q (hB.union hR) (hB.union hR) hV hV
  have hU : ∀ᵐ z ∂q.measure, z ∈ (B ×ˢ B) ∪ (R ×ˢ R) := by
    have hCar : ∀ᵐ z ∂q.measure, z ∈ (B ∪ R) ×ˢ (B ∪ R) := ae_iff.mpr hc
    have hAe₀ : ∀ᵐ z ∂q.measure, z ∉ B ×ˢ R := by
      rw [ae_iff]
      rwa [show {z : X × X | ¬ z ∉ B ×ˢ R} = B ×ˢ R from by ext z; simp]
    have hAe₁ : ∀ᵐ z ∂q.measure, z ∉ R ×ˢ B := by
      rw [ae_iff]
      rwa [show {z : X × X | ¬ z ∉ R ×ˢ B} = R ×ˢ B from by ext z; simp]
    filter_upwards [hCar,hAe₀,hAe₁] with z hzA hzB hzC
    rcases hzA.1 with h | h <;> rcases hzA.2 with hh | hh
    · exact Or.inl ⟨h,hh⟩
    · exact (hzB ⟨h,hh⟩).elim
    · exact (hzC ⟨h,hh⟩).elim
    · exact Or.inr ⟨h,hh⟩
  have hOae := mass_one_ae q.measure hO hq
  let g (n : ℕ) := B.indicator (f n)
  have hg (n : ℕ) : Measurable (g n) := (hf n).indicator hB
  have hI (n : ℕ) (π : X × X → X) (hπ : Measurable π) : Integrable (g n ∘ π) q.measure :=
    Integrable.of_bound ((hg n).comp hπ).aestronglyMeasurable (M n)
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        by_cases h : π z ∈ B
        · simpa only [g,Function.comp_apply,indicator_of_mem h] using hM n (π z)
        · simpa only [g,Function.comp_apply,indicator_of_notMem h,abs_zero] using
            (abs_nonneg (f n (π z))).trans (hM n (π z)))
  have hmono (n : ℕ) : 0 ≤ᵐ[q.measure] (fun z => g n z.2 - g n z.1) := by
    filter_upwards [hU,hOae] with z hz hzo
    rcases hz with hbb | hrr
    · have H := (hstep z ⟨hzo,hbb⟩).1 n
      simpa only [Pi.zero_apply,g,indicator_of_mem hbb.1,indicator_of_mem hbb.2] using sub_nonneg.mpr H
    · have H₁ : z.1 ∉ B := fun H => disjoint_left.mp hD H hrr.1
      have H₂ : z.2 ∉ B := fun H => disjoint_left.mp hD H hrr.2
      simp only [Pi.zero_apply,g,indicator_of_notMem H₁,indicator_of_notMem H₂,sub_self,le_rfl]
  have heq (n : ℕ) : ∀ᵐ z ∂q.measure, g n z.2 - g n z.1 = 0 := by
    have hF := congrArg (fun p : ProbabilityMeasure X => (p : Measure X)) q.property.1
    have hS := congrArg (fun p : ProbabilityMeasure X => (p : Measure X)) q.property.2
    change q.measure.map Prod.fst = (halfMixture η ρ : Measure X) at hF
    change q.measure.map Prod.snd = (halfMixture η ρ : Measure X) at hS
    have H₂ := integral_map (μ := q.measure) measurable_snd.aemeasurable (hg n).aestronglyMeasurable
    have H₁ := integral_map (μ := q.measure) measurable_fst.aemeasurable (hg n).aestronglyMeasurable
    rw [hF] at H₁
    rw [hS] at H₂
    apply (integral_eq_zero_iff_of_nonneg_ae (hmono n)
      ((hI n Prod.snd measurable_snd).sub (hI n Prod.fst measurable_fst))).mp
    change (∫ z, (g n ∘ Prod.snd) z - (g n ∘ Prod.fst) z ∂q.measure) = 0
    rw [integral_sub (hI n Prod.snd measurable_snd) (hI n Prod.fst measurable_fst)]
    change (∫ z, g n z.2 ∂q.measure) - (∫ z, g n z.1 ∂q.measure) = 0
    rw [← H₂,← H₁,sub_self]
  have hAll := ae_all_iff.mpr heq
  have hout : ∀ᵐ z ∂q.measure, z ∉ B ×ˢ B := by
    filter_upwards [hAll,hOae] with z hz hzo hbb
    obtain ⟨n,hn⟩ := (hstep z ⟨hzo,hbb⟩).2
    have H := hz n
    simp only [g,indicator_of_mem hbb.1,indicator_of_mem hbb.2,sub_eq_zero] at H
    exact (ne_of_gt hn) H
  apply hmpos
  rw [ae_iff] at hout
  rwa [show {z : X × X | ¬ z ∉ B ×ˢ B} = B ×ˢ B from by ext z; simp] at hout

end Obstruction

section Score

variable {X : Type*} [MeasurableSpace X]

/-- The exact agreement upper bound in the one-class-carrier case:
both crossing strips are lost and have equal mass. -/
theorem reservoir_two_crossing_strips_upper
    (E : Setoid X) (η ρ : ProbabilityMeasure X) {B R : Set X}
    (hB : MeasurableSet B) (hR : MeasurableSet R)
    (hη : (η : Measure X) B = 1) (hρ : (ρ : Measure X) R = 1) (hD : Disjoint B R)
    (hsep : ∀ x ∈ B, ∀ y ∈ R, ¬ E x y)
    (q : CompactQuotaLaw (halfMixture η ρ) (halfMixture η ρ)) :
    q.measure.real (graphOf E) ≤ 1-2*q.measure.real (B ×ˢ R) := by
  obtain ⟨hhalf,_,hV⟩ := support_halves η ρ hB hR hη hρ hD
  have hr := row_split q hB hB hR hD hV
  have hc := col_split q hB hB hR hD hV
  have he : q.measure.real (R ×ˢ B) = q.measure.real (B ×ˢ R) := by linarith
  let S := (B ×ˢ R) ∪ (R ×ˢ B)
  have hS : MeasurableSet S := (hB.prod hR).union (hR.prod hB)
  have hdis : Disjoint (B ×ˢ R) (R ×ˢ B) :=
    disjoint_left.mpr fun _ h₁ h₂ => disjoint_left.mp hD h₁.1 h₂.1
  have hSm : q.measure.real S = 2*q.measure.real (B ×ˢ R) := by
    rw [measureReal_union hdis (hR.prod hB),he]
    ring
  have hg : graphOf E ⊆ Sᶜ := by
    rintro ⟨a,b⟩ h hw
    rcases hw with hbr | hrb
    · exact hsep a hbr.1 b hbr.2 h
    · exact hsep b hrb.2 a hrb.1 (E.symm h)
  exact (measureReal_mono hg (measure_ne_top _ _)).trans_eq
    (by rw [probReal_compl_eq_one_sub hS,hSm])

/-- If the main carrier is transverse, no supported pair entirely
within it can agree, and each crossing also fails. Only the remaining
reservoir block can contribute to the objective. -/
theorem reservoir_transversal_upper
    (E : Setoid X) (η ρ : ProbabilityMeasure X) {B R : Set X} {O : Set (X × X)}
    (hB : MeasurableSet B) (hR : MeasurableSet R) (hO : MeasurableSet O)
    (hη : (η : Measure X) B = 1) (hρ : (ρ : Measure X) R = 1) (hD : Disjoint B R)
    (hsep : ∀ x ∈ B, ∀ y ∈ R, ¬ E x y)
    (htr : ∀ x ∈ B, ∀ y ∈ B, E x y → x = y)
    (hstrict : ∀ x ∈ B, (x,x) ∉ O)
    (q : CompactQuotaLaw (halfMixture η ρ) (halfMixture η ρ)) (hq : q.measure O = 1) :
    q.measure.real (graphOf E) ≤ 1/2-q.measure.real (B ×ˢ R) := by
  obtain ⟨_,hhalf,hV⟩ := support_halves η ρ hB hR hη hρ hD
  have hc := col_split q hR hB hR hD hV
  have hCar : ∀ᵐ z ∂q.measure, z ∈ (B ∪ R) ×ˢ (B ∪ R) :=
    ae_iff.mpr (coupling_carrier q (hB.union hR) (hB.union hR) hV hV)
  have hOae := mass_one_ae q.measure hO hq
  have hg : graphOf E =ᵐ[q.measure] graphOf E ∩ (R ×ˢ R) := by
    filter_upwards [hCar,hOae] with z hz ho
    apply propext
    refine ⟨fun he => ⟨he,?_⟩,And.left⟩
    rcases hz.1 with h | h <;> rcases hz.2 with hh | hh
    · obtain ⟨x,y⟩ := z
      have H : x = y := htr x h y hh he
      subst y
      exact (hstrict x h ho).elim
    · exact (hsep z.1 h z.2 hh he).elim
    · exact (hsep z.2 hh z.1 h (E.symm he)).elim
    · exact ⟨h,hh⟩
  have he := congrArg ENNReal.toReal (measure_congr hg)
  change q.measure.real (graphOf E) = q.measure.real (graphOf E ∩ (R ×ˢ R)) at he
  rw [he]
  apply (measureReal_mono inter_subset_right (measure_ne_top _ _)).trans
  linarith

/-- Full probabilistic nonattainment mechanism. This is the exact
two-reservoir proof after the carrier and its increasing
approximants have been furnished, in either geometric branch. -/
theorem reservoir_nonattainment_of_increasing_approximants
    (E : Setoid X) (hE : MeasurableSet (graphOf E)) (η ρ : ProbabilityMeasure X) {B R : Set X}
    {G O : Set (X × X)} (hB : MeasurableSet B) (hR : MeasurableSet R)
    (hG : MeasurableSet G) (hO : MeasurableSet O)
    (hη : (η : Measure X) B = 1) (hρ : (ρ : Measure X) R = 1) (hD : Disjoint B R)
    (hsep : ∀ x ∈ B, ∀ y ∈ R, ¬ E x y)
    (mode : Bool)
    (hclass : mode = true → ∀ x ∈ B, ∀ y ∈ B, E x y)
    (htr : mode = false → ∀ x ∈ B, ∀ y ∈ B, E x y → x = y)
    (hGB : G ⊆ B ×ˢ B) (hGO : G ⊆ O)
    (h₁ : Prod.fst ⁻¹' R ⊆ O) (h₂ : Prod.snd ⁻¹' R ⊆ O)
    (f : ℕ → X → ℝ) (hf : ∀ n, Measurable (f n)) (M : ℕ → ℝ) (hM : ∀ n x, |f n x| ≤ M n)
    (hstep : ∀ z ∈ O ∩ (B ×ˢ B),
      (∀ n, f n z.1 ≤ f n z.2) ∧ (∃ n, f n z.1 < f n z.2))
    (p : ℕ → CompactQuotaLaw η η)
    (hp : Tendsto (fun n => (p n).measure.real Gᶜ) atTop (𝓝 0)) :
    let μ := halfMixture η ρ
    let v := if mode then (1 : ℝ) else 1/2
    let V := {w : ℝ | ∃ q : CompactQuotaLaw μ μ, q.measure O = 1 ∧ q.measure.real (graphOf E) = w}
    V.Nonempty ∧ sSup V = v ∧ ∀ w ∈ V, w < v := by
  let μ := halfMixture η ρ
  let v := if mode then (1 : ℝ) else 1/2
  let V := {w : ℝ | ∃ q : CompactQuotaLaw μ μ, q.measure O = 1 ∧ q.measure.real (graphOf E) = w}
  let Q (n : ℕ) := reservoirCoupling η ρ (p n) G hG
  have hQ (n : ℕ) : (Q n).measure O = 1 :=
    reservoir_coupling_allowed η ρ (p n) hG hO hGO R hR hρ h₁ h₂
  have hn : V.Nonempty := ⟨_,Q 0,hQ 0,rfl⟩
  have hup : ∀ w ∈ V, w < v := by
    rintro w ⟨q,hq,rfl⟩
    have hd := reservoir_crossing_pos η ρ hB hR hO hη hρ hD f hf M hM hstep q hq
    cases hm : mode with
    | false =>
      have hstrict (x : X) (hx : x ∈ B) (ho : (x,x) ∈ O) : False := by
        obtain ⟨i,hi⟩ := (hstep (x,x) ⟨ho,hx,hx⟩).2
        exact (lt_irrefl _) hi
      have hh := reservoir_transversal_upper E η ρ hB hR hO hη hρ hD hsep (htr hm) hstrict q hq
      simpa only [v,hm,Bool.false_eq_true,ite_false] using
        (show q.measure.real (graphOf E) < 1/2 by linarith)
    | true =>
      have hh := reservoir_two_crossing_strips_upper E η ρ hB hR hη hρ hD hsep q
      simpa only [v,hm,ite_true] using (show q.measure.real (graphOf E) < 1 by linarith)
  have hb : BddAbove V := ⟨v,fun w hw => (hup w hw).le⟩
  have hl : v ≤ sSup V := by
    let δ (n : ℕ) := (p n).measure.real Gᶜ
    have hs (n : ℕ) := le_csSup hb (show (Q n).measure.real (graphOf E) ∈ V from ⟨Q n,hQ n,rfl⟩)
    cases hm : mode with
    | false =>
      have hbound (n : ℕ) : (1-δ n)/2 ≤ sSup V :=
        (reservoir_coupling_agreement_lower E hE η ρ (p n) hG).1.trans (hs n)
      have H : Tendsto (fun n => (1-δ n)/2) atTop (𝓝 (1/2 : ℝ)) := by
        simpa only [sub_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hp).div_const 2
      simpa only [v,hm,Bool.false_eq_true,ite_false] using le_of_tendsto' H hbound
    | true =>
      have hsub : G ⊆ graphOf E := fun z hz => hclass hm z.1 (hGB hz).1 z.2 (hGB hz).2
      have hbound (n : ℕ) : 1-δ n ≤ sSup V :=
        ((reservoir_coupling_agreement_lower E hE η ρ (p n) hG).2 hsub).trans (hs n)
      have H : Tendsto (fun n => 1-δ n) atTop (𝓝 (1 : ℝ)) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
      simpa only [v,hm,ite_true] using le_of_tendsto' H hbound
  exact ⟨hn,le_antisymm (csSup_le hn fun w hw => (hup w hw).le) hl,hup⟩

end Score

section GeometricWitness

open InvariantsUniversality.Transport.E0Converse
open InvariantsUniversality.Transport.E0CompactConverse

variable {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MetricSpace X] [PolishSpace X] [BorelSpace X] in
private theorem halfMixture_atomless (η ρ : ProbabilityMeasure X)
    (hη : NullSingletonClass (η : Measure X)) (hρ : NullSingletonClass (ρ : Measure X)) :
    NullSingletonClass (halfMixture η ρ : Measure X) := by
  let _ := hη
  let _ := hρ
  constructor
  intro x
  change ((2 : ℝ≥0∞)⁻¹ • ((η : Measure X) + (ρ : Measure X))) {x} = 0
  simp only [Measure.smul_apply,Measure.add_apply,measure_singleton,smul_zero,add_zero]

/-- An actual open-allowed obstruction in the specified ambient topology
whenever the printed main-carrier and reservoir witnesses are given.
The result applies to a single equivalence class or a transversal.
The reservoir law may be atomic or diffuse; in the diffuse case both
prescribed identical marginals are atomless. -/
theorem cantor_reservoir_open_nonattainment
    (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (j : Tape → X) (hj : Continuous j) (hi : Injective j)
    (ρ : ProbabilityMeasure X) (R : Set X) (hR : MeasurableSet R)
    (hρ : (ρ : Measure X) R = 1)
    (hsep : ∀ x ∈ range j, ∀ y ∈ R, ¬ E x y)
    (mode : Bool)
    (hclass : mode = true → ∀ x ∈ range j, ∀ y ∈ range j, E x y)
    (htr : mode = false → ∀ x ∈ range j, ∀ y ∈ range j, E x y → x = y) :
    ∃ (μ : ProbabilityMeasure X) (O : Set (X × X)),
      IsOpen O ∧
      (NullSingletonClass (ρ : Measure X) → NullSingletonClass (μ : Measure X)) ∧
      let V := {w : ℝ | ∃ q : CompactQuotaLaw μ μ, q.measure O = 1 ∧ q.measure.real (graphOf E) = w}
      V.Nonempty ∧ sSup V = (if mode then 1 else 1/2) ∧
      ∀ w ∈ V, w < (if mode then 1 else 1/2) := by
  obtain ⟨B,U,η,f,p,hB,hBj,hU,hηa,hη,hf,hM,hstep,hp⟩ :=
    cantor_open_increasing_approximants j hj hi
  let G := U ∩ (B ×ˢ B)
  let O := U ∪ (Prod.fst ⁻¹' Bᶜ) ∪ (Prod.snd ⁻¹' Bᶜ)
  have hGG : MeasurableSet G :=
    hU.measurableSet.inter (hB.isClosed.measurableSet.prod hB.isClosed.measurableSet)
  have hOO : IsOpen O := (hU.union (hB.isClosed.isOpen_compl.preimage continuous_fst)).union
    (hB.isClosed.isOpen_compl.preimage continuous_snd)
  have hsep' (x : X) (hx : x ∈ B) (y : X) (hy : y ∈ R) : ¬ E x y :=
    hsep x (hBj hx) y hy
  have hD : Disjoint B R := disjoint_left.mpr fun x h₁ h₂ => hsep' x h₁ x h₂ (E.refl x)
  have hGO : G ⊆ O := fun _ h => Or.inl (Or.inl h.1)
  have h₁ : Prod.fst ⁻¹' R ⊆ O :=
    fun _ hy => Or.inl (Or.inr fun hx => disjoint_left.mp hD hx hy)
  have h₂ : Prod.snd ⁻¹' R ⊆ O :=
    fun _ hy => Or.inr fun hx => disjoint_left.mp hD hx hy
  have Hstep (z : X × X) (hz : z ∈ O ∩ (B ×ˢ B)) :
      (∀ n, f n z.1 ≤ f n z.2) ∧ ∃ n, f n z.1 < f n z.2 := by
    obtain ⟨hO,hB₁,hB₂⟩ := hz
    rcases hO with (hu | hcontra) | hcontra
    · exact hstep z ⟨hu,hB₁,hB₂⟩
    · exact (hcontra hB₁).elim
    · exact (hcontra hB₂).elim
  refine ⟨halfMixture η ρ,O,hOO,halfMixture_atomless η ρ hηa,?_⟩
  exact reservoir_nonattainment_of_increasing_approximants E hE η ρ
    hB.isClosed.measurableSet hR hGG hOO.measurableSet hη hρ hD hsep' mode
    (fun h x hx y hy => hclass h x (hBj hx) y (hBj hy))
    (fun h x hx y hy => htr h x (hBj hx) y (hBj hy))
    inter_subset_right hGO h₁ h₂ f hf (fun n => (2 : ℝ)^n) hM Hstep p hp

omit [MetricSpace X] [PolishSpace X] [BorelSpace X] in
/-- One open allowance is exactly a single bounded Borel zero moment.
Here the event need only be measurable. -/
theorem measurable_allowed_iff_zero_complement_indicator
    (μ ν : ProbabilityMeasure X) (q : CompactQuotaLaw μ ν) (O : Set (X × X))
    (hO : MeasurableSet O) :
    q.measure O = 1 ↔ (∫ z, Oᶜ.indicator (fun _ => (1 : ℝ)) z ∂q.measure) = 0 := by
  change q.measure O = 1 ↔ (∫ z, Oᶜ.indicator (1 : X × X → ℝ) z ∂q.measure) = 0
  rw [integral_indicator_one hO.compl,measureReal_eq_zero_iff (measure_ne_top _ _)]
  exact (prob_compl_eq_zero_iff hO).symm

omit [PolishSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The printed open allowance is a bounded upper semicontinuous zero test. -/
theorem open_complement_indicator_usc (O : Set (X × X)) (hO : IsOpen O) :
    UpperSemicontinuous (Oᶜ.indicator (1 : X × X → ℝ)) :=
  hO.isClosed_compl.upperSemicontinuous_indicator zero_le_one

end GeometricWitness

section CarrierSelection

open InvariantsUniversality.Transport.E0Converse

/-- Borel perfect set in the specified Polish topology: first refine
so the set is closed, then use the pinned closed-set Cantor theorem.
The continuous embedding is in the original topology. -/
theorem borel_uncountable_contains_continuous_cantor
    {X : Type*} [t : TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X} (hA : MeasurableSet A) (hu : ¬ A.Countable) :
    ∃ j : Tape → X, Continuous j ∧ Injective j ∧ range j ⊆ A := by
  obtain ⟨t',hle,hP,hC⟩ := hA.isClopenable
  obtain ⟨j,hj,hcont,hji⟩ := @IsClosed.exists_nat_bool_injection_of_not_countable X t' hP A hC.1 hu
  have hI : @Continuous X X t' t id := continuous_id_of_le hle
  exact ⟨j,@Continuous.comp Tape X X _ t' t j id hI hcont,hji,hj⟩

private theorem tape_singleton_meagre (a : Tape) : IsMeagre ({a} : Set Tape) := by
  let x (n : ℕ) : Tape := fun k => if k = n then !(a k) else a k
  have hx : Tendsto x atTop (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro k
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (k+1)).mono fun n hn => ?_)
    simp [x,show k ≠ n by omega]
  have hne (n : ℕ) : x n ≠ a := by
    intro h
    have H := congrFun h n
    cases he : a n <;> simp [x,he] at H
  have hDense : Dense ({a} : Set Tape)ᶜ := by
    intro y
    by_cases h : y = a
    · subst y
      exact mem_closure_of_tendsto hx (Eventually.of_forall hne)
    · exact subset_closure h
  apply IsNowhereDense.isMeagre
  change interior (closure ({a} : Set Tape)) = ∅
  rw [isClosed_singleton.closure_eq]
  exact interior_eq_empty_iff_dense_compl.mpr hDense

private theorem tape_countable_meagre {A : Set Tape} (hA : A.Countable) : IsMeagre A := by
  have H := isMeagre_biUnion hA (fun x (_ : x ∈ A) => tape_singleton_meagre x)
  have he : (⋃ x ∈ A, ({x} : Set Tape)) = A := by ext z; simp
  rwa [he] at H

private def repeatTape (x : Tape) : Tape := fun n => x (Nat.unpair n).1

private theorem repeatTape_continuous : Continuous repeatTape :=
  continuous_pi fun n => continuous_apply (Nat.unpair n).1

/-- A meagre equivalence on Cantor admits a Borel-structure-free
continuous transverse Cantor. Reuse checked Miller fusion for all
pairs of words; repeat each input bit so any difference is tested
at arbitrarily late stages. -/
theorem meagre_equivalence_continuous_cantor_transversal
    (E : Setoid Tape) (hE : IsMeagre (graphOf E)) :
    ∃ j : Tape → Tape, Continuous j ∧ Injective j ∧ ∀ x y, E (j x) (j y) ↔ x = y := by
  obtain ⟨S,hS,hG,hD⟩ := mem_residual.1 hE
  obtain ⟨U,hU,rfl⟩ := isGδ_iff_eq_iInter_nat.1 hG
  let V (n : ℕ) := ⋂ k ≤ n, U k
  have hVo (n : ℕ) : IsOpen (V n) := (finite_le_nat n).isOpen_biInter (fun k _ => hU k)
  have hVd (n : ℕ) : Dense (V n) := hD.mono (fun x hx => mem_iInter₂.mpr fun i _ => mem_iInter.mp hx i)
  have hwords (r : List Bool × List Bool) :
      ∃ s ∈ (univ : Set (List Bool × List Bool)), r.1 <+: s.1 ∧ r.2 <+: s.2 :=
    ⟨r,mem_univ _,List.prefix_rfl,List.prefix_rfl⟩
  obtain ⟨ψ,hψ,hgood,_⟩ := TauCeti.exists_continuous_odometerRel_hom_orientedHJ hwords hVo hVd
  let j := ψ ∘ repeatTape
  have hNot (x y : Tape) (hne : x ≠ y) : ¬ E (j x) (j y) := by
    have hx : ∃ i, x i ≠ y i := Function.ne_iff.mp hne
    obtain ⟨i,hi⟩ := hx
    have hin : (j x,j y) ∈ ⋂ k, U k := by
      apply mem_iInter.mpr
      intro k
      have hdiff : repeatTape x (Nat.pair i k) ≠ repeatTape y (Nat.pair i k) := by
        simpa only [repeatTape,Nat.unpair_pair] using hi
      have h := hgood (Nat.pair i k) (repeatTape x) (repeatTape y) hdiff
      exact mem_iInter₂.mp h k (Nat.right_le_pair i k)
    exact hS hin
  refine ⟨j,hψ.comp repeatTape_continuous,fun x y h => ?_,fun x y => ?_⟩
  · by_contra hne
    apply hNot x y hne
    rw [h]
  · exact ⟨fun h => by_contra fun hne => hNot x y hne h,fun h => h ▸ E.refl _⟩

/-- Countable Borel classes on an uncountable Polish space have a
continuous Cantor transversal. Only this countable-class case is used;
no unrestricted Silver dichotomy is assumed. -/
theorem countable_classes_continuous_cantor_transversal
    {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Setoid X) (hE : MeasurableSet (graphOf E)) (hX : ¬ Countable X)
    (hcount : ∀ x, {y | E x y}.Countable) :
    ∃ j : Tape → X, Continuous j ∧ Injective j ∧ ∀ x y, E (j x) (j y) ↔ x = y := by
  obtain ⟨j,hj,hi,_⟩ := borel_uncountable_contains_continuous_cantor (X := X)
    MeasurableSet.univ (hX ∘ countable_univ_iff.mp)
  let F := E.comap j
  have hm : MeasurableSet (graphOf F) := (hj.prodMap hj).measurable hE
  have hMeagre : IsMeagre (graphOf F) :=
    hm.baireMeasurableSet.isMeagre_of_forall_isMeagre_curry_left (fun a =>
      tape_countable_meagre ((hcount (j a)).preimage hi))
  obtain ⟨k,hk,hki,hrel⟩ := meagre_equivalence_continuous_cantor_transversal F hMeagre
  exact ⟨j ∘ k,hj.comp hk,hi.comp hki,hrel⟩

end CarrierSelection

section Witnesses

open InvariantsUniversality.Transport.E0Converse

variable {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MetricSpace X] [PolishSpace X] [BorelSpace X] in
private theorem class_measurable (E : Setoid X) (hE : MeasurableSet (graphOf E)) (a : X) :
    MeasurableSet {x | E a x} := (measurable_const.prodMk measurable_id) hE

private theorem restrict_to_cantor_atomless (j : Tape → X) (hj : Continuous j) (hi : Injective j) :
    ∃ ρ : ProbabilityMeasure X, NullSingletonClass (ρ : Measure X) ∧ (ρ : Measure X) (range j) = 1 := by
  obtain ⟨s,hp,_⟩ := exists_tape_probability_invariant_prefix_and_everywhereFlip
  let _ := nullSingleton_of_prefixFlip_invariant s hp
  let ρ := s.map j
  have hR := (isCompact_range hj).isClosed.measurableSet
  refine ⟨ρ,⟨?_⟩,?_⟩
  · intro a
    change ((s : Measure Tape).map j) {a} = 0
    rw [Measure.map_apply hj.measurable (measurableSet_singleton _)]
    by_cases h : a ∈ range j
    · obtain ⟨z,rfl⟩ := h
      rw [show j ⁻¹' {j z} = {z} by ext x; exact hi.eq_iff,measure_singleton]
    · have he : j ⁻¹' {a} = ∅ := eq_empty_iff_forall_notMem.mpr (fun z hz => h ⟨z,hz⟩)
      rw [he,measure_empty]
  · change ((s : Measure Tape).map j) (range j) = 1
    have he : j ⁻¹' (range j) = univ := eq_univ_of_forall (fun x : Tape => mem_range_self (f := j) x)
    rw [Measure.map_apply hj.measurable hR,he,measure_univ]

private def putBit (b : Bool) (x : Tape) : Tape := fun n => n.casesOn b x

private theorem putBit_continuous (b : Bool) : Continuous (putBit b) := by
  apply continuous_pi
  intro n
  cases n with
  | zero => exact continuous_const
  | succ n => exact continuous_apply n

private theorem putBit_injective (b : Bool) : Injective (putBit b) :=
  fun _ _ he => funext fun n => congrFun he (n+1)

private theorem putBit_unequal (x y : Tape) : putBit false x ≠ putBit true y :=
  fun h => Bool.false_ne_true (congrFun h 0)

omit [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] in
private theorem not_all_related_has_outside (E : Setoid X) (h : ¬ ∀ x y, E x y) (a : X) :
    ∃ x, ¬ E a x := by
  by_contra! H
  exact h fun x y => E.trans (E.symm (H x)) (H y)

/-- Produce the actual open and identical-marginal counterexample for
both ambient criteria. When diffuse marginals are requested, the
reservoir is chosen atomless by taking an uncountable complementary
carrier. All-countable-class equivalences use a continuous transversal. -/
theorem measurable_tests_open_counterexample (E : Setoid X) (hE : MeasurableSet (graphOf E))
    (hX : ¬ Countable X) (diffuse : Bool)
    (hd : diffuse = true → ∀ x : X, ¬ ({y | E x y}ᶜ : Set X).Countable)
    (ha : diffuse = false → ¬ ∀ x y, E x y) :
    ∃ (μ : ProbabilityMeasure X) (O : Set (X × X)),
      IsOpen O ∧ (diffuse = true → NullSingletonClass (μ : Measure X)) ∧
      let V := {w : ℝ | ∃ q : CompactQuotaLaw μ μ, q.measure O = 1 ∧ q.measure.real (graphOf E) = w}
      V.Nonempty ∧ ∀ w ∈ V, w < sSup V := by
  have finish (j : Tape → X) (hj : Continuous j) (hi : Injective j)
      (ρ : ProbabilityMeasure X) (R : Set X) (hR : MeasurableSet R)
      (hρ : (ρ : Measure X) R = 1) (hρa : diffuse = true → NullSingletonClass (ρ : Measure X))
      (hsep : ∀ x ∈ range j, ∀ y ∈ R, ¬ E x y) (mode : Bool)
      (hc : mode = true → ∀ x ∈ range j, ∀ y ∈ range j, E x y)
      (ht : mode = false → ∀ x ∈ range j, ∀ y ∈ range j, E x y → x = y) :
      ∃ (μ : ProbabilityMeasure X) (O : Set (X × X)), IsOpen O ∧
        (diffuse = true → NullSingletonClass (μ : Measure X)) ∧
        let V := {w : ℝ | ∃ q : CompactQuotaLaw μ μ, q.measure O = 1 ∧ q.measure.real (graphOf E) = w}
        V.Nonempty ∧ ∀ w ∈ V, w < sSup V := by
    obtain ⟨μ,O,hO,hab,hn,hv,hlt⟩ :=
      cantor_reservoir_open_nonattainment E hE j hj hi ρ R hR hρ hsep mode hc ht
    exact ⟨μ,O,hO,hab ∘ hρa,hn,fun w hw => hv.symm ▸ hlt w hw⟩
  by_cases hC : ∃ a : X, ¬ {x | E a x}.Countable
  · obtain ⟨a,haC⟩ := hC
    obtain ⟨j,hj,hi,hJ⟩ :=
      borel_uncountable_contains_continuous_cantor (class_measurable E hE a) haC
    have hA (x : X) (hx : x ∈ range j) : E a x := hJ hx
    have hClass (x : X) (hx : x ∈ range j) (y : X) (hy : y ∈ range j) : E x y :=
      E.trans (E.symm (hA x hx)) (hA y hy)
    have hSep (x : X) (hx : x ∈ range j) (y : X) (hy : ¬ E a y) : ¬ E x y :=
      fun h => hy (E.trans (hA x hx) h)
    cases hb : diffuse with
    | false =>
      obtain ⟨b,hbE⟩ := not_all_related_has_outside E (ha hb) a
      let ρ : ProbabilityMeasure X := ⟨Measure.dirac b,inferInstance⟩
      rw [← hb]
      exact finish j hj hi ρ {b} (measurableSet_singleton _) (Measure.dirac_apply_of_mem rfl)
        (fun h => (Bool.false_ne_true (hb.symm.trans h)).elim)
        (fun x hx y hy => by simpa only [mem_singleton_iff.mp hy] using hSep x hx b hbE)
        true (fun _ => hClass) (fun h => (Bool.false_ne_true h.symm).elim)
    | true =>
      obtain ⟨k,hk,hki,hK⟩ := borel_uncountable_contains_continuous_cantor
        (class_measurable E hE a).compl (hd hb a)
      obtain ⟨ρ,hρa,hρ⟩ := restrict_to_cantor_atomless k hk hki
      obtain ⟨μ,O,hO,hμ,hn,ht⟩ :=
        finish j hj hi ρ (range k) (isCompact_range hk).isClosed.measurableSet hρ
          (fun _ => hρa) (fun x hx y hy => hSep x hx y (hK hy))
          true (fun _ => hClass) (fun h => (Bool.false_ne_true h.symm).elim)
      exact ⟨μ,O,hO,fun _ => hμ hb,hn,ht⟩
  · have hCount (a : X) : {x | E a x}.Countable :=
      not_not.mp fun h => hC ⟨a,h⟩
    obtain ⟨j,hj,hi,hTr⟩ := countable_classes_continuous_cantor_transversal E hE hX hCount
    let j₀ := j ∘ putBit false
    let j₁ := j ∘ putBit true
    have h0 := hj.comp (putBit_continuous false)
    have h1 := hj.comp (putBit_continuous true)
    obtain ⟨ρ,hρa,hρ⟩ := restrict_to_cantor_atomless j₁ h1 (hi.comp (putBit_injective true))
    have hsep (x : X) (hx : x ∈ range j₀) (y : X) (hy : y ∈ range j₁) : ¬ E x y := by
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact fun h => putBit_unequal a b ((hTr _ _).mp h)
    have htr (x : X) (hx : x ∈ range j₀) (y : X) (hy : y ∈ range j₀) (h : E x y) : x = y := by
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact congrArg j ((hTr _ _).mp h)
    exact finish j₀ h0 (hi.comp (putBit_injective false)) ρ (range j₁) (isCompact_range h1).isClosed.measurableSet hρ
      (fun _ => hρa) hsep false (fun h => (Bool.false_ne_true h).elim) (fun _ => htr)

end Witnesses

section PrintedCriteria

universe v

variable {X : Type*} [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- When diffuse is true, both prescribed marginal laws have no atoms. -/
@[expose] def BorelMomentAttainment (E : Setoid X) (diffuse : Bool) : Prop :=
  ∀ (μ ν : ProbabilityMeasure X),
    (diffuse = true → NullSingletonClass (μ : Measure X) ∧ NullSingletonClass (ν : Measure X)) →
    ∀ (I : Type v) (f : I → X × X → ℝ) (M c : I → ℝ),
      (∀ i, Measurable (f i)) → (∀ i z, |f i z| ≤ M i) →
      (∃ q : CompactQuotaLaw μ ν, ∀ i, (∫ z, f i z ∂q.measure) = c i) →
      ∃ q : CompactQuotaLaw μ ν, (∀ i, (∫ z, f i z ∂q.measure) = c i) ∧
        ∀ r : CompactQuotaLaw μ ν, (∀ i, (∫ z, f i z ∂r.measure) = c i) →
          r.measure.real (graphOf E) ≤ q.measure.real (graphOf E)

/-- Just one open allowed set and identical priors; feasibility means
some actual coupling gives the set mass one. -/
@[expose] def OpenIdenticalAttainment (E : Setoid X) (diffuse : Bool) : Prop :=
  ∀ (μ : ProbabilityMeasure X) (O : Set (X × X)), IsOpen O →
    (diffuse = true → NullSingletonClass (μ : Measure X)) →
    (∃ q : CompactQuotaLaw μ μ, q.measure O = 1) →
    ∃ q : CompactQuotaLaw μ μ, q.measure O = 1 ∧
      ∀ r : CompactQuotaLaw μ μ, r.measure O = 1 →
        r.measure.real (graphOf E) ≤ q.measure.real (graphOf E)

theorem open_identical_attainment_of_borel_moments (E : Setoid X) (diffuse : Bool)
    (h : BorelMomentAttainment.{v} E diffuse) : OpenIdenticalAttainment E diffuse := by
  intro μ O hO hμ hf
  let F : X × X → ℝ := Oᶜ.indicator 1
  have heq (q : CompactQuotaLaw μ μ) : q.measure O = 1 ↔ (∫ z, F z ∂q.measure) = 0 :=
    measurable_allowed_iff_zero_complement_indicator μ μ q O hO.measurableSet
  obtain ⟨q,hq⟩ := hf
  obtain ⟨p,hp,hm⟩ := h μ μ (fun z => ⟨hμ z,hμ z⟩) (ULift Unit)
    (fun _ => F) (fun _ => 1) (fun _ => 0)
    (fun _ => measurable_const.indicator hO.measurableSet.compl)
    (fun _ z => by by_cases hz : z ∈ Oᶜ <;> simp [F,hz])
    ⟨q,fun _ => (heq q).mp hq⟩
  exact ⟨p,(heq p).mpr (hp ⟨()⟩),fun r hr => hm r (fun _ => (heq r).mp hr)⟩

private theorem not_open_identical_of_counterexample (E : Setoid X)
    (hE : MeasurableSet (graphOf E)) (hX : ¬ Countable X) (diffuse : Bool)
    (hd : diffuse = true → ∀ x : X, ¬ ({y | E x y}ᶜ : Set X).Countable)
    (ha : diffuse = false → ¬ ∀ x y, E x y) : ¬ OpenIdenticalAttainment E diffuse := by
  intro h
  obtain ⟨μ,O,hO,hμ,hn,hwall⟩ := measurable_tests_open_counterexample E hE hX diffuse hd ha
  have hf : ∃ q : CompactQuotaLaw μ μ, q.measure O = 1 := by
    obtain ⟨_,q,hq,_⟩ := hn
    exact ⟨q,hq⟩
  obtain ⟨q,hq,hmax⟩ := h μ O hO hμ hf
  have hle := csSup_le hn (fun _ ⟨r,hr,hw⟩ => hw ▸ hmax r hr)
  exact (not_lt_of_ge hle) (hwall _ ⟨q,hq,rfl⟩)

/-- Theorem 13.3.2 without an atomlessness restriction, at both
of its stated tests. -/
theorem measurable_tests_unrestricted_iff (E : Setoid X) (hE : MeasurableSet (graphOf E)) :
    (BorelMomentAttainment.{v} E false ↔ Countable X ∨ ∀ x y, E x y) ∧
    (OpenIdenticalAttainment E false ↔ Countable X ∨ ∀ x y, E x y) := by
  have hpos : (Countable X ∨ ∀ x y, E x y) → BorelMomentAttainment.{v} E false := by
    intro h μ ν _ I f M c _ hM hf
    rcases h with hcount | hUniv
    · let _ := hcount
      exact countable_space_borel_moment_agreement_attains E μ ν f M c hM hf
    · exact universal_relation_any_feasible_attains E hUniv μ ν _ hf
  have hneg : OpenIdenticalAttainment E false → Countable X ∨ ∀ x y, E x y := by
    intro h
    by_contra hn
    exact not_open_identical_of_counterexample E hE (fun hx => hn (Or.inl hx)) false
      (fun h' => (Bool.false_ne_true h').elim) (fun _ h' => hn (Or.inr h')) h
  exact ⟨⟨hneg ∘ open_identical_attainment_of_borel_moments E false,hpos⟩,
    ⟨hneg,open_identical_attainment_of_borel_moments E false ∘ hpos⟩⟩

/-- Theorem 13.3.2 for atomless priors, at both of its stated tests. -/
theorem measurable_tests_diffuse_iff (E : Setoid X) (hE : MeasurableSet (graphOf E)) :
    (BorelMomentAttainment.{v} E true ↔ Countable X ∨ ∃ x : X, ({y | E x y}ᶜ : Set X).Countable) ∧
    (OpenIdenticalAttainment E true ↔ Countable X ∨ ∃ x : X, ({y | E x y}ᶜ : Set X).Countable) := by
  have hpos : (Countable X ∨ ∃ x : X, ({y | E x y}ᶜ : Set X).Countable) →
      BorelMomentAttainment.{v} E true := by
    intro h μ ν hm I f M c _ hM hf
    rcases h with hcount | ⟨x,hx⟩
    · let _ := hcount
      exact countable_space_borel_moment_agreement_attains E μ ν f M c hM hf
    · let _ := (hm rfl).1
      let _ := (hm rfl).2
      obtain ⟨q,hq⟩ := hf
      exact ⟨q,hq,fun r _ => by
        rw [diffuse_cocountable_class_score_one E x hx μ ν r,diffuse_cocountable_class_score_one E x hx μ ν q]⟩
  have hneg : OpenIdenticalAttainment E true →
      Countable X ∨ ∃ x : X, ({y | E x y}ᶜ : Set X).Countable := by
    intro h
    by_contra hn
    exact not_open_identical_of_counterexample E hE (fun hx => hn (Or.inl hx)) true
      (fun _ x h' => hn (Or.inr ⟨x,h'⟩)) (fun h' => (Bool.false_ne_true h'.symm).elim) h
  exact ⟨⟨hneg ∘ open_identical_attainment_of_borel_moments E true,hpos⟩,
    ⟨hneg,open_identical_attainment_of_borel_moments E true ∘ hpos⟩⟩

end PrintedCriteria

end InvariantsUniversality.Transport.BorelTests
