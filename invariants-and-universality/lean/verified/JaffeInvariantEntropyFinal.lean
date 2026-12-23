module
public import JaffeInvariantEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import all JaffeInvariantEntropy
import all EntropyEnvelope

public section
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal BigOperators Classical Topology
open InvariantsUniversality.Transport.EntropyEnvelope

namespace InvariantsUniversality.Transport.InvariantEntropy

variable {Ω : Type*} [MeasurableSpace Ω] {R : Ω → Ω → Prop} {μ ν : Measure Ω}

theorem tsum_ofReal_of_nonnegative {I : Type*} {f : I → ℝ}
    (hs : Summable f) (h0 : ∀ i, 0 ≤ f i) :
    (∑' i,ENNReal.ofReal (f i)) = ENNReal.ofReal (∑' i,f i) := by
  let a (i : I) : NNReal := NNReal.mk (f i) (h0 i)
  have sa : Summable a := NNReal.summable_coe.mp hs
  have ea (i : I) : ENNReal.ofReal (f i) = (a i : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (h0 i)
  simp_rw [ea]
  rw [← ENNReal.coe_tsum sa]
  have hh : HasSum (fun i => (a i : ℝ)) ((∑' i,a i).val : ℝ) := NNReal.hasSum_coe.mpr sa.hasSum
  have he : (∑' i,f i) = ((∑' i,a i).val : ℝ) := hh.tsum_eq
  rw [he]
  exact ENNReal.ofReal_coe_nnreal.symm

theorem cold_residual_zero_on_shared_band
    (h : Equivalence R) (p q : SharedClass R μ ν → ℝ) (t : ℝ) (z : Ω×Ω)
    (hz : z ∈ positiveClassBand (R:=R) μ ν) :
    residualDensity p q (fun i => min (p i) (q i)) t z = 0 := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  have hx := (commonClassCode_eq_some h μ ν z.1 i).mpr hi.1
  have hy := (commonClassCode_eq_some h μ ν z.2 i).mpr hi.2
  rw [residualDensity,hx,hy]
  simp only [retainedRatio]
  rcases le_total (p i) (q i) with h | h
  · simp [min_eq_left h]
  · simp [min_eq_right h]

theorem lintegral_shared_class_step
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    [SFinite ν] (ρ : Measure (Ω×Ω)) (F : Ω×Ω → ℝ≥0∞)
    (w : SharedClass R μ ν → ℝ≥0∞)
    (he : ∀ i z, z ∈ sharedCell i ×ˢ sharedCell i → F z = w i) :
    ∫⁻ z in positiveClassBand (R:=R) μ ν,F z ∂ρ =
      ∑' i, w i*ρ (sharedCell i ×ˢ sharedCell i) := by
  let := countable_shared_classes h hR μ ν
  have hm (i : SharedClass R μ ν) : MeasurableSet (sharedCell i ×ˢ sharedCell i) :=
    (sharedCell_measurable hR i).prod (sharedCell_measurable hR i)
  have hd : Pairwise (fun i j : SharedClass R μ ν => Disjoint
      (sharedCell i ×ˢ sharedCell i) (sharedCell j ×ˢ sharedCell j)) := by
    intro i j hij
    exact Set.disjoint_left.2 fun z hzi hzj =>
      Set.disjoint_left.mp (sharedCell_pairwiseDisjoint h μ ν hij) hzi.1 hzj.1
  rw [positiveClassBand,lintegral_iUnion hm hd]
  apply tsum_congr
  intro i
  rw [lintegral_congr_ae (show F =ᵐ[ρ.restrict (sharedCell i ×ˢ sharedCell i)] fun _ => w i
    from (ae_restrict_mem (hm i)).mono (fun z hz => he i z hz)),setLIntegral_const]

private theorem cost_integral_eq_one_sub_band
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : EntropyCouplings μ ν) (hAc : π.val ≪ μ.prod ν) :
    (∫⁻ z,ENNReal.ofReal (equivalenceCost R z) ∂π.val) =
      1-π.val (positiveClassBand (R:=R) μ ν) := by
  let U := positiveClassBand (R:=R) μ ν
  have hm := positiveClassBand_measurable h hR μ ν
  have hPro : IsProbabilityMeasure π.val := ⟨by rw [← Measure.fst_univ,π.property.1,measure_univ]⟩
  have hr := hAc.ae_le (equivalence_ae_positive_class_band h hR μ ν)
  have hh : (fun z => ENNReal.ofReal (equivalenceCost R z)) =ᵐ[π.val]
      Uᶜ.indicator (fun _ => (1:ℝ≥0∞)) := by
    filter_upwards [hr] with z hz
    by_cases hx : z∈U
    · rw [equivalenceCost,ite_eq_left (hz.mpr hx),ENNReal.ofReal_zero,
        indicator_of_notMem (show z∉Uᶜ from not_not_intro hx)]
    · rw [equivalenceCost,ite_eq_right (mt hz.mp hx),ENNReal.ofReal_one,
        indicator_of_mem (show z∈Uᶜ from hx)]
  rw [lintegral_congr_ae hh,lintegral_indicator hm.compl,setLIntegral_const,one_mul,
    measure_compl hm (measure_ne_top _ _),measure_univ]

theorem ac_equivalence_cost_lower_bound
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π : EntropyCouplings μ ν) (hAc : π.val ≪ μ.prod ν) :
    1-(∑' i : SharedClass R μ ν, ENNReal.ofReal
      (min (μ.real (sharedCell i)) (ν.real (sharedCell i)))) ≤
      ∫⁻ z, ENNReal.ofReal (equivalenceCost R z) ∂π.val := by
  let U := positiveClassBand (R:=R) μ ν
  have hU : π.val U = ∑' i : SharedClass R μ ν, π.val (sharedCell i ×ˢ sharedCell i) := by
    have ht := lintegral_shared_class_step (μ:=μ) (ν:=ν) h hR π.val (fun _ => 1) (fun _ => 1) (fun _ _ _ => rfl)
    simpa [setLIntegral_const,U] using ht
  rw [cost_integral_eq_one_sub_band h hR π hAc,← show U = positiveClassBand (R:=R) μ ν from rfl,hU]
  apply tsub_le_tsub_left
  apply ENNReal.tsum_le_tsum
  intro i
  have hX := measure_mono (μ:=π.val) (show sharedCell i ×ˢ sharedCell i ⊆ Prod.fst ⁻¹' sharedCell i from fun _ hz => hz.1)
  have hY := measure_mono (μ:=π.val) (show sharedCell i ×ˢ sharedCell i ⊆ Prod.snd ⁻¹' sharedCell i from fun _ hz => hz.2)
  rw [← Measure.fst_apply (sharedCell_measurable hR i),π.property.1] at hX
  rw [← Measure.snd_apply (sharedCell_measurable hR i),π.property.2] at hY
  rw [ENNReal.ofReal_min,Measure.real_def,Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact le_min hX hY

theorem cold_explicit_law_attains_ac_minimum
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (π₀ : EntropyCouplings μ ν)
    (p q : SharedClass R μ ν → ℝ)
    (hp : ∀ i, p i = μ.real (sharedCell i)) (hq : ∀ i, q i = ν.real (sharedCell i))
    (hP : ∀ i, 0 < p i) (hQ : ∀ i, 0 < q i)
    (hDef : π₀.val = (μ.prod ν).withDensity (fun z => ENNReal.ofReal
      (residualDensity p q (fun i => min (p i) (q i)) (1-(∑' i,min (p i) (q i))) z+
        diagonalDensity p q (fun i => min (p i) (q i)) z))) :
    (∫⁻ z, ENNReal.ofReal (equivalenceCost R z) ∂π₀.val) =
      ENNReal.ofReal (1-(∑' i,min (p i) (q i))) ∧
      acTransportValue μ ν (fun z => ENNReal.ofReal (equivalenceCost R z)) =
        ENNReal.ofReal (1-(∑' i,min (p i) (q i))) := by
  let P := μ.prod ν
  let U := positiveClassBand (R:=R) μ ν
  let m (i : SharedClass R μ ν) := min (p i) (q i)
  let M := ∑' i,m i
  let b₀ (z : Ω×Ω) := residualDensity p q m (1-M) z+diagonalDensity p q m z
  have hPS : Summable p := by rw [funext hp]; exact (sharedCell_masses (ν:=ν) h hR μ).1
  have hPS1 : (∑' i,p i) ≤ 1 := by rw [funext hp]; exact (sharedCell_masses (ν:=ν) h hR μ).2
  have m0 (i : SharedClass R μ ν) : 0 ≤ m i := le_min (hP i).le (hQ i).le
  have ms : Summable m := hPS.of_nonneg_of_le m0 (fun _ => min_le_left _ _)
  have hm : M ≤ 1 := (ms.tsum_le_tsum (fun _ => min_le_left _ _) hPS).trans hPS1
  have se : (∑' i,ENNReal.ofReal (m i))=ENNReal.ofReal M := tsum_ofReal_of_nonnegative ms m0
  have hAc : π₀.val ≪ P := hDef ▸ withDensity_absolutelyContinuous _ _
  have hU : π₀.val U = ∑' i,ENNReal.ofReal (m i) := by
    rw [hDef,withDensity_apply _ (positiveClassBand_measurable h hR μ ν)]
    change (∫⁻ z in U, ENNReal.ofReal (b₀ z) ∂P) = _
    rw [lintegral_congr_ae (show (fun z => ENNReal.ofReal (b₀ z)) =ᵐ[P.restrict U]
        fun z => ENNReal.ofReal (diagonalDensity p q m z) from
      (ae_restrict_mem (positiveClassBand_measurable h hR μ ν)).mono fun z hz => by
        change ENNReal.ofReal (residualDensity p q m (1-M) z+diagonalDensity p q m z) = _
        rw [cold_residual_zero_on_shared_band h p q (1-M) z hz,zero_add])]
    rw [← diagonalDensity_integral h hR p q m hp hq hP hQ m0]
    rw [← lintegral_indicator (positiveClassBand_measurable h hR μ ν)]
    apply lintegral_congr
    intro z
    by_cases hz : z∈U
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz,diagonalDensity_outside_band h p q m z hz,ENNReal.ofReal_zero]
  have hEq : (∫⁻ z,ENNReal.ofReal (equivalenceCost R z) ∂π₀.val) = ENNReal.ofReal (1-M) := by
    rw [cost_integral_eq_one_sub_band h hR π₀ hAc,← show U = positiveClassBand (R:=R) μ ν from rfl,
      hU,se,← ENNReal.ofReal_one,ENNReal.ofReal_sub _ (tsum_nonneg m0)]
  refine ⟨hEq,le_antisymm ?_ ?_⟩
  · exact (iInf_le (fun p : {q : EntropyCouplings μ ν // q.val ≪ P} =>
      ∫⁻ z,ENNReal.ofReal (equivalenceCost R z) ∂p.val.val) ⟨π₀,hAc⟩).trans_eq hEq
  · apply le_iInf
    intro ρ
    have hn := ac_equivalence_cost_lower_bound h hR ρ.val ρ.property
    simp_rw [← hp,← hq] at hn
    change 1-(∑' i,ENNReal.ofReal (m i)) ≤ _ at hn
    rw [se] at hn
    change ENNReal.ofReal (1-M) ≤ _
    rw [ENNReal.ofReal_sub _ (tsum_nonneg m0),ENNReal.ofReal_one]
    exact hn

#print axioms ac_equivalence_cost_lower_bound
#print axioms cold_explicit_law_attains_ac_minimum
end InvariantsUniversality.Transport.InvariantEntropy

namespace InvariantsUniversality.Transport.InvariantEntropy

theorem entropyConvex_continuous : Continuous entropyConvex := by
  have mulLog : Continuous (fun x : ℝ => x*Real.log x) := by
    rw [continuous_iff_continuousAt]
    intro x
    obtain hx | rfl := ne_or_eq x 0
    · exact continuous_id'.continuousAt.mul (Real.continuousAt_log hx)
    rw [ContinuousAt,zero_mul]
    simp_rw [mul_comm _ (Real.log _)]
    nth_rewrite 1 [← nhdsWithin_univ]
    have e : (Set.univ : Set ℝ) = Set.Iio 0 ∪ Set.Ioi 0 ∪ {0} := by ext; simp [em]
    rw [e,nhdsWithin_union,nhdsWithin_union]
    simp only [nhdsWithin_singleton,Filter.tendsto_sup]
    refine ⟨⟨tendsto_log_mul_self_nhdsLT_zero,?_⟩,?_⟩
    · simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    · convert tendsto_pure_nhds (fun x => Real.log x*x) 0
      simp
  exact (mulLog.add continuous_const).sub continuous_id

theorem entropy_of_withDensity_real {Z : Type*} [MeasurableSpace Z]
    (P : Measure Z) [SigmaFinite P] (b : Z → ℝ) (mb : Measurable b) (hb : ∀ z, 0 ≤ b z) :
    probabilityRelativeEntropy (P.withDensity (fun z => ENNReal.ofReal (b z))) P =
      ∫⁻ z,ENNReal.ofReal (entropyConvex (b z)) ∂P := by
  rw [probabilityRelativeEntropy,ite_eq_left (withDensity_absolutelyContinuous _ _)]
  have hR := Measure.rnDeriv_withDensity P mb.ennreal_ofReal
  apply lintegral_congr_ae
  filter_upwards [hR] with z hz
  change ENNReal.ofReal (entropyConvex (((P.withDensity fun z => ENNReal.ofReal (b z)).rnDeriv P z).toReal)) = _
  rw [hz,ENNReal.toReal_ofReal (hb z)]

theorem convex_entropy_lower_bound_eventually_under_density_L1
    {Z E : Type*} [MeasurableSpace Z] (P : Measure Z) [IsFiniteMeasure P]
    (l : Filter E) [l.IsCountablyGenerated] (b : E → Z → ℝ) (b₀ : Z → ℝ)
    (hMb : ∀ e, Measurable (b e)) (hM₀ : Measurable b₀) (hI₀ : Integrable b₀ P)
    (hIe : ∀ᶠ e in l, Integrable (b e) P)
    (hL : Tendsto (fun e => ∫ z,|b e z-b₀ z| ∂P) l (𝓝 0)) :
    ∀ a : ℝ≥0∞, a < (∫⁻ z,ENNReal.ofReal (entropyConvex (b₀ z)) ∂P) →
      ∀ᶠ e in l, a < ∫⁻ z,ENNReal.ofReal (entropyConvex (b e z)) ∂P := by
  let V (e : E) := ∫⁻ z,ENNReal.ofReal (entropyConvex (b e z)) ∂P
  let V₀ := ∫⁻ z,ENNReal.ofReal (entropyConvex (b₀ z)) ∂P
  intro a ha
  by_contra hh
  have hf : ∃ᶠ e in l, V e ≤ a := by simpa only [not_lt] using (not_eventually.mp hh)
  obtain ⟨e,he,hLo⟩ := exists_seq_forall_of_frequently hf
  have heT : Tendsto e atTop l := he
  have heBounds : ∀ n, V (e n) ≤ a := hLo
  have hEN : Tendsto (fun e => eLpNorm (fun z => b e z-b₀ z) 1 P) l (𝓝 0) := by
    have hX : (fun e => ENNReal.ofReal (∫ z,|b e z-b₀ z| ∂P)) =ᶠ[l]
        fun e => eLpNorm (fun z => b e z-b₀ z) 1 P := hIe.mono fun e hi => by
      have hm : AEStronglyMeasurable (fun z => b e z-b₀ z) P :=
        ((hMb e).sub hM₀).aestronglyMeasurable
      change ENNReal.ofReal (∫ z, |b e z-b₀ z| ∂P) = eLpNorm (fun z => b e z-b₀ z) 1 P
      rw [eLpNorm_one_eq_lintegral_enorm hm,ofReal_integral_eq_lintegral_ofReal
        (show Integrable (fun z => |b e z-b₀ z|) P from (hi.sub hI₀).abs)
        (Eventually.of_forall fun _ => abs_nonneg _)]
      apply lintegral_congr
      intro z
      rw [← Real.norm_eq_abs,ofReal_norm]
    have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL
    have hhC : Tendsto (fun e => ENNReal.ofReal (∫ z,|b e z-b₀ z| ∂P)) l (𝓝 0) := by
      simpa only [Function.comp_def,ENNReal.ofReal_zero] using hc
    exact hhC.congr' hX
  have hm : TendstoInMeasure P (fun n => b (e n)) atTop b₀ :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (hEN.comp heT)
  obtain ⟨w,_,hw⟩ := hm.exists_seq_tendsto_ae
  have hF (n : ℕ) : Measurable (fun z => ENNReal.ofReal (entropyConvex (b (e (w n)) z))) :=
    (entropyConvex_continuous.measurable.comp (hMb _)).ennreal_ofReal
  have hAim : V₀ ≤ liminf (fun n => V (e (w n))) atTop := by
    have ha' : ∀ᵐ z ∂P, liminf (fun n => ENNReal.ofReal (entropyConvex (b (e (w n)) z))) atTop =
        ENNReal.ofReal (entropyConvex (b₀ z)) :=
      hw.mono fun z hz => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (entropyConvex_continuous.continuousAt.tendsto.comp hz)).liminf_eq
    calc
      V₀ = ∫⁻ z, liminf (fun n => ENNReal.ofReal (entropyConvex (b (e (w n)) z))) atTop ∂P :=
        (lintegral_congr_ae ha').symm
      _ ≤ _ := lintegral_liminf_le hF
  have hbA : liminf (fun n => V (e (w n))) atTop ≤ a := by
    rw [liminf_eq_iSup_iInf_of_nat']
    exact iSup_le fun n => (iInf_le (fun i => V (e (w (i+n)))) 0).trans (heBounds _)
  exact (not_lt_of_ge (hAim.trans hbA)) ha

#print axioms entropyConvex_continuous
#print axioms entropy_of_withDensity_real
#print axioms convex_entropy_lower_bound_eventually_under_density_L1
end InvariantsUniversality.Transport.InvariantEntropy

namespace InvariantsUniversality.Transport.InvariantEntropy
variable {Ω : Type*} [MeasurableSpace Ω] {R : Ω → Ω → Prop} {μ ν : Measure Ω}
section EntropySeries

private theorem diagonal_minimum_div_product {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    min a b/(a*b)=1/max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,max_eq_right h]
    field_simp [ha.ne',hb.ne']
  · rw [min_eq_right h,max_eq_left h]
    field_simp [ha.ne',hb.ne']

theorem cold_endpoint_equivalence_finite_entropy_series
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p q : SharedClass R μ ν → ℝ)
    (hp : ∀ i, p i = μ.real (sharedCell i)) (hq : ∀ i, q i = ν.real (sharedCell i))
    (hP : ∀ i, 0 < p i) (hQ : ∀ i, 0 < q i)
    (t₀ : ℝ) (ht₀ : 0 ≤ t₀)
    (π₀ : EntropyCouplings μ ν)
    (hDef : π₀.val = (μ.prod ν).withDensity (fun z => ENNReal.ofReal
      (residualDensity p q (fun i => min (p i) (q i)) t₀ z+
        diagonalDensity p q (fun i => min (p i) (q i)) z))) :
    probabilityRelativeEntropy π₀.val (μ.prod ν) ≠ ∞ ↔
      (∑' i, ENNReal.ofReal (min (p i) (q i)*Real.log (1/max (p i) (q i)))) ≠ ∞ := by
  let P := μ.prod ν
  let U := positiveClassBand (R:=R) μ ν
  let m (i : SharedClass R μ ν) := min (p i) (q i)
  let b (z : Ω×Ω) := residualDensity p q m t₀ z+diagonalDensity p q m z
  let K (z : Ω×Ω) := ENNReal.ofReal (entropyConvex (b z))
  let A (z : Ω×Ω) := ENNReal.ofReal (b z*Real.log (b z))
  let v (i : SharedClass R μ ν) := 1/max (p i) (q i)
  have hU := positiveClassBand_measurable h hR μ ν
  have hres := residualDensity_nonnegative_bounded p q m t₀ ht₀ hP hQ
    (fun i => ⟨le_min (hP i).le (hQ i).le,le_rfl⟩)
  have hDp (z : Ω×Ω) : 0 ≤ diagonalDensity p q m z := by
    by_cases hz : z∈U
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
      rw [diagonalDensity_inside_cell h p q m i z hi]
      exact div_nonneg (le_min (hP i).le (hQ i).le) (mul_pos (hP i) (hQ i)).le
    · rw [diagonalDensity_outside_band h p q m z hz]
  have mb : Measurable b := (residualDensity_measurable h hR p q m t₀).add
    (diagonalDensity_measurable h hR p q m)
  have bn (z : Ω×Ω) : 0 ≤ b z := add_nonneg (hres z).1 (hDp z)
  have hi (i : SharedClass R μ ν) (z : Ω×Ω) (hz : z∈sharedCell i ×ˢ sharedCell i) : b z=v i := by
    dsimp [b,v]
    rw [cold_residual_zero_on_shared_band h p q t₀ z (mem_iUnion.mpr ⟨i,hz⟩),zero_add,
      diagonalDensity_inside_cell h p q m i z hz]
    exact diagonal_minimum_div_product (hP i) (hQ i)
  have vb (i : SharedClass R μ ν) : 1 ≤ v i := by
    apply (le_div_iff₀ (lt_max_of_lt_left (hP i))).mpr
    rw [one_mul]
    rw [hp i,hq i]
    exact max_le measureReal_le_one measureReal_le_one
  have hA : (∫⁻ z in U, A z ∂P) =
      ∑' i,ENNReal.ofReal (m i*Real.log (v i)) := by
    rw [lintegral_shared_class_step (μ:=μ) (ν:=ν) h hR P A
      (fun i => ENNReal.ofReal (v i*Real.log (v i)))
      (fun i z hz => by dsimp [A]; rw [hi i z hz])]
    apply tsum_congr
    intro i
    have hc : P (sharedCell i ×ˢ sharedCell i) = ENNReal.ofReal (p i*q i) := by
      rw [hp i,hq i,ENNReal.ofReal_mul measureReal_nonneg,Measure.real_def,Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact Measure.prod_prod _ _
    rw [hc,← ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans (vb i)) (Real.log_nonneg (vb i)))]
    congr 1
    have hV : v i*(p i*q i)=m i := by
      dsimp [v,m]
      rw [← diagonal_minimum_div_product (hP i) (hQ i)]
      exact div_mul_cancel₀ _ (mul_ne_zero (hP i).ne' (hQ i).ne')
    linear_combination Real.log (v i)*hV
  have hKoff : (∫⁻ z in Uᶜ,K z ∂P) ≠ ∞ := by
    let V := max 1 (1/t₀)
    have V1 : 1 ≤ V := le_max_left _ _
    have hK (z : Ω×Ω) (hz : z∈Uᶜ) : K z ≤ ENNReal.ofReal (V*Real.log V+1) := by
      have hb : b z ≤ V := by dsimp [b]; rw [diagonalDensity_outside_band h p q m z hz,add_zero]; exact (hres z).2.trans (le_max_right _ _)
      apply ENNReal.ofReal_le_ofReal
      rcases (bn z).eq_or_lt with hn | hn
      · simp only [← hn,entropyConvex,Real.log_zero,mul_zero,zero_add,sub_zero]
        linarith [mul_nonneg (zero_le_one.trans V1) (Real.log_nonneg V1)]
      · have hl := Real.log_le_log hn hb
        have hs := mul_le_mul hl hb (bn z) (Real.log_nonneg V1)
        dsimp [entropyConvex]
        linarith [hs,bn z]
    have hm : (∫⁻ _ : Ω×Ω in Uᶜ,ENNReal.ofReal (V*Real.log V+1) ∂P) ≠ ∞ := by
      rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    exact ne_top_of_le_ne_top hm (lintegral_mono_ae ((ae_restrict_mem hU.compl).mono hK))
  have hBA : (∫⁻ z, ENNReal.ofReal (b z) ∂P) ≠ ∞ := by
    have hqP : IsProbabilityMeasure π₀.val := ⟨by rw [← Measure.fst_univ,π₀.property.1,measure_univ]⟩
    have he : (∫⁻ z, ENNReal.ofReal (b z) ∂P)=1 := by
      calc
        _ = ∫⁻ z in univ, ENNReal.ofReal (b z) ∂P := by rw [Measure.restrict_univ]
        _ = π₀.val univ := by rw [← withDensity_apply _ MeasurableSet.univ,hDef]
        _ = 1 := measure_univ
    rw [he]
    exact ENNReal.one_ne_top
  have hUpper : (∫⁻ z in U,K z ∂P) ≤ ∫⁻ z in U,A z ∂P := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hU] with z hz
    obtain ⟨i,hi'⟩ := mem_iUnion.mp hz
    apply ENNReal.ofReal_le_ofReal
    have hb : 1 ≤ b z := (hi i z hi').symm ▸ vb i
    dsimp [entropyConvex]
    linarith
  have hLower : (∫⁻ z in U,A z ∂P) ≤ (∫⁻ z in U,K z ∂P)+(∫⁻ z in U,ENNReal.ofReal (b z) ∂P) := by
    have mK : Measurable K := (entropyConvex_continuous.measurable.comp mb).ennreal_ofReal
    rw [← lintegral_add_left mK]
    apply lintegral_mono
    intro z
    dsimp only [A,K]
    have hφ : 0 ≤ entropyConvex (b z) := entropy_log_term_nonneg _ (bn z)
    rw [← ENNReal.ofReal_add hφ (bn z)]
    exact ENNReal.ofReal_le_ofReal (by dsimp [entropyConvex]; linarith)
  have hf : (∫⁻ z in U,ENNReal.ofReal (b z) ∂P) ≠ ∞ :=
    ne_top_of_le_ne_top hBA (lintegral_mono' Measure.restrict_le_self le_rfl)
  rw [hDef,entropy_of_withDensity_real P b mb bn]
  change (∫⁻ z,K z ∂P) ≠ ∞ ↔ _
  rw [← lintegral_add_compl K hU,ENNReal.add_ne_top]
  change ((∫⁻ z in U,K z ∂P) ≠ ∞ ∧ (∫⁻ z in Uᶜ,K z ∂P) ≠ ∞) ↔
    (∑' i,ENNReal.ofReal (m i*Real.log (v i))) ≠ ∞
  rw [← hA]
  exact ⟨fun hK => ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hK.1,hf⟩) hLower,
    fun hA => ⟨ne_top_of_le_ne_top hA hUpper,hKoff⟩⟩

#print axioms cold_endpoint_equivalence_finite_entropy_series
end EntropySeries

end InvariantsUniversality.Transport.InvariantEntropy

namespace InvariantsUniversality.Transport.InvariantEntropy
variable {Ω : Type*} [MeasurableSpace Ω] {R : Ω → Ω → Prop} {μ ν : Measure Ω}
section ExactColdCells

theorem exact_cold_endpoint_cell_formula
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (p q : SharedClass R μ ν → ℝ)
    (hp : ∀ i, p i = μ.real (sharedCell i)) (hq : ∀ i, q i = ν.real (sharedCell i))
    (hP : ∀ i, 0 < p i) (hQ : ∀ i, 0 < q i) (t : ℝ) (_ht : 0 ≤ t)
    (i j : CellIndex R μ ν) :
    let m (i : SharedClass R μ ν) := min (p i) (q i)
    let b (z : Ω×Ω) := residualDensity p q m t z+diagonalDensity p q m z
    let π := (μ.prod ν).withDensity (fun z => ENNReal.ofReal (b z))
    π.restrict (fullCell i ×ˢ fullCell j) =
      ENNReal.ofReal (physicalCellMass m t i j) •
        (ProbabilityTheory.cond μ (fullCell i)).prod (ProbabilityTheory.cond ν (fullCell j)) := by
  let m (i : SharedClass R μ ν) := min (p i) (q i)
  let b (z : Ω×Ω) := residualDensity p q m t z+diagonalDensity p q m z
  let C := fullCell i ×ˢ fullCell j
  let P := μ.prod ν
  let D : ℝ :=
    match i with
    | none => 0
    | some i' => if j=some i' then m i'/(p i'*q i') else 0
  let v := retainedRatio p m i*retainedRatio q m j/t+D
  have hc : MeasurableSet C := (fullCell_measurable h hR i).prod (fullCell_measurable h hR j)
  have hi : retainedRatio p m i*μ.real (fullCell i) = remainingCellMass μ m i := by
    cases i with
    | none => simp [retainedRatio,remainingCellMass]
    | some ii =>
      change (p ii-m ii)/p ii*μ.real (sharedCell ii)=μ.real (sharedCell ii)-m ii
      rw [← hp ii]
      exact div_mul_cancel₀ _ (hP ii).ne'
  have hj : retainedRatio q m j*ν.real (fullCell j) = remainingCellMass ν m j := by
    cases j with
    | none => simp [retainedRatio,remainingCellMass]
    | some jj =>
      change (q jj-m jj)/q jj*ν.real (sharedCell jj)=ν.real (sharedCell jj)-m jj
      rw [← hq jj]
      exact div_mul_cancel₀ _ (hQ jj).ne'
  have hd : D*(μ.real (fullCell i)*ν.real (fullCell j)) = sharedDiagonalMass m i j := by
    cases i with
    | none => simp [D,sharedDiagonalMass]
    | some ii =>
      dsimp only [D,sharedDiagonalMass]
      by_cases hh : j=some ii
      · rw [ite_eq_left hh,ite_eq_left hh,hh]
        change m ii/(p ii*q ii)*(μ.real (sharedCell ii)*ν.real (sharedCell ii))=m ii
        rw [← hp ii,← hq ii]
        exact div_mul_cancel₀ _ (mul_ne_zero (hP ii).ne' (hQ ii).ne')
      · rw [ite_eq_right hh,ite_eq_right hh,zero_mul]
  have hV : v*(μ.real (fullCell i)*ν.real (fullCell j))=physicalCellMass m t i j := by
    unfold v physicalCellMass
    rw [add_mul,hd]
    congr 1
    calc
      _ = (retainedRatio p m i*μ.real (fullCell i))*(retainedRatio q m j*ν.real (fullCell j))/t := by ring
      _ = _ := by rw [hi,hj]
  have hConst (z : Ω×Ω) (hz : z∈C) : b z=v := by
    have hxi := (fullCell_code h i z.1).mpr hz.1
    have hyj := (fullCell_code h j z.2).mpr hz.2
    unfold b v residualDensity diagonalDensity
    rw [hxi,hyj]
    rfl
  have eq : (fun z => ENNReal.ofReal (b z)) =ᵐ[P.restrict C] (fun _ => ENNReal.ofReal v) :=
    (ae_restrict_mem hc).mono fun z hz => congrArg ENNReal.ofReal (hConst z hz)
  change ((P.withDensity fun z => ENNReal.ofReal (b z)).restrict C) = _
  rw [restrict_withDensity hc,withDensity_congr_ae eq,withDensity_const,conditional_rectangle_measure,
    ProbabilityTheory.cond,smul_smul]
  change ENNReal.ofReal v • P.restrict C =
    (ENNReal.ofReal (physicalCellMass m t i j)*(P C)⁻¹) • P.restrict C
  by_cases hn : P C = 0
  · have hZ : P.restrict C = 0 := Measure.restrict_eq_zero.mpr hn
    simp [hZ]
  · have hM : ENNReal.ofReal (physicalCellMass m t i j) = ENNReal.ofReal v*P C := by
      rw [← hV,mul_comm v,ENNReal.ofReal_mul (mul_nonneg measureReal_nonneg measureReal_nonneg),
        ENNReal.ofReal_mul measureReal_nonneg,Measure.real_def,Measure.real_def,
        ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _),mul_comm]
      rw [show P C = μ (fullCell i)*ν (fullCell j) from Measure.prod_prod (fullCell i) (fullCell j)]
    rw [hM,← div_eq_mul_inv,ENNReal.mul_div_cancel_right hn (measure_ne_top _ _)]

#print axioms exact_cold_endpoint_cell_formula
end ExactColdCells

end InvariantsUniversality.Transport.InvariantEntropy

namespace InvariantsUniversality.Transport.InvariantEntropy

variable {Ω : Type*} [F : MeasurableSpace Ω] {R : Ω → Ω → Prop}

/-- The attained-event consequence of Jaffe's original strong duality.
It asks this for every pair of probability priors on the original measurable space. -/
abbrev Subfield (F : MeasurableSpace Ω) := {H : MeasurableSpace Ω // H ≤ F}

def allPriorsAttainedStrongEquivalenceDual (R : Ω → Ω → Prop) (H : Subfield F) : Prop :=
  ∀ (μ ν : @ProbabilityMeasure Ω F),
    ∃ S : Set Ω, @MeasurableSet Ω H.val S ∧ ENNReal.ofReal |μ.val.real S-ν.val.real S| =
      physicalTransportValue μ.val ν.val (equivalenceCost R)

/-- Jaffe's original attained max/min for every pair of priors on the
prescribed subfield. The minimum is over all physical couplings. -/
def allPriorsOriginalJaffeStrongDual (R : Ω → Ω → Prop) (H : Subfield F) : Prop :=
  ∀ (μ ν : @ProbabilityMeasure Ω F),
    ∃ v : ℝ≥0∞,
      IsGreatest {w | ∃ S : Set Ω, @MeasurableSet Ω H.val S ∧
        w = ENNReal.ofReal |μ.val.real S-ν.val.real S|} v ∧
      IsLeast (Set.range (fun ρ : EntropyCouplings μ.val ν.val =>
        1-ρ.val {z : Ω×Ω | R z.1 z.2})) v

theorem original_strong_dual_gives_attained_event
    (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2}) (H : Subfield F)
    (hs : allPriorsOriginalJaffeStrongDual R H) :
    allPriorsAttainedStrongEquivalenceDual R H := by
  intro μ ν
  let hμ : IsProbabilityMeasure μ.val := μ.property
  obtain ⟨v,hMax,hMin⟩ := hs μ ν
  obtain ⟨S,hS,hSv⟩ := hMax.1
  have hC (ρ : EntropyCouplings μ.val ν.val) :
      (∫⁻ z,ENNReal.ofReal (equivalenceCost R z) ∂ρ.val) =
        1-ρ.val {z : Ω×Ω | R z.1 z.2} := by
    have hp : IsProbabilityMeasure ρ.val := ⟨by
      rw [← Measure.fst_univ,ρ.property.1,measure_univ]⟩
    let E : Set (Ω×Ω) := {z | R z.1 z.2}
    have e : (fun z => ENNReal.ofReal (equivalenceCost R z)) =
        Eᶜ.indicator (fun _ => 1) := by
      ext z
      by_cases hz : R z.1 z.2 <;> simp [equivalenceCost,E,hz]
    rw [e,lintegral_indicator hR.compl,setLIntegral_const,one_mul,measure_compl hR (measure_ne_top _ _),
      measure_univ]
  refine ⟨S,hS,hSv.symm.trans ?_⟩
  change v = ⨅ ρ : EntropyCouplings μ.val ν.val, ∫⁻ z,ENNReal.ofReal (equivalenceCost R z) ∂ρ.val
  apply le_antisymm
  · apply le_iInf
    intro ρ
    rw [hC]
    exact hMin.2 (Set.mem_range_self ρ)
  · obtain ⟨ρ,hρ⟩ := hMin.1
    exact (iInf_le _ ρ).trans ((hC ρ).trans hρ).le

theorem opposite_saturated_restrictions_cost_one (R : Ω → Ω → Prop)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set Ω) (Am : MeasurableSet A) (hA : ∀ ⦃x y⦄, R x y → (x∈A ↔ y∈A))
    (hP : P A ≠ 0) (hQ : P Aᶜ ≠ 0) :
    physicalTransportValue (ProbabilityTheory.cond P A) (ProbabilityTheory.cond P Aᶜ)
      (equivalenceCost R) = 1 := by
  let P1 := ProbabilityTheory.cond P A
  let P2 := ProbabilityTheory.cond P Aᶜ
  have iP : IsProbabilityMeasure P1 := cond_isProbabilityMeasure hP
  have iQ : IsProbabilityMeasure P2 := cond_isProbabilityMeasure hQ
  have h1 : P1 Aᶜ = 0 := by
    change ProbabilityTheory.cond P A Aᶜ = 0
    rw [cond_apply Am,inter_compl_self,measure_empty,mul_zero]
  have h2 : P2 A = 0 := by
    change ProbabilityTheory.cond P Aᶜ A = 0
    rw [cond_apply Am.compl,compl_inter_self,measure_empty,mul_zero]
  have hAll (p : EntropyCouplings P1 P2) : ∫⁻ z,ENNReal.ofReal (equivalenceCost R z) ∂p.val = 1 := by
    have hpro : IsProbabilityMeasure p.val := ⟨by rw [← Measure.fst_univ,p.property.1,measure_univ]⟩
    have hx : ∀ᵐ z ∂p.val, z.1∈A := by
      apply ae_iff.mpr
      change p.val (Prod.fst ⁻¹' Aᶜ) = 0
      rw [← Measure.fst_apply Am.compl,p.property.1,h1]
    have hy : ∀ᵐ z ∂p.val, z.2∉A := by
      apply ae_iff.mpr
      change p.val (Prod.snd ⁻¹' {y | ¬ y∉A}) = 0
      simpa only [not_not,Set.mem_ofPred_eq,Set.ofPred_mem_eq] using
        (show p.val (Prod.snd ⁻¹' A)=0 by rw [← Measure.snd_apply Am,p.property.2,h2])
    have e : (fun z => ENNReal.ofReal (equivalenceCost R z)) =ᵐ[p.val] (fun _ => 1) := by
      filter_upwards [hx,hy] with z hza hzb
      rw [equivalenceCost,ite_eq_right (fun hh => hzb ((hA hh).mp hza)),ENNReal.ofReal_one]
    rw [lintegral_congr_ae e,lintegral_const,measure_univ,mul_one]
  let p : EntropyCouplings P1 P2 := ⟨P1.prod P2,Measure.fst_prod,Measure.snd_prod⟩
  exact le_antisymm ((iInf_le (fun q : EntropyCouplings P1 P2 =>
    ∫⁻ z,ENNReal.ofReal (equivalenceCost R z) ∂q.val) p).trans_eq (hAll p))
    (le_iInf fun q => (hAll q).symm.le)

theorem prescribed_field_saturated_event_version
    (H : Subfield F)
    (hStrong : allPriorsAttainedStrongEquivalenceDual R H)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set Ω) (Am : MeasurableSet A) (hA : ∀ ⦃x y⦄, R x y → (x∈A ↔ y∈A)) :
    ∃ S : Set Ω, @MeasurableSet Ω H.val S ∧ A =ᵐ[P] S := by
  by_cases h1 : P A = 0
  · exact ⟨∅,@MeasurableSet.empty Ω H.val,ae_iff.mpr (by simpa using h1)⟩
  by_cases h2 : P Aᶜ = 0
  · refine ⟨univ,@MeasurableSet.univ Ω H.val,ae_iff.mpr ?_⟩
    change P {x | ¬ ((x∈A)=(x∈Set.univ))}=0
    rw [show {x | ¬ ((x∈A)=(x∈Set.univ))} = Aᶜ by ext x; simp,h2]
  let P1 := ProbabilityTheory.cond P A
  let P2 := ProbabilityTheory.cond P Aᶜ
  have i1 : IsProbabilityMeasure P1 := cond_isProbabilityMeasure h1
  have i2 : IsProbabilityMeasure P2 := cond_isProbabilityMeasure h2
  obtain ⟨S,Sm,hS⟩ := hStrong ⟨P1,i1⟩ ⟨P2,i2⟩
  have hAll := opposite_saturated_restrictions_cost_one R P A Am hA h1 h2
  rw [hAll] at hS
  have hS' := congrArg ENNReal.toReal hS
  change (ENNReal.ofReal |P1.real S-P2.real S|).toReal = (1:ℝ) at hS'
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hS'
  have sub_cases : (P1.real S=1 ∧ P2.real S=0) ∨ (P1.real S=0 ∧ P2.real S=1) := by
    rcases le_total (P2.real S) (P1.real S) with hh | hh
    · rw [abs_of_nonneg (sub_nonneg.mpr hh)] at hS'
      left
      exact ⟨by linarith [measureReal_nonneg (μ:=P2) (s:=S),measureReal_le_one (μ:=P1) (s:=S)],
        by linarith [measureReal_nonneg (μ:=P2) (s:=S),measureReal_le_one (μ:=P1) (s:=S)]⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hh)] at hS'
      right
      exact ⟨by linarith [measureReal_nonneg (μ:=P1) (s:=S),measureReal_le_one (μ:=P2) (s:=S)],
        by linarith [measureReal_nonneg (μ:=P1) (s:=S),measureReal_le_one (μ:=P2) (s:=S)]⟩
  obtain ⟨T,Tm,T1,T2⟩ : ∃ T : Set Ω, @MeasurableSet Ω H.val T ∧ P1.real T=1 ∧ P2.real T=0 := by
    rcases sub_cases with hh|hh
    · exact ⟨S,Sm,hh⟩
    · refine ⟨Sᶜ,Sm.compl,?_,?_⟩
      · rw [measureReal_compl (H.property S Sm),probReal_univ,hh.1,sub_zero]
      · rw [measureReal_compl (H.property S Sm),probReal_univ,hh.2,sub_self]
  have T1' : P1 T=1 := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).mp T1
  have T2' : P2 T=0 := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp T2
  have hZ1 : P (A ∩ Tᶜ)=0 := by
    have h := measure_compl (H.property T Tm) (measure_ne_top P1 T)
    rw [T1',measure_univ,tsub_self] at h
    change ProbabilityTheory.cond P A Tᶜ = 0 at h
    rw [cond_apply Am,mul_eq_zero] at h
    exact h.resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  have hZ2 : P (Aᶜ ∩ T)=0 := by
    change ProbabilityTheory.cond P Aᶜ T = 0 at T2'
    rw [cond_apply Am.compl,mul_eq_zero] at T2'
    exact T2'.resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  refine ⟨T,Tm,ae_iff.mpr ?_⟩
  have hh : {x | ¬ ((x∈A) = (x∈T))} = (A ∩ Tᶜ) ∪ (Aᶜ ∩ T) := by
    ext x
    by_cases hx : x∈A <;> by_cases hy : x∈T <;> simp [hx,hy]
  change P {x | ¬ ((x∈A)=(x∈T))}=0
  rw [hh]
  exact le_antisymm ((measure_union_le _ _).trans_eq (by simp [hZ1,hZ2])) bot_le

#print axioms opposite_saturated_restrictions_cost_one
#print axioms prescribed_field_saturated_event_version
theorem invariant_observable_prescribed_field_version
    (H : Subfield F)
    (hStrong : allPriorsAttainedStrongEquivalenceDual R H)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → ℝ) (hf : invariantObservable R f) :
    ∃ g : Ω → ℝ, @Measurable Ω ℝ H.val _ g ∧ (∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) ∧ f =ᵐ[P] g := by
  obtain ⟨mf,⟨C,hC⟩,hInv⟩ := hf
  let K := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  have fK (x : Ω) : -K ≤ f x ∧ f x ≤ K := by
    have hfK := (hC x).trans (le_max_left _ (0:ℝ))
    rwa [Real.norm_eq_abs,abs_le] at hfK
  have hSet (q : ℚ) : ∃ S : Set Ω, @MeasurableSet Ω H.val S ∧ {x | f x < (q:ℝ)} =ᵐ[P] S :=
    prescribed_field_saturated_event_version H hStrong P _ (measurableSet_lt mf measurable_const)
      (fun _ _ hxy => by change f _ < (q:ℝ) ↔ f _ < (q:ℝ); rw [hInv hxy])
  choose S Sm Seq using hSet
  let a (q : ℚ) : ℝ := min K (max (-K) (q : ℝ))
  let v (q : ℚ) (x : Ω) := if x∈S q then a q else K
  let g (x : Ω) := ⨅ q : ℚ, v q x
  have vB (q : ℚ) (x : Ω) : -K ≤ v q x ∧ v q x ≤ K := by
    unfold v a
    split_ifs
    · exact ⟨le_min (neg_le_self hK) (le_max_left _ _),min_le_left _ _⟩
    · exact ⟨neg_le_self hK,le_rfl⟩
  have bd (x : Ω) : BddBelow (range (fun q : ℚ => v q x)) :=
    ⟨-K,by rintro _ ⟨i,rfl⟩; exact (vB i x).1⟩
  have mg : @Measurable Ω ℝ H.val _ g := .iInf fun q => Measurable.ite (Sm q) measurable_const measurable_const
  refine ⟨g,mg,⟨K,?_⟩,?_⟩
  · intro x
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_ciInf fun q => (vB q x).1,(ciInf_le (bd x) 0).trans (vB 0 x).2⟩
  · filter_upwards [ae_all_iff.2 Seq] with x hx
    have hxq (q : ℚ) : (f x < (q : ℝ)) ↔ x∈S q := Iff.of_eq (hx q)
    apply le_antisymm
    · apply le_ciInf
      intro q
      unfold v
      split_ifs with hq
      · exact le_min (fK x).2 (((hxq q).mpr hq).le.trans (le_max_right _ _))
      · exact (fK x).2
    · by_contra! hlt
      obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn hlt
      have hv : v q x ≤ (q:ℝ) := by
        unfold v a
        rw [ite_eq_left ((hxq q).mp hq1),max_eq_right ((fK x).1.trans hq1.le)]
        exact min_le_right _ _
      exact (not_lt_of_ge ((ciInf_le (bd x) q).trans hv)) hq2

theorem columnPotential_congr_mu_ae (μ : Measure Ω) (c : Ω×Ω → ℝ) (ε : ℝ)
    (f g : Ω → ℝ) (hEq : f =ᵐ[μ] g) :
    columnPotential μ c ε f = columnPotential μ c ε g := by
  funext y
  unfold columnPotential columnPartition
  rw [integral_congr_ae (hEq.mono fun x hx => by rw [hx])]

theorem warm_equivalence_semidual_on_prescribed_field
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    (H : Subfield F)
    (hStrong : allPriorsAttainedStrongEquivalenceDual R H)
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ε : ℝ) (he : 0 < ε) :
    ∃ π : EntropyCouplings μ ν,
      (∀ ρ : EntropyCouplings μ ν, gibbsEnergy (equivalenceCost R) ε π ≤
        gibbsEnergy (equivalenceCost R) ε ρ ∧
        (gibbsEnergy (equivalenceCost R) ε ρ = gibbsEnergy (equivalenceCost R) ε π ↔ ρ=π)) ∧
      IsGreatest {v | ∃ f : Ω → ℝ, @Measurable Ω ℝ H.val _ f ∧
        (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) ∧
        v=(∫ x,f x ∂μ)+(∫ y,columnPotential μ (equivalenceCost R) ε f y ∂ν)}
        (gibbsEnergy (equivalenceCost R) ε π).toReal := by
  obtain ⟨_,_,_,_,π,_,hFin,hMin,hMax⟩  := @warm_equivalence_entropy_exact Ω F R μ ν h hR _ _ ε he
  obtain ⟨f,fi,hv⟩ := hMax.1
  obtain ⟨g,gm,hg,hefg⟩ := invariant_observable_prescribed_field_version H hStrong μ f fi
  have e : columnPotential μ (equivalenceCost R) ε f = columnPotential μ (equivalenceCost R) ε g :=
    columnPotential_congr_mu_ae μ (equivalenceCost R) ε f g hefg
  refine ⟨π,hMin,⟨⟨g,gm,hg,?_⟩,?_⟩⟩
  · rw [← integral_congr_ae hefg,← e]
    exact hv
  · intro v hv
    obtain ⟨u,um,⟨C,hC⟩,hV⟩ := hv
    exact hV.le.trans (semidual_weak_for_finite_objective μ ν π (equivalenceCost R)
      (@equivalenceCost_measurable Ω F R hR) 1 (equivalenceCost_bounds R) ε he u
      (fun _ hs => H.property _ (um hs)) C hC hFin)

#print axioms invariant_observable_prescribed_field_version
#print axioms warm_equivalence_semidual_on_prescribed_field

end InvariantsUniversality.Transport.InvariantEntropy

namespace InvariantsUniversality.Transport.InvariantEntropy
section GenericSlope
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem exact_cold_entropy_slope_from_L1
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : X×Y → ℝ≥0∞)
    (p : ℝ → EntropyCouplings μ ν) (p₀ : EntropyCouplings μ ν)
    (b : ℝ → X×Y → ℝ) (b₀ : X×Y → ℝ)
    (hMb : ∀ e, Measurable (b e)) (hM₀ : Measurable b₀)
    (hI : ∀ᶠ e in 𝓝[>] (0:ℝ), Integrable (b e) (μ.prod ν))
    (hI₀ : Integrable b₀ (μ.prod ν)) (hN₀ : ∀ z, 0 ≤ b₀ z)
    (hN : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ z, 0 ≤ b e z)
    (hDen : ∀ᶠ e in 𝓝[>] (0:ℝ), (p e).val = (μ.prod ν).withDensity (fun z => ENNReal.ofReal (b e z)))
    (hDen₀ : p₀.val = (μ.prod ν).withDensity (fun z => ENNReal.ofReal (b₀ z)))
    (hL : Tendsto (fun e => ∫ z,|b e z-b₀ z| ∂μ.prod ν) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hOpt : ∀ᶠ e in 𝓝[>] (0:ℝ), entropicTransportValue μ ν c (ENNReal.ofReal e) =
      (∫⁻ z,c z ∂(p e).val)+ENNReal.ofReal e*probabilityRelativeEntropy (p e).val (μ.prod ν))
    (hMin : ∀ ρ : EntropyCouplings μ ν, ρ.val ≪ μ.prod ν →
      (∫⁻ z,c z ∂p₀.val) ≤ ∫⁻ z,c z ∂ρ.val)
    (hC : (∫⁻ z,c z ∂p₀.val) ≠ ∞) :
    Tendsto (fun e : ℝ => (entropicTransportValue μ ν c (ENNReal.ofReal e)-(∫⁻ z,c z ∂p₀.val))/
      ENNReal.ofReal e) (𝓝[>] (0:ℝ))
      (𝓝 (probabilityRelativeEntropy p₀.val (μ.prod ν))) := by
  let P := μ.prod ν
  let C := ∫⁻ z,c z ∂p₀.val
  let V (e : ℝ) := entropicTransportValue μ ν c (ENNReal.ofReal e)
  let H (e : ℝ) := probabilityRelativeEntropy (p e).val P
  let T := probabilityRelativeEntropy p₀.val P
  let J (e : ℝ) := (V e-C)/ENNReal.ofReal e
  have eP : ∀ᶠ e : ℝ in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  have hUpper : ∀ᶠ e in 𝓝[>] (0:ℝ), J e ≤ T := by
    filter_upwards [eP] with e he
    have hVE : V e ≤ C+ENNReal.ofReal e*T :=
      iInf_le (fun p : EntropyCouplings μ ν => (∫⁻ z,c z ∂p.val)+
        ENNReal.ofReal e*probabilityRelativeEntropy p.val P) p₀
    have hEV : V e-C ≤ ENNReal.ofReal e*T :=
      tsub_le_iff_right.mpr (by simpa only [add_comm] using hVE)
    change (V e-C)/ENNReal.ofReal e ≤ T
    exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr he).ne' ENNReal.ofReal_ne_top).mpr
      (by simpa only [mul_comm] using hEV)
  have hLower : ∀ᶠ e in 𝓝[>] (0:ℝ), H e ≤ J e := by
    filter_upwards [hOpt,eP,hDen] with e heo he hED
    have hAC : (p e).val ≪ P := hED ▸ withDensity_absolutelyContinuous _ _
    have hl : C+ENNReal.ofReal e*H e ≤ V e := by
      change C+ENNReal.ofReal e*H e ≤ entropicTransportValue μ ν c (ENNReal.ofReal e)
      rw [heo]
      exact add_le_add_left (hMin (p e) hAC) _
    have hM := ENNReal.le_sub_of_add_le_left hC hl
    have hD : (H e*ENNReal.ofReal e)/ENNReal.ofReal e ≤ (V e-C)/ENNReal.ofReal e :=
      by simp only [div_eq_mul_inv]; exact mul_le_mul' (by simpa only [mul_comm] using hM) le_rfl
    rwa [ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr he).ne' ENNReal.ofReal_ne_top] at hD
  have hEqT : T = ∫⁻ z,ENNReal.ofReal (entropyConvex (b₀ z)) ∂P := by
    dsimp only [T]
    rw [hDen₀]
    exact entropy_of_withDensity_real P b₀ hM₀ hN₀
  have hEqE : ∀ᶠ e in 𝓝[>] (0:ℝ), H e = ∫⁻ z,ENNReal.ofReal (entropyConvex (b e z)) ∂P := by
    filter_upwards [hDen,hN] with e he hn
    dsimp only [H]
    rw [he]
    exact entropy_of_withDensity_real P (b e) (hMb e) hn
  change Tendsto J (𝓝[>] (0:ℝ)) (𝓝 T)
  apply tendsto_order.2
  constructor
  · intro a ha
    rw [hEqT] at ha
    have hL' := convex_entropy_lower_bound_eventually_under_density_L1 P (𝓝[>] (0:ℝ))
      b b₀ hMb hM₀ hI₀ hI hL a ha
    filter_upwards [hL',hEqE,hLower] with e h1 h2 h3
    exact (h2 ▸ h1).trans_le h3
  · intro a ha
    exact hUpper.mono fun e he => he.trans_lt ha

#print axioms exact_cold_entropy_slope_from_L1
end GenericSlope
end InvariantsUniversality.Transport.InvariantEntropy

namespace InvariantsUniversality.Transport.InvariantEntropy
open InvariantsUniversality.Transport.EntropyEnvelope

variable {Ω : Type*} [F : MeasurableSpace Ω] {R : Ω → Ω → Prop}

set_option maxHeartbeats 1400000 in
/-- Theorem 13.5.3, geo:t:jaffe-entropy, on an arbitrary measurable space.
The cell identities are restrictions of the actual laws; zero-mass cells
are interpreted as zero. The entropy quotient uses extended nonnegative
values and the positive real temperature. -/
theorem printed_13_5_3_entropy_regularized_equivalence_coupling
    (h : Equivalence R) (hR : MeasurableSet {z : Ω×Ω | R z.1 z.2})
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    let P := μ.prod ν
    let c := equivalenceCost R
    let p (i : SharedClass R μ ν) := μ.real (sharedCell i)
    let q (i : SharedClass R μ ν) := ν.real (sharedCell i)
    let k (ε : ℝ) := Real.exp (1/ε)-1
    let d (ε t : ℝ) (i : SharedClass R μ ν) := diagonalRoot (k ε) (p i) (q i) t
    let m (i : SharedClass R μ ν) := min (p i) (q i)
    let t₀ := 1-(∑' i,m i)
    let I (ε : ℝ) := entropicTransportValue μ ν (fun z => ENNReal.ofReal (c z)) (ENNReal.ofReal ε)
    ∃ (t : ℝ → ℝ) (π : ℝ → EntropyCouplings μ ν) (π₀ : EntropyCouplings μ ν),
    (∀ ε > (0:ℝ),
      0 < t ε ∧ t ε ≤ 1 ∧ t ε+(∑' i,d ε (t ε) i)=1 ∧
      (∀ s > (0:ℝ), s+(∑' i,d ε s i)=1 → s=t ε) ∧
      (∀ i, 0 ≤ d ε (t ε) i ∧ d ε (t ε) i < min (p i) (q i) ∧
        t ε*d ε (t ε) i=k ε*(p i-d ε (t ε) i)*(q i-d ε (t ε) i) ∧
        ∀ a, 0 ≤ a → a < min (p i) (q i) →
          t ε*a=k ε*(p i-a)*(q i-a) → a=d ε (t ε) i) ∧
      (π ε).val = P.withDensity
        (fun z => ENNReal.ofReal (mainDensity (R:=R) (k ε) (t ε) p q (d ε (t ε)) z)) ∧
      (∀ i j : CellIndex R μ ν, (π ε).val.restrict (fullCell i ×ˢ fullCell j) =
        ENNReal.ofReal (physicalCellMass (d ε (t ε)) (t ε) i j) •
          (ProbabilityTheory.cond μ (fullCell i)).prod (ProbabilityTheory.cond ν (fullCell j))) ∧
      I ε = gibbsEnergy c ε (π ε) ∧
      (∀ ρ : EntropyCouplings μ ν, I ε ≤ gibbsEnergy c ε ρ ∧
        (gibbsEnergy c ε ρ = I ε ↔ ρ=π ε)) ∧
      IsGreatest {v | ∃ f : Ω → ℝ, invariantObservable R f ∧
        v=(∫ x,f x ∂μ)+(∫ y,columnPotential μ c ε f y ∂ν)} (I ε).toReal ∧
      (∀ (H : Subfield F), allPriorsOriginalJaffeStrongDual R H →
        IsGreatest {v | ∃ f : Ω → ℝ, @Measurable Ω ℝ H.val _ f ∧
          (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) ∧
          v=(∫ x,f x ∂μ)+(∫ y,columnPotential μ c ε f y ∂ν)} (I ε).toReal)) ∧
    0 ≤ t₀ ∧ π₀.val = P.withDensity (fun z =>
      ENNReal.ofReal (residualDensity p q m t₀ z+diagonalDensity p q m z)) ∧
    (∀ i j : CellIndex R μ ν, π₀.val.restrict (fullCell i ×ˢ fullCell j) =
      ENNReal.ofReal (physicalCellMass m t₀ i j) •
        (ProbabilityTheory.cond μ (fullCell i)).prod (ProbabilityTheory.cond ν (fullCell j))) ∧
    (∀ δ > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ S : Set (Ω×Ω), MeasurableSet S →
      |(π ε).val.real S-π₀.val.real S|<δ) ∧
    (∫⁻ z,ENNReal.ofReal (c z) ∂π₀.val) = ENNReal.ofReal t₀ ∧
    Tendsto I (𝓝[>] (0:ℝ)) (𝓝 (ENNReal.ofReal t₀)) ∧
    Tendsto (fun ε : ℝ => (I ε-ENNReal.ofReal t₀)/ENNReal.ofReal ε)
      (𝓝[>] (0:ℝ)) (𝓝 (probabilityRelativeEntropy π₀.val P)) ∧
    (probabilityRelativeEntropy π₀.val P ≠ ∞ ↔
      (∑' i,ENNReal.ofReal (m i*Real.log (1/max (p i) (q i))))≠∞) := by
  let P := μ.prod ν
  let c := equivalenceCost R
  let p (i : SharedClass R μ ν) := μ.real (sharedCell i)
  let q (i : SharedClass R μ ν) := ν.real (sharedCell i)
  let k (ε : ℝ) := Real.exp (1/ε)-1
  let d (ε t : ℝ) (i : SharedClass R μ ν) := diagonalRoot (k ε) (p i) (q i) t
  let m (i : SharedClass R μ ν) := min (p i) (q i)
  let t₀ := 1-(∑' i,m i)
  let CE (z : Ω×Ω) := ENNReal.ofReal (c z)
  let I (ε : ℝ) := entropicTransportValue μ ν CE (ENNReal.ofReal ε)
  have wp (ε : ℝ) (he : 0 < ε) := warm_equivalence_entropy_exact (μ:=μ) (ν:=ν) h hR ε he
  choose tPos htP ht1 htB πPos hLaw hHf hOpt hSemi using wp
  let fallback : EntropyCouplings μ ν := ⟨P,Measure.fst_prod,Measure.snd_prod⟩
  let t (ε : ℝ) := if he : 0 < ε then tPos ε he else 1
  let π (ε : ℝ) := if he : 0 < ε then πPos ε he else fallback
  have heT (ε : ℝ) (he : 0 < ε) : t ε=tPos ε he := dite_eq_left he
  have heπ (ε : ℝ) (he : 0 < ε) : π ε=πPos ε he := dite_eq_left he
  let b (ε : ℝ) := mainDensity (R:=R) (k ε) (t ε) p q (d ε (t ε))
  let b₀ (z : Ω×Ω) := residualDensity p q m t₀ z+diagonalDensity p q m z
  let Q := P.withDensity (fun z => ENNReal.ofReal (b₀ z))
  have hP (i : SharedClass R μ ν) : 0 < p i := ENNReal.toReal_pos i.property.ne' (measure_ne_top _ _)
  have hQ (i : SharedClass R μ ν) : 0 < q i := ENNReal.toReal_pos i.val.property.ne' (measure_ne_top _ _)
  have pS := sharedCell_masses (μ:=μ) (ν:=ν) h hR μ
  have ms : Summable m := pS.1.of_nonneg_of_le (fun i => le_min (hP i).le (hQ i).le) (fun _ => min_le_left _ _)
  have t₀n : 0 ≤ t₀ := sub_nonneg.mpr ((ms.tsum_le_tsum (fun _ => min_le_left _ _) pS.1).trans pS.2)
  have kPos (ε : ℝ) (he : 0 < ε) : 0 < k ε := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have kLim : Tendsto k (𝓝[>] (0:ℝ)) atTop := by
    have hE : Tendsto (fun ε : ℝ => Real.exp (1/ε)) (𝓝[>] (0:ℝ)) atTop := by
      simpa only [Function.comp_def,one_div] using Real.tendsto_exp_atTop.comp tendsto_inv_nhdsGT_zero
    exact hE.atTop_add (tendsto_const_nhds (x:=(-1 : ℝ)))
  have eP : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  have et : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < t ε ∧ t ε ≤ 1 :=
    eP.mono fun ε he => by rw [heT ε he]; exact ⟨htP ε he,ht1 ε he⟩
  have eB : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), t ε + (∑' i,diagonalRoot (k ε) (p i) (q i) (t ε))=1 :=
    eP.mono fun ε he => by rw [heT ε he]; exact htB ε he
  have hShape (ε : ℝ) (he : 0 < ε) : (π ε).val = P.withDensity (fun z => ENNReal.ofReal (b ε z)) := by
    rw [heπ ε he]
    change _ = P.withDensity (fun z => ENNReal.ofReal (mainDensity (R:=R) (k ε) (t ε) p q (d ε (t ε)) z))
    rw [heT ε he]
    exact hLaw ε he
  have hMin (ε : ℝ) (he : 0 < ε) (ρ : EntropyCouplings μ ν) :
      gibbsEnergy c ε (π ε) ≤ gibbsEnergy c ε ρ ∧
      (gibbsEnergy c ε ρ=gibbsEnergy c ε (π ε) ↔ ρ=π ε) := by
    rw [heπ ε he]
    exact hOpt ε he ρ
  have hIE (ε : ℝ) (he : 0 < ε) : I ε = gibbsEnergy c ε (π ε) :=
    le_antisymm (iInf_le _ (π ε)) (le_iInf fun ρ => (hMin ε he ρ).1)
  obtain ⟨Q1,Q2,qAc,hTV,hL1⟩ := cold_physical_law_and_uniform_TV h hR k t kLim et p q
    (fun _ => rfl) (fun _ => rfl) hP hQ eB
  let π₀ : EntropyCouplings μ ν := ⟨Q,Q1,Q2⟩
  obtain ⟨cCost,cAC⟩ := cold_explicit_law_attains_ac_minimum h hR π₀ p q (fun _ => rfl) (fun _ => rfl)
    hP hQ rfl
  have hM₀ : Measurable b₀ := (residualDensity_measurable h hR p q m t₀).add (diagonalDensity_measurable h hR p q m)
  have b₀N (z : Ω×Ω) : 0 ≤ b₀ z := by
    have rh := residualDensity_nonnegative_bounded p q m t₀ t₀n hP hQ
      (fun i => ⟨le_min (hP i).le (hQ i).le,le_rfl⟩) z
    have dh : 0 ≤ diagonalDensity p q m z := by
      by_cases hz : z∈positiveClassBand (R:=R) μ ν
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
        rw [diagonalDensity_inside_cell h p q m i z hi]
        exact div_nonneg (le_min (hP i).le (hQ i).le) (mul_pos (hP i) (hQ i)).le
      · rw [diagonalDensity_outside_band h p q m z hz]
    exact add_nonneg rh.1 dh
  have b₀I : Integrable b₀ P := by
    have hQprob : IsProbabilityMeasure Q := ⟨by rw [← Measure.fst_univ,Q1,measure_univ]⟩
    have hF : (∫⁻ z,ENNReal.ofReal (b₀ z) ∂P) ≠ ∞ := by
      have h := measure_ne_top Q univ
      change (P.withDensity (fun z => ENNReal.ofReal (b₀ z))) univ ≠ ∞ at h
      rwa [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
    exact (integrable_toReal_of_lintegral_ne_top hM₀.ennreal_ofReal.aemeasurable hF).congr
      (Eventually.of_forall fun z => ENNReal.toReal_ofReal (b₀N z))
  have hbM (ε : ℝ) : Measurable (b ε) := mainDensity_measurable h hR (k ε) (t ε) p q (d ε (t ε))
  have eBdata : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), Integrable (b ε) P ∧ ∀ z,0 ≤ b ε z := by
    filter_upwards [eP,et] with ε he hT
    have hd (i : SharedClass R μ ν) := diagonalRoot_exact (k ε) (p i) (q i) (t ε) (kPos ε he) (hP i) (hQ i) hT.1.le
    have hlt (i : SharedClass R μ ν) := diagonalRoot_lt_min (k ε) (p i) (q i) (t ε) (kPos ε he) (hP i) (hQ i) hT.1
    have hbd := mainDensity_bounded (k ε) (t ε) (kPos ε he).le hT.1 p q (d ε (t ε)) hP hQ
      (fun i => ⟨(hd i).1.le,(hlt i).trans_le (min_le_left _ _)⟩)
      (fun i => ⟨(hd i).1.le,(hlt i).trans_le (min_le_right _ _)⟩)
    refine ⟨Integrable.of_bound (hbM ε).aestronglyMeasurable ((1+k ε)/t ε) (Eventually.of_forall fun z => ?_),
      fun z => (hbd z).1.le⟩
    rw [Real.norm_eq_abs,abs_of_nonneg (hbd z).1.le]
    exact (hbd z).2
  have hCfin : (∫⁻ z,CE z ∂P) ≠ ∞ := by
    apply ne_top_of_le_ne_top ENNReal.one_ne_top
    calc
      _ ≤ ∫⁻ _ : Ω×Ω,(1:ℝ≥0∞) ∂P := lintegral_mono fun z => by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (equivalenceCost_bounds R z).2
      _ = 1 := by simp [P]
  have hIlim : Tendsto I (𝓝[>] (0:ℝ)) (𝓝 (ENNReal.ofReal t₀)) := by
    have hOf : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ≥0∞)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · simpa only [ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
      · exact eP.mono fun ε hε => ENNReal.ofReal_pos.mpr hε
    have hz : ∀ᵐ z ∂P, CE z ≠ ∞ := Eventually.of_forall fun _ => ENNReal.ofReal_ne_top
    rw [← cAC]
    exact (entropicTransportValue_cold_limit_actual μ ν CE (equivalenceCost_measurable hR).ennreal_ofReal hCfin hz).comp hOf
  have hSlope := exact_cold_entropy_slope_from_L1 μ ν CE π π₀ b b₀ hbM hM₀
    (eBdata.mono fun _ h => h.1) b₀I b₀N (eBdata.mono fun _ h => h.2)
    (eP.mono hShape) rfl hL1 (eP.mono hIE)
    (fun ρ hAc => cCost.trans_le (cAC.symm.trans_le (iInf_le
      (fun p : {q : EntropyCouplings μ ν // q.val ≪ P} => ∫⁻ z,CE z ∂p.val.val) ⟨ρ,hAc⟩)))
    (cCost.symm ▸ ENNReal.ofReal_ne_top)
  change Tendsto (fun ε : ℝ => (I ε-∫⁻ z,CE z ∂π₀.val)/ENNReal.ofReal ε) (𝓝[>] (0:ℝ))
    (𝓝 (probabilityRelativeEntropy π₀.val P)) at hSlope
  rw [cCost] at hSlope
  refine ⟨t,π,π₀,?_,t₀n,rfl,?_,?_,cCost,hIlim,hSlope,?_⟩
  · intro ε he
    have hT : 0 < t ε := by rw [heT ε he]; exact htP ε he
    have hT1 : t ε ≤ 1 := by rw [heT ε he]; exact ht1 ε he
    have hBT : t ε+(∑' i,d ε (t ε) i)=1 := by
      change t ε+(∑' i,diagonalRoot (k ε) (p i) (q i) (t ε))=1
      rw [heT ε he]
      exact htB ε he
    have hD (i : SharedClass R μ ν) := diagonalRoot_exact (k ε) (p i) (q i) (t ε) (kPos ε he) (hP i) (hQ i) hT.le
    have hDl (i : SharedClass R μ ν) := diagonalRoot_lt_min (k ε) (p i) (q i) (t ε) (kPos ε he) (hP i) (hQ i) hT
    refine ⟨hT,hT1,hBT,?_,?_,hShape ε he,?_,hIE ε he,?_,?_,?_⟩
    · intro s hs hBs
      exact scalar_balance_strict_unique (k ε) (kPos ε he) p q hP hQ pS.1 pS.2 hs hT hBs hBT
    · intro i
      exact ⟨(hD i).1.le,hDl i,(hD i).2.2,
        fun a ha ha' hE => diagonalRoot_unique (k ε) (p i) (q i) (t ε) (kPos ε he) (hP i) (hQ i) hT a ha ha'.le hE⟩
    · intro i j
      rw [hShape ε he]
      exact exact_temperature_cell_formula h hR (k ε) (t ε) (kPos ε he).le hT p q (d ε (t ε))
        (fun _ => rfl) (fun _ => rfl) hP hQ
        (fun i => ⟨(hD i).1.le,(hDl i).trans_le (min_le_left _ _)⟩)
        (fun i => ⟨(hD i).1.le,(hDl i).trans_le (min_le_right _ _)⟩) (fun i => (hD i).2.2) i j
    · intro ρ
      change I ε ≤ gibbsEnergy c ε ρ ∧ (gibbsEnergy c ε ρ=I ε ↔ ρ=π ε)
      rw [hIE ε he]
      exact hMin ε he ρ
    · change IsGreatest _ (I ε).toReal
      rw [hIE ε he,heπ ε he]
      exact hSemi ε he
    · intro H hStrong
      obtain ⟨r,hr,hRMax⟩ := warm_equivalence_semidual_on_prescribed_field h hR H
        (original_strong_dual_gives_attained_event hR H hStrong) μ ν ε he
      have e : gibbsEnergy c ε r=gibbsEnergy c ε (π ε) :=
        le_antisymm (hr (π ε)).1 (hMin ε he r).1
      change IsGreatest _ (I ε).toReal
      rw [hIE ε he,← e]
      exact hRMax
  · intro i j
    exact exact_cold_endpoint_cell_formula h hR p q (fun _ => rfl) (fun _ => rfl) hP hQ t₀ t₀n i j
  · intro δ hδ
    filter_upwards [hTV δ hδ,eP] with ε hx he S hS
    rw [hShape ε he]
    exact hx S hS
  · exact cold_endpoint_equivalence_finite_entropy_series h hR p q (fun _ => rfl) (fun _ => rfl)
      hP hQ t₀ t₀n π₀ rfl

#print axioms printed_13_5_3_entropy_regularized_equivalence_coupling
end InvariantsUniversality.Transport.InvariantEntropy
