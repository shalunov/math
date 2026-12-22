/-
A stock Lean 4.35.0 no-kernel conditional reading layer. The rational RN
construction uses Mathlib's Apache-2 MeasurableStieltjes API, following the
conditional-CDF and quantile constructions of Rémy Degenne and Gaëtan Serré.
No Mathlib source alteration or kernel imports.
-/
module
public import Mathlib.Probability.Kernel.Disintegration.MeasurableStieltjes
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

public section
open scoped Classical ENNReal Topology MeasureTheory
open MeasureTheory Set Filter Function ProbabilityTheory

namespace InvariantsUniversality.Transport.ConditionalRead

variable {A : Type*} [MeasurableSpace A]

/-- Left marginal of the part below a real threshold. -/
noncomputable def lowerPart (ρ : Measure (A × ℝ)) (q : ℚ) : Measure A :=
  (ρ.restrict (univ ×ˢ Iic (q : ℝ))).fst

theorem lowerPart_apply (ρ : Measure (A × ℝ)) (q : ℚ) {s : Set A} (hs : MeasurableSet s) :
    lowerPart ρ q s = ρ (s ×ˢ Iic (q : ℝ)) := by
  rw [lowerPart, Measure.fst_apply hs, Measure.restrict_apply' (MeasurableSet.univ.prod measurableSet_Iic),
    univ_prod, Set.prod_eq]

theorem lowerPart_le_fst (ρ : Measure (A × ℝ)) (q : ℚ) :
    lowerPart ρ q ≤ ρ.fst :=
  Measure.fst_mono Measure.restrict_le_self

private instance lowerPart_finite (ρ : Measure (A × ℝ)) [IsFiniteMeasure ρ] (q : ℚ) :
    IsFiniteMeasure (lowerPart ρ q) :=
  isFiniteMeasure_of_le _ (lowerPart_le_fst ρ q)

noncomputable def raw (ρ : Measure (A × ℝ)) (q : ℚ) : A → ℝ≥0∞ :=
  (lowerPart ρ q).rnDeriv ρ.fst

theorem measurable_raw (ρ : Measure (A × ℝ)) (q : ℚ) : Measurable (raw ρ q) :=
  Measure.measurable_rnDeriv _ _

theorem setLIntegral_raw (ρ : Measure (A × ℝ)) [IsFiniteMeasure ρ] (q : ℚ) {s : Set A}
    (hs : MeasurableSet s) : (∫⁻ a in s, raw ρ q a ∂ρ.fst) = ρ (s ×ˢ Iic (q : ℝ)) := by
  rw [raw, Measure.setLIntegral_rnDeriv' (Measure.absolutelyContinuous_of_le (lowerPart_le_fst ρ q)) hs,
    lowerPart_apply ρ q hs]

theorem ae_mono_raw (ρ : Measure (A × ℝ)) [IsFiniteMeasure ρ] :
    ∀ᵐ a ∂ρ.fst, Monotone (fun q => raw ρ q a) := by
  simp_rw [Monotone, ae_all_iff]
  intro q r hqr
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_raw _ _) (fun s hs _ => ?_)
  rw [setLIntegral_raw ρ q hs, setLIntegral_raw ρ r hs]
  exact measure_mono (prod_mono subset_rfl (Iic_subset_Iic.mpr (by exact_mod_cast hqr)))

theorem ae_raw_le_one (ρ : Measure (A × ℝ)) [IsFiniteMeasure ρ] :
    ∀ᵐ a ∂ρ.fst, ∀ q : ℚ, raw ρ q a ≤ 1 := by
  rw [ae_all_iff]
  intro q
  exact Measure.rnDeriv_le_one_of_le (lowerPart_le_fst ρ q)

noncomputable def fixed (ρ : Measure (A × ℝ)) (q : ℚ) (a : A) : ℝ≥0∞ :=
  if Monotone (fun r => raw ρ r a) ∧ (∀ r, raw ρ r a ≤ 1) then raw ρ q a else 0

theorem measurable_fixed (ρ : Measure (A × ℝ)) (q : ℚ) : Measurable (fixed ρ q) := by
  apply Measurable.ite _ (measurable_raw ρ q) measurable_const
  have h : {a | Monotone (fun r => raw ρ r a) ∧ (∀ r, raw ρ r a ≤ 1)} =
      (⋂ r : ℚ, ⋂ t : ℚ, ⋂ (_ : r ≤ t), {a | raw ρ r a ≤ raw ρ t a}) ∩
      (⋂ r : ℚ, {a | raw ρ r a ≤ 1}) := by
    ext a
    simp [Monotone]
  rw [h]
  exact (MeasurableSet.iInter fun r : ℚ => MeasurableSet.iInter fun t : ℚ =>
    MeasurableSet.iInter fun (_ : r ≤ t) => measurableSet_le (measurable_raw ρ r) (measurable_raw ρ t)).inter
    (MeasurableSet.iInter fun r : ℚ => measurableSet_le (measurable_raw ρ r) (measurable_const (a := (1 : ℝ≥0∞))))

theorem fixed_mono (ρ : Measure (A × ℝ)) : Monotone (fixed ρ) := by
  intro q r hqr a
  unfold fixed
  split_ifs with h
  · exact h.1 hqr
  · exact le_rfl

theorem fixed_le_one (ρ : Measure (A × ℝ)) (q : ℚ) (a : A) : fixed ρ q a ≤ 1 := by
  unfold fixed
  split_ifs with h
  · exact h.2 q
  · simp

theorem fixed_ae_eq_raw (ρ : Measure (A × ℝ)) [IsFiniteMeasure ρ] (q : ℚ) :
    fixed ρ q =ᵐ[ρ.fst] raw ρ q := by
  filter_upwards [ae_mono_raw ρ, ae_raw_le_one ρ] with a ha hq using ite_eq_left ⟨ha,hq⟩

theorem setLIntegral_fixed (ρ : Measure (A × ℝ)) [IsFiniteMeasure ρ] (q : ℚ) {s : Set A}
    (hs : MeasurableSet s) : (∫⁻ a in s, fixed ρ q a ∂ρ.fst) = ρ (s ×ˢ Iic (q : ℝ)) := by
  rw [lintegral_congr_ae (ae_restrict_of_ae (fixed_ae_eq_raw ρ q)), setLIntegral_raw ρ q hs]


private theorem fixed_int_fin (ρ : Measure (A × ℝ)) [IsFiniteMeasure ρ] (q : ℚ) (s : Set A) :
    (∫⁻ a in s, fixed ρ q a ∂ρ.fst) ≠ ∞ :=
  ne_of_lt ((lintegral_mono (fixed_le_one ρ q)).trans_lt (by simp))

theorem ae_iSup_fixed (ρ : Measure (A × ℝ)) [IsFiniteMeasure ρ] :
    ∀ᵐ a ∂ρ.fst, (⨆ q : ℚ, fixed ρ q a) = 1 := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (Measurable.iSup fun q => measurable_fixed ρ q) measurable_const (fun s hs _ => ?_)
  rw [lintegral_iSup_directed_of_measurable (measurable_fixed ρ) (fixed_mono ρ).directed_le]
  simp_rw [setLIntegral_fixed ρ _ hs]
  have h (q : ℚ) : Monotone (fun r : ℚ => s ×ˢ Iic (r : ℝ)) :=
    fun i j hij => prod_mono subset_rfl (Iic_subset_Iic.mpr (by exact_mod_cast hij))
  rw [← (h 0).measure_iUnion]
  simp only [← prod_iUnion, Real.iUnion_Iic_rat, prod_univ, lintegral_const, one_mul,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.fst_apply hs]

theorem ae_iInf_fixed (ρ : Measure (A × ℝ)) [IsFiniteMeasure ρ] :
    ∀ᵐ a ∂ρ.fst, (⨅ q : ℚ, fixed ρ q a) = 0 := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (Measurable.iInf fun q => measurable_fixed ρ q) measurable_const (fun s hs _ => ?_)
  by_cases hμ : ρ.fst.restrict s = 0
  · simp [hμ]
  rw [lintegral_iInf_directed_of_measurable hμ (measurable_fixed ρ) (fun q => fixed_int_fin ρ q s)
    (fixed_mono ρ).directed_ge]
  simp_rw [setLIntegral_fixed ρ _ hs]
  have h : Monotone (fun r : ℚ => s ×ˢ Iic (r : ℝ)) :=
    fun i j hij => prod_mono subset_rfl (Iic_subset_Iic.mpr (by exact_mod_cast hij))
  rw [← h.measure_iInter (fun q => (hs.prod measurableSet_Iic).nullMeasurableSet)
    ⟨0,measure_ne_top _ _⟩]
  simp only [← prod_iInter, Real.iInter_Iic_rat, prod_empty, measure_empty, lintegral_zero]

theorem ae_iInf_fixed_gt (ρ : Measure (A × ℝ)) [IsFiniteMeasure ρ] (q : ℚ) :
    ∀ᵐ a ∂ρ.fst, (⨅ r : Ioi q, fixed ρ r a) = fixed ρ q a := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (Measurable.iInf fun r : Ioi q => measurable_fixed ρ r) (measurable_fixed ρ q) (fun s hs _ => ?_)
  by_cases hμ : ρ.fst.restrict s = 0
  · simp [hμ]
  let f (r : Ioi q) := fixed ρ (r : ℚ)
  have hmon : Monotone f := fun _ _ h => fixed_mono ρ h
  change (∫⁻ a in s, ⨅ r : Ioi q, f r a ∂ρ.fst) = _
  rw [lintegral_iInf_directed_of_measurable (f := f) hμ (fun r => measurable_fixed ρ r)
    (fun r => fixed_int_fin ρ r s) hmon.directed_ge]
  simp_rw [f, setLIntegral_fixed ρ _ hs]
  have h : Monotone (fun r : Ioi q => s ×ˢ Iic ((r : ℚ) : ℝ)) :=
    fun i j hij => prod_mono subset_rfl (Iic_subset_Iic.mpr (by exact_mod_cast hij))
  have hr : Nonempty (Ioi q) := ⟨⟨q+1,show q < q+1 from lt_add_one q⟩⟩
  rw [← h.measure_iInter (fun r => (hs.prod measurableSet_Iic).nullMeasurableSet)
    ⟨Classical.choice hr,measure_ne_top _ _⟩, ← prod_iInter]
  congr 2
  ext x
  simp only [mem_iInter, mem_Iic]
  refine ⟨?_,fun hx r => hx.trans (by exact_mod_cast r.property.le)⟩
  intro hx
  by_contra! hqx
  obtain ⟨r,hrl,hru⟩ := exists_rat_btwn hqx
  exact (not_le_of_gt hru) (hx ⟨r,by exact_mod_cast hrl⟩)

theorem ae_fixed_stieltjes (ρ : Measure (A × ℝ)) [IsFiniteMeasure ρ] :
    ∀ᵐ a ∂ρ.fst, IsRatStieltjesPoint (fun a q => (fixed ρ q a).toReal) a := by
  have hq : ∀ᵐ a ∂ρ.fst, ∀ q : ℚ, (⨅ r : Ioi q, fixed ρ r a) = fixed ρ q a :=
    ae_all_iff.mpr (ae_iInf_fixed_gt ρ)
  filter_upwards [ae_iSup_fixed ρ, ae_iInf_fixed ρ, hq] with a ht hb hq
  have hfin (q : ℚ) : fixed ρ q a ≠ ∞ := ((fixed_le_one ρ q a).trans_lt ENNReal.one_lt_top).ne
  have hm : Monotone (fun q : ℚ => fixed ρ q a) := fun _ _ h => fixed_mono ρ h a
  refine ⟨fun _ _ h => ENNReal.toReal_mono (hfin _) (hm h),?_,?_,?_⟩
  · have h := tendsto_atTop_iSup hm
    rw [ht] at h
    simpa only [ENNReal.toReal_one, Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h
  · have h := tendsto_atBot_iInf hm
    rw [hb] at h
    simpa only [ENNReal.toReal_zero, Function.comp_def] using (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
  · intro q
    rw [← ENNReal.toReal_iInf (fun r : Ioi q => hfin r), hq q]


/-- A Borel family of probabilities constructed directly from the real lower rectangles;
no `Kernel` or composition-product library is required. -/
noncomputable def cdf (ρ : Measure (A × ℝ)) (a : A) : StieltjesFunction ℝ :=
  stieltjesOfMeasurableRat (fun a q => (fixed ρ q a).toReal)
    (measurable_pi_iff.mpr fun q => (measurable_fixed ρ q).ennreal_toReal) a

noncomputable def conditionalReal (ρ : Measure (A × ℝ)) (a : A) : Measure ℝ :=
  (cdf ρ a).measure

theorem measurable_conditionalReal (ρ : Measure (A × ℝ)) : Measurable (conditionalReal ρ) :=
  measurable_measure_stieltjesOfMeasurableRat _

instance conditionalReal_isProbability (ρ : Measure (A × ℝ)) (a : A) :
    IsProbabilityMeasure (conditionalReal ρ a) :=
  ⟨measure_stieltjesOfMeasurableRat_univ _ _⟩

theorem conditionalReal_rect_rat (ρ : Measure (A × ℝ)) [IsFiniteMeasure ρ] (q : ℚ)
    {s : Set A} (hs : MeasurableSet s) :
    (∫⁻ a in s, conditionalReal ρ a (Iic (q : ℝ)) ∂ρ.fst) = ρ (s ×ˢ Iic (q : ℝ)) := by
  rw [← setLIntegral_fixed ρ q hs]
  apply lintegral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [ae_fixed_stieltjes ρ] with a ha
  change (cdf ρ a).measure (Iic (q : ℝ)) = _
  rw [cdf, measure_stieltjesOfMeasurableRat_Iic, stieltjesOfMeasurableRat_eq,
    toRatCDF_of_isRatStieltjesPoint ha, ENNReal.ofReal_toReal ((fixed_le_one ρ q a).trans_lt ENNReal.one_lt_top).ne]

private theorem measure_ext_rat_Iic (u v : Measure ℝ) [IsFiniteMeasure u] [IsFiniteMeasure v]
    (h : ∀ q : ℚ, u (Iic (q : ℝ)) = v (Iic (q : ℝ))) : u = v := by
  apply Measure.ext_of_Iic
  intro t
  let K (q : {q : ℚ // t < (q : ℝ)}) := Iic ((q : ℚ) : ℝ)
  have ht : Nonempty {q : ℚ // t < (q : ℝ)} := by
    obtain ⟨q,hq,_⟩ := exists_rat_btwn (lt_add_one t)
    exact ⟨⟨q,hq⟩⟩
  have hm : Monotone K := fun _ _ h => Iic_subset_Iic.mpr (by exact_mod_cast h)
  have hK : (⋂ q, K q) = Iic t := by
    ext x
    simp only [mem_iInter, K, mem_Iic]
    refine ⟨?_,fun hx q => hx.trans q.property.le⟩
    intro hx
    by_contra! htx
    obtain ⟨q,hq,hqx⟩ := exists_rat_btwn htx
    exact (not_le_of_gt hqx) (hx ⟨q,hq⟩)
  have hu := hm.measure_iInter (μ := u)
    (fun _ => measurableSet_Iic.nullMeasurableSet) ⟨Classical.choice ht, measure_ne_top _ _⟩
  have hv := hm.measure_iInter (μ := v)
    (fun _ => measurableSet_Iic.nullMeasurableSet) ⟨Classical.choice ht, measure_ne_top _ _⟩
  rw [← hK, hu, hv]
  exact iInf_congr fun q => h q

/-- All Borel rectangles of the given law, not just individual rational CDF tests. -/
theorem conditionalReal_rect (ρ : Measure (A × ℝ)) [IsFiniteMeasure ρ]
    {s : Set A} (hs : MeasurableSet s) {t : Set ℝ} (ht : MeasurableSet t) :
    (∫⁻ a in s, conditionalReal ρ a t ∂ρ.fst) = ρ (s ×ˢ t) := by
  let u := (ρ.fst.restrict s).bind (conditionalReal ρ)
  let v := (ρ.restrict (s ×ˢ univ)).snd
  let : IsFiniteMeasure u := ⟨by
    dsimp only [u]
    rw [Measure.bind_apply MeasurableSet.univ (measurable_conditionalReal ρ).aemeasurable]
    simp⟩
  have hv (t : Set ℝ) (h : MeasurableSet t) : v t = ρ (s ×ˢ t) := by
    dsimp only [v]
    rw [Measure.snd_apply h,Measure.restrict_apply' (hs.prod MeasurableSet.univ)]
    congr 1
    ext x
    simp only [mem_inter_iff,mem_preimage,mem_prod,mem_univ,and_true]
    exact and_comm
  have huv : u = v := by
    apply measure_ext_rat_Iic
    intro q
    dsimp only [u]
    rw [Measure.bind_apply measurableSet_Iic (measurable_conditionalReal ρ).aemeasurable,
      hv _ measurableSet_Iic]
    exact conditionalReal_rect_rat ρ q hs
  rw [← Measure.bind_apply ht (measurable_conditionalReal ρ).aemeasurable, ← hv t ht]
  exact congrArg (fun w : Measure ℝ => w t) huv


/-- The real uniform probability, using a restricted Lebesgue measure instead of a
separate UnitInterval or kernel dependency. -/
noncomputable def uniformReal : Measure ℝ := volume.restrict (Ioo 0 1)

instance uniformReal_isProbability : IsProbabilityMeasure uniformReal := ⟨by
  rw [uniformReal, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  norm_num⟩

theorem ae_uniformReal_between : ∀ᵐ u ∂uniformReal, u ∈ Ioo (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

theorem uniformReal_Iic (v : ℝ) (_h0 : 0 ≤ v) (h1 : v ≤ 1) :
    uniformReal (Iic v) = ENNReal.ofReal v := by
  rw [uniformReal, Measure.restrict_apply measurableSet_Iic]
  have hset : Iic v ∩ Ioo (0 : ℝ) 1 = Ioc 0 v \ {1} := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Ioo, Set.mem_sdiff, mem_Ioc, mem_singleton_iff]
    constructor
    · rintro ⟨hv,hp,hx⟩
      exact ⟨⟨hp,hv⟩,ne_of_lt hx⟩
    · rintro ⟨⟨hp,hv⟩,hn⟩
      exact ⟨hv,hp,lt_of_le_of_ne (hv.trans h1) hn⟩
  rw [hset, measure_sdiff_null (show volume ({(1 : ℝ)} : Set ℝ) = 0 by simp), Real.volume_Ioc, sub_zero]

variable {F : A → StieltjesFunction ℝ}

/-- A common conditional quantile on the open uniform interval; its endpoint
values are immaterial, and are set to zero for total measurability. -/
noncomputable def quantile (F : A → StieltjesFunction ℝ) (z : A × ℝ) : ℝ :=
  if z.2 ∈ Ioo (0 : ℝ) 1 then sSup {x : ℝ | F z.1 x < z.2} else 0

omit [MeasurableSpace A] in
private theorem below_nonempty (F : A → StieltjesFunction ℝ) (a : A) {u : ℝ} (hu : 0 < u)
    (hbot : Tendsto (F a) atBot (𝓝 0)) :
    {x : ℝ | F a x < u}.Nonempty :=
  (hbot.eventually (eventually_lt_nhds hu)).exists

omit [MeasurableSpace A] in
private theorem below_bounded (F : A → StieltjesFunction ℝ) (a : A) {u : ℝ} (hu : u < 1)
    (htop : Tendsto (F a) atTop (𝓝 1)) :
    BddAbove {x : ℝ | F a x < u} := by
  obtain ⟨b,hb⟩ := (eventually_atTop.1 (htop.eventually (eventually_gt_nhds hu)))
  exact ⟨b,fun x hx => by
    by_contra! h
    exact (not_lt_of_gt (hb x h.le)) hx⟩

theorem measurable_quantile (F : A → StieltjesFunction ℝ)
    (hF : ∀ q : ℚ, Measurable fun a => F a (q : ℝ))
    (hb : ∀ a, Tendsto (F a) atBot (𝓝 0)) (ht : ∀ a, Tendsto (F a) atTop (𝓝 1)) :
    Measurable (quantile F) := by
  apply measurable_of_Ioi
  intro t
  have hs : quantile F ⁻¹' Ioi t =
      ((Prod.snd ⁻¹' Ioo 0 1) ∩ ⋃ q : ℚ, ⋃ (_ : t < (q : ℝ)), {z | F z.1 (q : ℝ) < z.2}) ∪
      ((Prod.snd ⁻¹' Ioo 0 1)ᶜ ∩ {z | t < (0 : ℝ)}) := by
    ext z
    simp only [mem_preimage,mem_Ioi, mem_union,mem_inter_iff,mem_compl_iff,
      mem_iUnion,mem_ofPred_eq, exists_prop, quantile]
    by_cases h : z.2 ∈ Ioo (0 : ℝ) 1
    · simp only [h, ite_true, true_and, not_true_eq_false,false_and,or_false]
      rw [lt_csSup_iff (below_bounded F z.1 h.2 (ht z.1)) (below_nonempty F z.1 h.1 (hb z.1))]
      constructor
      · intro ⟨x,hx,htx⟩
        obtain ⟨q,htq,hqx⟩ := exists_rat_btwn htx
        exact ⟨q,htq,lt_of_le_of_lt ((F z.1).mono hqx.le) hx⟩
      · rintro ⟨q,htq,hq⟩
        exact ⟨q,hq,htq⟩
    · simp [h]
  rw [hs]
  exact ((measurable_snd measurableSet_Ioo).inter (MeasurableSet.iUnion fun q : ℚ =>
    MeasurableSet.iUnion fun (_ : t < (q : ℝ)) => measurableSet_lt ((hF q).comp measurable_fst)
      measurable_snd)).union
    ((measurable_snd measurableSet_Ioo).compl.inter (by by_cases h : t < 0 <;> simp [h]))

omit [MeasurableSpace A] in
theorem quantile_le_iff (F : A → StieltjesFunction ℝ) (a : A) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (ht : Tendsto (F a) atTop (𝓝 1))
    (hb : Tendsto (F a) atBot (𝓝 0)) (x : ℝ) :
    quantile F (a,u) ≤ x ↔ u ≤ F a x := by
  have hnon := below_nonempty F a hu.1 hb
  have hbdd := below_bounded F a hu.2 ht
  change (if u ∈ Ioo (0 : ℝ) 1 then sSup {y : ℝ | F a y < u} else 0) ≤ x ↔ _
  rw [ite_eq_left hu, csSup_le_iff hbdd hnon]
  refine ⟨?_,fun h y hy => le_of_not_gt fun hyx => (not_lt_of_ge (h.trans ((F a).mono hyx.le))) hy⟩
  intro h
  have hne : NeBot (𝓝[>] x) := nhdsGT_neBot_of_exists_gt ⟨x+1,lt_add_one x⟩
  have hc : Tendsto (F a) (𝓝[>] x) (𝓝 (F a x)) := ((F a).right_continuous x).mono Ioi_subset_Ici_self
  apply ge_of_tendsto hc
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact le_of_not_gt (fun hcontra => (not_le_of_gt hy) (h y hcontra))


theorem measurable_cdf_fold (ρ : Measure (A × ℝ)) (x : ℝ) : Measurable fun a => cdf ρ a x :=
  measurable_stieltjesOfMeasurableRat _ _

theorem cdf_bot (ρ : Measure (A × ℝ)) (a : A) : Tendsto (cdf ρ a) atBot (𝓝 0) :=
  tendsto_stieltjesOfMeasurableRat_atBot _ _

theorem cdf_top (ρ : Measure (A × ℝ)) (a : A) : Tendsto (cdf ρ a) atTop (𝓝 1) :=
  tendsto_stieltjesOfMeasurableRat_atTop _ _

theorem measurable_cdf_quantile (ρ : Measure (A × ℝ)) : Measurable (quantile (cdf ρ)) :=
  measurable_quantile _ (fun q => measurable_cdf_fold ρ q) (cdf_bot ρ) (cdf_top ρ)

theorem uniformReal_map_quantile (ρ : Measure (A × ℝ)) (a : A) :
    uniformReal.map (fun u => quantile (cdf ρ) (a,u)) = conditionalReal ρ a := by
  let J := fun u : ℝ => quantile (cdf ρ) (a,u)
  have hJ : Measurable J := (measurable_cdf_quantile ρ).comp measurable_prodMk_left
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hJ measurableSet_Iic]
  have he : J ⁻¹' Iic x =ᵐ[uniformReal] Iic (cdf ρ a x) := by
    filter_upwards [ae_uniformReal_between] with u hu
    exact propext (quantile_le_iff _ a hu (cdf_top _ _) (cdf_bot _ _) _)
  rw [measure_congr he]
  change uniformReal (Iic (cdf ρ a x)) = (cdf ρ a).measure (Iic x)
  unfold cdf
  rw [uniformReal_Iic _ (stieltjesOfMeasurableRat_nonneg _ _ _)
    (stieltjesOfMeasurableRat_le_one _ _ _), measure_stieltjesOfMeasurableRat_Iic]

private theorem map_prod_rect {B C : Type*} [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (τ : Measure B) [SFinite τ]
    {j : A × B → C} (hj : Measurable j) {s : Set A} {t : Set C}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ((μ.prod τ).map (fun z => (z.1,j z))) (s ×ˢ t) =
      ∫⁻ a in s, (τ.map (fun u => j (a,u))) t ∂μ := by
  have hg : Measurable (fun z => (z.1,j z)) := measurable_fst.prodMk hj
  rw [Measure.map_apply hg (hs.prod ht), Measure.prod_apply (hg (hs.prod ht))]
  have he (a : A) :
      Prod.mk a ⁻¹' ((fun z : A × B => (z.1,j z)) ⁻¹' (s ×ˢ t)) =
      if a ∈ s then (fun u => j (a,u)) ⁻¹' t else ∅ := by
    by_cases h : a ∈ s <;> ext <;> simp [h]
  rw [← lintegral_indicator hs]
  apply lintegral_congr
  intro a
  have hja : Measurable (fun u => j (a,u)) := hj.comp measurable_prodMk_left
  rw [he]
  by_cases h : a ∈ s <;> simp [h,Measure.map_apply hja ht]

/-- Parameterized exact real replay for every finite joint law: the input
is the actual first marginal and an independent uniform spare. -/
theorem exact_real_replay (ρ : Measure (A × ℝ)) [IsFiniteMeasure ρ] :
    (ρ.fst.prod uniformReal).map (fun z => (z.1,quantile (cdf ρ) z)) = ρ := by
  apply Measure.ext_prod
  intro s t hs ht
  rw [map_prod_rect _ _ (measurable_cdf_quantile ρ) hs ht]
  simp_rw [uniformReal_map_quantile]
  exact conditionalReal_rect ρ hs ht


/-- Exact replay with any standard Borel output. Only the output is encoded in
the real line, and the recovered output law is pushed back through the Borel inverse. -/
theorem exists_standardBorel_replay {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] (ρ : Measure (A × Y)) [IsFiniteMeasure ρ] :
    ∃ Q : A × ℝ → Y, Measurable Q ∧
      (ρ.fst.prod uniformReal).map (fun z => (z.1,Q z)) = ρ := by
  let e := embeddingReal Y
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal Y
  let J : A × Y → A × ℝ := fun z => (z.1,e z.2)
  let K : A × ℝ → A × Y := fun z => (z.1,he.invFun z.2)
  have hJ : Measurable J := measurable_fst.prodMk (he.measurable.comp measurable_snd)
  have hK : Measurable K := measurable_fst.prodMk (he.measurable_invFun.comp measurable_snd)
  have hKJ : K ∘ J = id := by
    funext z
    exact Prod.ext rfl (he.leftInverse_invFun z.2)
  let η := ρ.map J
  have hη : η.fst = ρ.fst := by
    change (ρ.map J).map Prod.fst = _
    rw [Measure.map_map measurable_fst hJ]
    rfl
  let Q (z : A × ℝ) := he.invFun (quantile (cdf η) z)
  refine ⟨Q,he.measurable_invFun.comp (measurable_cdf_quantile η),?_⟩
  change (ρ.fst.prod uniformReal).map (K ∘ fun z => (z.1,quantile (cdf η) z)) = ρ
  rw [← hη,← Measure.map_map hK (measurable_fst.prodMk (measurable_cdf_quantile η)),
    exact_real_replay, show η = ρ.map J from rfl, Measure.map_map hK hJ, hKJ, Measure.map_id]


/-- Joint measurability, not just the measurability of each rational cut. -/
theorem measurable_stieltjes_eval (F : A → StieltjesFunction ℝ)
    (hF : ∀ q : ℚ, Measurable fun a => F a (q : ℝ)) :
    Measurable (fun z : A × ℝ => F z.1 z.2) := by
  apply measurable_of_Iio
  intro t
  have hset : (fun z : A × ℝ => F z.1 z.2) ⁻¹' Iio t =
      ⋃ q : ℚ, {z : A × ℝ | z.2 < (q : ℝ)} ∩ {z : A × ℝ | F z.1 (q : ℝ) < t} := by
    ext z
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    refine ⟨?_,fun ⟨q,hq,hf⟩ => lt_of_le_of_lt ((F z.1).mono hq.le) hf⟩
    intro hz
    have hne : NeBot (𝓝[>] z.2) := nhdsGT_neBot_of_exists_gt ⟨z.2+1,lt_add_one z.2⟩
    have hc : Tendsto (F z.1) (𝓝[>] z.2) (𝓝 (F z.1 z.2)) :=
      ((F z.1).right_continuous z.2).mono Ioi_subset_Ici_self
    obtain ⟨x,hx,hxt⟩ := ((show ∀ᶠ x in 𝓝[>] z.2, x ∈ Ioi z.2 from self_mem_nhdsWithin).and
      (hc.eventually (eventually_lt_nhds hz))).exists
    obtain ⟨q,hq,hqx⟩ := exists_rat_btwn hx
    exact ⟨q,hq,lt_of_le_of_lt ((F z.1).mono hqx.le) hxt⟩
  rw [hset]
  exact MeasurableSet.iUnion fun q =>
    (measurableSet_lt measurable_snd measurable_const).inter
      (measurableSet_lt ((hF q).comp measurable_fst) measurable_const)

theorem measurable_joint_cdf (ρ : Measure (A × ℝ)) :
    Measurable (fun z : A × ℝ => cdf ρ z.1 z.2) :=
  measurable_stieltjes_eval _ (fun q => measurable_cdf_fold ρ q)

theorem cdf_at_quantile_of_noAtoms (ρ : Measure (A × ℝ)) (a : A)
    (hd : NullSingletonClass (conditionalReal ρ a)) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    cdf ρ a (quantile (cdf ρ) (a,u)) = u := by
  let x := quantile (cdf ρ) (a,u)
  have h (y : ℝ) : x ≤ y ↔ u ≤ cdf ρ a y :=
    quantile_le_iff _ a hu (cdf_top _ _) (cdf_bot _ _) y
  apply le_antisymm _ ((h x).mp le_rfl)
  have hx : (cdf ρ a).measure {x} = 0 := hd.measure_singleton x
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at hx
  have hlim : leftLim (cdf ρ a) x = cdf ρ a x :=
    le_antisymm ((cdf ρ a).mono.leftLim_le le_rfl) (sub_nonpos.mp hx)
  have hc := (cdf ρ a).mono.tendsto_leftLim x
  rw [hlim] at hc
  apply le_of_tendsto hc
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact le_of_lt (lt_of_not_ge (fun hu => (not_le_of_gt hy) ((h y).mpr hu)))

/-- A genuinely conditional probability-integral transform. No global
atomlessness hypothesis is substituted for the almost-everywhere fiber hypothesis. -/
theorem joint_cdf_is_uniform_of_conditional_diffuse (ρ : Measure (A × ℝ)) [IsFiniteMeasure ρ]
    (hd : ∀ᵐ a ∂ρ.fst, NullSingletonClass (conditionalReal ρ a)) :
    ρ.map (fun z => (z.1,cdf ρ z.1 z.2)) = ρ.fst.prod uniformReal := by
  let G (z : A × ℝ) := (z.1,quantile (cdf ρ) z)
  let H (z : A × ℝ) := (z.1,cdf ρ z.1 z.2)
  have hG : Measurable G := measurable_fst.prodMk (measurable_cdf_quantile ρ)
  have hH : Measurable H := measurable_fst.prodMk (measurable_joint_cdf ρ)
  change ρ.map H = _
  nth_rw 1 [← exact_real_replay ρ]
  rw [Measure.map_map hH hG]
  · have ha : ∀ᵐ z ∂ρ.fst.prod uniformReal, H (G z) = z := by
      have hm : Measurable (fun z => cdf ρ z.1 (quantile (cdf ρ) z)) :=
        (measurable_joint_cdf ρ).comp hG
      have h' : ∀ᵐ z ∂ρ.fst.prod uniformReal, cdf ρ z.1 (quantile (cdf ρ) z) = z.2 := by
        rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm measurable_snd)]
        filter_upwards [hd] with a ha
        filter_upwards [ae_uniformReal_between] with u hu
        exact cdf_at_quantile_of_noAtoms ρ a ha hu
      exact h'.mono fun _ hz => Prod.ext rfl hz
    exact (Measure.map_congr ha).trans Measure.map_id


/-- An exact distributional equality forces diffuse conditional laws, not just
global atomlessness. The countable rational tests are synchronized before
taking uniqueness of the conditional measure for each fiber. -/
theorem conditional_diffuse_of_uniform_read (ρ : Measure (A × ℝ)) [IsFiniteMeasure ρ]
    {H : A × ℝ → ℝ} (hH : Measurable H)
    (h : ρ.map (fun z => (z.1,H z)) = ρ.fst.prod uniformReal) :
    ∀ᵐ a ∂ρ.fst, NullSingletonClass (conditionalReal ρ a) := by
  let J (z : A × ℝ) := H (z.1,quantile (cdf ρ) z)
  have hJ : Measurable J := hH.comp (measurable_fst.prodMk (measurable_cdf_quantile ρ))
  have hJp : (ρ.fst.prod uniformReal).map (fun z => (z.1,J z)) = ρ.fst.prod uniformReal := by
    calc
      _ = ((ρ.fst.prod uniformReal).map (fun z => (z.1,quantile (cdf ρ) z))).map (fun z => (z.1,H z)) :=
        (Measure.map_map (measurable_fst.prodMk hH)
          (measurable_fst.prodMk (measurable_cdf_quantile ρ))).symm
      _ = _ := by rw [exact_real_replay, h]
  have hqm (q : ℚ) : Measurable (fun a => (uniformReal.map (fun u => J (a,u))) (Iic (q : ℝ))) := by
    have he (a : A) : (uniformReal.map (fun u => J (a,u))) (Iic (q : ℝ)) =
        uniformReal (Prod.mk a ⁻¹' (J ⁻¹' Iic (q : ℝ))) :=
      Measure.map_apply (hJ.comp measurable_prodMk_left) measurableSet_Iic
    simp_rw [he]
    exact measurable_measure_prodMk_left (hJ measurableSet_Iic)
  have ha (q : ℚ) : ∀ᵐ a ∂ρ.fst, (uniformReal.map (fun u => J (a,u))) (Iic (q : ℝ)) =
      uniformReal (Iic (q : ℝ)) := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hqm q) measurable_const
    intro s hs _
    rw [← map_prod_rect ρ.fst uniformReal hJ hs measurableSet_Iic, hJp, Measure.prod_prod,
      lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, mul_comm]
  have hall := ae_all_iff.mpr ha
  filter_upwards [hall] with a ha
  have hj (a : A) : Measurable (fun x => H (a,x)) := hH.comp measurable_prodMk_left
  have hq (a : A) : Measurable (fun u => quantile (cdf ρ) (a,u)) :=
    (measurable_cdf_quantile ρ).comp measurable_prodMk_left
  have hrow : (uniformReal.map (fun u => J (a,u))) = uniformReal := measure_ext_rat_Iic _ _ ha
  have hrow' : (conditionalReal ρ a).map (fun x => H (a,x)) = uniformReal := by
    rw [← uniformReal_map_quantile ρ a, Measure.map_map (hj a) (hq a)]
    exact hrow
  constructor
  intro x
  have hsub : ({x} : Set ℝ) ⊆ (fun y => H (a,y)) ⁻¹' {H (a,x)} := by
    intro y hy
    simpa only [mem_singleton_iff, mem_preimage] using congrArg (fun t => H (a,t))
      (mem_singleton_iff.mp hy)
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply (hj a) (measurableSet_singleton (H (a,x))),hrow']
  simp [uniformReal]


section StandardBorel

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

/-- We encode only the second coordinate. -/
noncomputable def encode (ρ : Measure (A × Y)) : Measure (A × ℝ) :=
  ρ.map (fun z => (z.1,embeddingReal Y z.2))

omit [Nonempty Y] in
private theorem measurable_encodeMap :
    Measurable (fun z : A × Y => (z.1,embeddingReal Y z.2)) :=
  measurable_fst.prodMk ((measurableEmbedding_embeddingReal Y).measurable.comp measurable_snd)

omit [Nonempty Y] in
theorem encode_fst (ρ : Measure (A × Y)) : (encode ρ).fst = ρ.fst := by
  unfold encode Measure.fst
  rw [Measure.map_map measurable_fst measurable_encodeMap]
  rfl

omit [Nonempty Y] in
theorem encode_rect (ρ : Measure (A × Y)) {s : Set A} (hs : MeasurableSet s)
    {t : Set ℝ} (ht : MeasurableSet t) :
    encode ρ (s ×ˢ t) = ρ (s ×ˢ (embeddingReal Y ⁻¹' t)) := by
  rw [encode,Measure.map_apply measurable_encodeMap (hs.prod ht)]
  rfl

omit [Nonempty Y] in
instance encode_finite (ρ : Measure (A × Y)) [IsFiniteMeasure ρ] : IsFiniteMeasure (encode ρ) := by
  unfold encode
  infer_instance

/-- Concrete Borel regular conditional law on the standard Borel object. -/
noncomputable def conditionalStandard (ρ : Measure (A × Y)) (a : A) : Measure Y :=
  (conditionalReal (encode ρ) a).map (measurableEmbedding_embeddingReal Y).invFun

theorem measurable_conditionalStandard (ρ : Measure (A × Y)) :
    Measurable (conditionalStandard ρ) :=
  (Measure.measurable_map _ (measurableEmbedding_embeddingReal Y).measurable_invFun).comp
    (measurable_conditionalReal _)

instance conditionalStandard_isProbability (ρ : Measure (A × Y)) (a : A) :
    IsProbabilityMeasure (conditionalStandard ρ a) :=
  ⟨by rw [conditionalStandard, Measure.map_apply
    (measurableEmbedding_embeddingReal Y).measurable_invFun MeasurableSet.univ,preimage_univ,measure_univ]⟩

omit [Nonempty Y] in
private theorem ae_mem_encode_range (ρ : Measure (A × Y)) [IsFiniteMeasure ρ] :
    ∀ᵐ a ∂ρ.fst, ∀ᵐ r ∂conditionalReal (encode ρ) a, r ∈ range (embeddingReal Y) := by
  let e := embeddingReal Y
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal Y
  have hR : MeasurableSet (range e) := he.measurableSet_range
  have hi := conditionalReal_rect (encode ρ) (s := univ) MeasurableSet.univ hR.compl
  rw [setLIntegral_univ,encode_fst,encode_rect _ MeasurableSet.univ hR.compl] at hi
  have hzero : e ⁻¹' (range e)ᶜ = ∅ := by
    ext x
    simp [e]
  rw [hzero,prod_empty,measure_empty] at hi
  have hm := (Measure.measurable_coe hR.compl).comp (measurable_conditionalReal (encode ρ))
  have hz := (lintegral_eq_zero_iff hm).mp hi
  filter_upwards [hz] with a ha
  exact ae_iff.mpr ha

theorem conditionalStandard_rect (ρ : Measure (A × Y)) [IsFiniteMeasure ρ]
    {s : Set A} (hs : MeasurableSet s) {t : Set Y} (ht : MeasurableSet t) :
    (∫⁻ a in s, conditionalStandard ρ a t ∂ρ.fst) = ρ (s ×ˢ t) := by
  let e := embeddingReal Y
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal Y
  rw [← encode_fst ρ]
  have hi := conditionalReal_rect (encode ρ) hs (he.measurable_invFun ht)
  rw [encode_rect _ hs (he.measurable_invFun ht)] at hi
  have hf : e ⁻¹' (he.invFun ⁻¹' t) = t := by
    ext x
    change he.invFun (e x) ∈ t ↔ x ∈ t
    rw [he.leftInverse_invFun x]
  rw [hf] at hi
  simpa only [conditionalStandard,Measure.map_apply he.measurable_invFun ht] using hi

theorem ae_diffuse_conditionalStandard_iff_real (ρ : Measure (A × Y)) [IsFiniteMeasure ρ] :
    (∀ᵐ a ∂ρ.fst, NullSingletonClass (conditionalStandard ρ a)) ↔
    (∀ᵐ a ∂ρ.fst, NullSingletonClass (conditionalReal (encode ρ) a)) := by
  let e := embeddingReal Y
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal Y
  have hside (a : A) : ∀ᵐ r ∂conditionalReal (encode ρ) a, r ∈ range e →
      e (he.invFun r) = r :=
    .of_forall fun r h => by
      obtain ⟨x,rfl⟩ := h
      rw [he.leftInverse_invFun x]
  have h (a : A) (ha : ∀ᵐ r ∂conditionalReal (encode ρ) a, r ∈ range e) :
      (conditionalStandard ρ a).map e = conditionalReal (encode ρ) a := by
    change ((conditionalReal (encode ρ) a).map he.invFun).map e = _
    rw [Measure.map_map he.measurable he.measurable_invFun]
    exact (Measure.map_congr (ha.mp (hside a))).trans Measure.map_id
  constructor
  · intro hd
    filter_upwards [ae_mem_encode_range ρ,hd] with a ha hd
    rw [← h a ha]
    constructor
    intro r
    rw [Measure.map_apply he.measurable (measurableSet_singleton r)]
    by_cases hr : r ∈ range e
    · obtain ⟨y,rfl⟩ := hr
      have heq : e ⁻¹' {e y} = {y} := by
        ext x
        exact ⟨fun hx => he.injective hx,fun hx => congrArg e hx⟩
      rw [heq]
      exact hd.measure_singleton _
    · have heq : e ⁻¹' {r} = ∅ := by
        ext x
        exact ⟨fun hx => (hr ⟨x,hx⟩).elim,False.elim⟩
      rw [heq,measure_empty]
  · intro hd
    filter_upwards [ae_mem_encode_range ρ,hd] with a ha hd
    constructor
    intro y
    have hpre : e ⁻¹' {e y} = {y} := by
      ext x
      exact ⟨fun hx => he.injective hx,fun hx => congrArg e hx⟩
    rw [← hpre, ← Measure.map_apply he.measurable (measurableSet_singleton (e y)), h a ha]
    exact hd.measure_singleton _

end StandardBorel


section Observed

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

/-- The actual joint law of a Borel observation and the original physical point. -/
noncomputable def observationLaw (μ : Measure Y) (S : Y → A) : Measure (A × Y) :=
  μ.map (fun y => (S y,y))

instance observationLaw_finite (μ : Measure Y) [IsFiniteMeasure μ] (S : Y → A) :
    IsFiniteMeasure (observationLaw μ S) := by
  unfold observationLaw
  infer_instance

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem observationLaw_fst (μ : Measure Y) {S : Y → A} (hS : Measurable S) :
    (observationLaw μ S).fst = μ.map S := by
  have h : Measurable (fun y : Y => (S y,y)) := hS.prodMk measurable_id
  rw [observationLaw,Measure.fst,Measure.map_map measurable_fst h]
  rfl

/-- Atomless regular conditional laws of physical points given the observation
are exactly the hypothesis required for an independent Borel uniform spare. -/
theorem conditional_diffuse_iff_independent_real (μ : Measure Y) [IsFiniteMeasure μ]
    {S : Y → A} (hS : Measurable S) :
    (∀ᵐ a ∂μ.map S, NullSingletonClass (conditionalStandard (observationLaw μ S) a)) ↔
    ∃ U : Y → ℝ, Measurable U ∧ μ.map (fun y => (S y,U y)) =
      (μ.map S).prod uniformReal := by
  let ρ := observationLaw μ S
  let e := embeddingReal Y
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal Y
  let J (y : Y) := (S y,e y)
  have hJ : Measurable J := hS.prodMk he.measurable
  have hρ : encode ρ = μ.map J := by
    have h : Measurable (fun y : Y => (S y,y)) := hS.prodMk measurable_id
    change (μ.map (fun y => (S y,y))).map (fun z : A × Y => (z.1,e z.2)) = _
    rw [Measure.map_map measurable_encodeMap h]
    rfl
  have hf' : ρ.fst = μ.map S := observationLaw_fst μ hS
  rw [← hf', ae_diffuse_conditionalStandard_iff_real]
  constructor
  · intro hd
    let U (y : Y) := cdf (encode ρ) (S y) (e y)
    have hU : Measurable U := (measurable_joint_cdf _).comp hJ
    refine ⟨U,hU,?_⟩
    have h := joint_cdf_is_uniform_of_conditional_diffuse (encode ρ) (encode_fst ρ ▸ hd)
    let C (z : A × ℝ) := (z.1,cdf (encode ρ) z.1 z.2)
    have hC : Measurable C := measurable_fst.prodMk (measurable_joint_cdf (encode ρ))
    calc
      _ = (encode ρ).map C := by rw [hρ,Measure.map_map hC hJ]; rfl
      _ = _ := h.trans (congrArg (fun p : Measure A => p.prod uniformReal) (encode_fst ρ))
  · rintro ⟨U,hU,hm⟩
    let H (z : A × ℝ) := U (he.invFun z.2)
    have hH : Measurable H := hU.comp (he.measurable_invFun.comp measurable_snd)
    have hl : (encode ρ).map (fun z => (z.1,H z)) = (encode ρ).fst.prod uniformReal := by
      rw [hρ, Measure.map_map (measurable_fst.prodMk hH) hJ, ← hρ,encode_fst, ← hm]
      congr 1
      funext y
      change (S y,U (he.invFun (e y))) = (S y,U y)
      rw [he.leftInverse_invFun y]
    simpa only [encode_fst] using conditional_diffuse_of_uniform_read _ hH hl

end Observed


section Unconditional

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]

theorem conditionalStandard_constant_eq (μ : Measure Y) [IsProbabilityMeasure μ] :
    conditionalStandard (observationLaw (A := Unit) μ (fun _ => ())) () = μ := by
  let S : Y → Unit := fun _ => ()
  let ρ := observationLaw μ S
  have hs : Measurable S := measurable_const
  have hf : ρ.fst = Measure.dirac () := by
    rw [show ρ.fst = μ.map S from observationLaw_fst μ hs]
    exact (Measure.map_const _ _).trans (by simp)
  apply Measure.ext
  intro t ht
  have h := conditionalStandard_rect ρ (s := univ) MeasurableSet.univ ht
  have he : ρ (univ ×ˢ t) = μ t := by
    change (μ.map (fun y : Y => (S y,y))) (univ ×ˢ t) = _
    have hg : Measurable (fun y : Y => (S y,y)) := hs.prodMk measurable_id
    rw [Measure.map_apply hg (MeasurableSet.univ.prod ht),univ_prod]
    rfl
  have hm : Measurable (fun a => conditionalStandard ρ a t) :=
    (Measure.measurable_coe ht).comp (measurable_conditionalStandard ρ)
  rw [hf,setLIntegral_univ, lintegral_dirac' _ hm,he] at h
  exact h

theorem exists_uniform_read (μ : Measure Y) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ f : Y → ℝ, Measurable f ∧ μ.map f = uniformReal := by
  let S : Y → Unit := fun _ => ()
  have hs : Measurable S := measurable_const
  have hd : ∀ᵐ a ∂μ.map S, NullSingletonClass (conditionalStandard (observationLaw μ S) a) :=
    .of_forall fun a => by cases a; rw [conditionalStandard_constant_eq μ]; infer_instance
  obtain ⟨U,hU,hl⟩ := (conditional_diffuse_iff_independent_real μ hs).mp hd
  refine ⟨U,hU,?_⟩
  have hg : Measurable (fun y : Y => (S y,U y)) := hs.prodMk hU
  have h := congrArg (Measure.map Prod.snd) hl
  change ((μ.map (fun y => (S y,U y))).map Prod.snd) = ((μ.map S).prod uniformReal).map Prod.snd at h
  rw [Measure.map_map measurable_snd hg,Measure.map_snd_prod,Measure.map_apply hs MeasurableSet.univ,
    preimage_univ, measure_univ,one_smul] at h
  exact h

/-- Genuine native conditional replay specializes to a sampler of any standalone
standard Borel probability. -/
theorem exists_uniform_sample (ν : Measure Y) [IsProbabilityMeasure ν] :
    ∃ f : ℝ → Y, Measurable f ∧ uniformReal.map f = ν := by
  let ρ := (Measure.dirac ()).prod ν
  obtain ⟨Q,hQ,h⟩ := exists_standardBorel_replay ρ
  have hfst : ρ.fst = Measure.dirac () := by
    change ((Measure.dirac ()).prod ν).map Prod.fst = _
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  let q := fun u : ℝ => Q ((),u)
  have hq : Measurable q := hQ.comp measurable_prodMk_left
  refine ⟨q,hq,?_⟩
  apply Measure.ext
  intro t ht
  have h' := congrArg (fun m : Measure (Unit × Y) => m (univ ×ˢ t)) h
  change ((ρ.fst.prod uniformReal).map (fun z => (z.1,Q z))) (univ ×ˢ t) = ρ (univ ×ˢ t) at h'
  rw [map_prod_rect _ _ hQ MeasurableSet.univ ht,hfst,setLIntegral_univ,lintegral_dirac' _,
    show ρ = (Measure.dirac ()).prod ν from rfl,Measure.prod_prod,measure_univ,one_mul] at h'
  · exact h'
  · have hh : (fun a : Unit => (uniformReal.map (fun u => Q (a,u))) t) =
        fun _ => (uniformReal.map q) t := by funext a; cases a; rfl
    rw [hh]
    exact measurable_const

end Unconditional


section Transfer

variable {Y U : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [MeasurableSpace U] [StandardBorelSpace U] [Nonempty U]

/-- Any atomless standard Borel spare can drive the exact joint sampler. -/
theorem exists_standardBorel_replay_with (ρ : Measure (A × Y)) [IsFiniteMeasure ρ]
    (m : Measure U) [IsProbabilityMeasure m] [NullSingletonClass m] :
    ∃ Q : A × U → Y, Measurable Q ∧
      (ρ.fst.prod m).map (fun z => (z.1,Q z)) = ρ := by
  obtain ⟨V,hV,hv⟩ := exists_uniform_read m
  obtain ⟨K,hK,hk⟩ := exists_standardBorel_replay ρ
  let J : A × U → A × ℝ := Prod.map id V
  have hJ : Measurable J := measurable_id.prodMap hV
  refine ⟨K ∘ J,hK.comp hJ,?_⟩
  change (ρ.fst.prod m).map ((fun z => (z.1,K z)) ∘ J) = _
  rw [← Measure.map_map (measurable_fst.prodMk hK) hJ]
  have hl : (ρ.fst.prod m).map J = ρ.fst.prod uniformReal := by
    change (ρ.fst.prod m).map (Prod.map id V) = _
    rw [← Measure.map_prod_map _ _ measurable_id hV, Measure.map_id,hv]
  rw [hl,hk]

/-- Conditional diffuseness is exactly the ability to generate the fixed
external atomless spare while keeping the complete observation. -/
theorem conditional_diffuse_iff_independent_with (μ : Measure Y) [IsFiniteMeasure μ]
    {S : Y → A} (hS : Measurable S) (m : Measure U) [IsProbabilityMeasure m] [NullSingletonClass m] :
    (∀ᵐ a ∂μ.map S, NullSingletonClass (conditionalStandard (observationLaw μ S) a)) ↔
    ∃ V : Y → U, Measurable V ∧ μ.map (fun y => (S y,V y)) = (μ.map S).prod m := by
  rw [conditional_diffuse_iff_independent_real μ hS]
  constructor
  · rintro ⟨V,hV,hv⟩
    obtain ⟨F,hF,hf⟩ := exists_uniform_sample m
    refine ⟨F ∘ V,hF.comp hV,?_⟩
    change μ.map ((Prod.map id F) ∘ fun y => (S y,V y)) = _
    rw [← Measure.map_map (measurable_id.prodMap hF) (hS.prodMk hV),hv,
      ← Measure.map_prod_map _ _ measurable_id hF, Measure.map_id,hf]
  · rintro ⟨V,hV,hv⟩
    obtain ⟨F,hF,hf⟩ := exists_uniform_read m
    refine ⟨F ∘ V,hF.comp hV,?_⟩
    change μ.map ((Prod.map id F) ∘ fun y => (S y,V y)) = _
    rw [← Measure.map_map (measurable_id.prodMap hF) (hS.prodMk hV),hv,
      ← Measure.map_prod_map _ _ measurable_id hF, Measure.map_id,hf]

end Transfer

end InvariantsUniversality.Transport.ConditionalRead
