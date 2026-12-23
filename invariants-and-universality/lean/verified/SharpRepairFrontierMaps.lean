module
public import SharpRepairPhysicalAccount
import all SharpRepairPhysicalAccount
public import SharpRepairFrontierFractional
public import SharpRepairFrontierSharp
import all SharpRepairFrontierSharp
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.Topology.InductiveDimension.Classes
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Probability.Kernel.Disintegration.MeasurableStieltjes
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.MeasureTheory.Measure.SubFinite
import all Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Nat.Pairing
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.JordanSub
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Bases
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.GroupAction.Defs

public section
/-
A stock Lean 4.35.0 no-kernel conditional reading layer. The rational RN
construction uses Mathlib's Apache-2 MeasurableStieltjes API, following the
conditional-CDF and quantile constructions of Rémy Degenne and Gaëtan Serré.
No Mathlib source alteration or kernel imports.
-/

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
    obtain ⟨q,hq,hqx⟩ := exists_rat_btwn (show z.2 < x from hx)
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


open MeasureTheory Set
open scoped ENNReal

/-!
The fair prefix-coordinate twist in Invariants and Universality,
`cmp:thm:acttransfer` (used in `tr:thm:slots` and `tr:frontier`).
Auxiliary seed coordinates are used only in the pair-law proof.
The physical twist itself uses exactly the printed address rule.
-/
namespace InvariantsUniversality.Transport.Transfer
noncomputable section

abbrev Stream := ℕ → Bool

def fairBit : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

instance fairBitProbability : IsProbabilityMeasure fairBit where
  measure_univ := by
    simp only [fairBit, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, mul_one]
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

def fair (I : Type*) : Measure (I → Bool) :=
  Measure.infinitePi (fun _ : I => fairBit)

instance fairProbability (I : Type*) : IsProbabilityMeasure (fair I) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : I => fairBit)))

lemma fairBit_xor (a : Bool) : fairBit.map (Bool.xor a) = fairBit := by
  have hm : Measurable (Bool.xor a) := Measurable.of_discrete
  rw [fairBit, Measure.map_add _ _ hm, Measure.map_smul (R := ℝ≥0∞) (2⁻¹) (μ := Measure.dirac false) hm.aemeasurable,
    Measure.map_smul (R := ℝ≥0∞) (2⁻¹) (μ := Measure.dirac true) hm.aemeasurable, Measure.map_dirac' hm, Measure.map_dirac' hm]
  cases a
  · rfl
  · exact add_comm _ _

def shift {I : Type*} (a x : I → Bool) : I → Bool := fun i => Bool.xor (a i) (x i)

lemma measurable_shift {I : Type*} (a : I → Bool) : Measurable (shift a) := by
  exact measurable_pi_iff.2 fun i => (Measurable.of_discrete (f := Bool.xor (a i))).comp
    (measurable_pi_apply i)

lemma fair_map_shift {I : Type*} (a : I → Bool) : (fair I).map (shift a) = fair I := by
  unfold fair shift
  rw [Measure.infinitePi_map_pi (fun _ : I => fairBit) (f := fun i => Bool.xor (a i)) (fun _ => Measurable.of_discrete)]
  simp only [fairBit_xor]

lemma fair_map_injective {I J : Type*} (e : I → J) (he : Function.Injective e) :
    (fair J).map (fun (x : J → Bool) i => x (e i)) = fair I := by
  let p := Equiv.ofInjective e he
  let q := MeasurableEquiv.piCongrLeft (fun _ : I => Bool) p.symm
  have hcomp : (fun (x : J → Bool) i => x (e i)) = q ∘ (Set.range e).domRestrict := by
    funext x i
    change x (e i) = (Equiv.piCongrLeft (fun _ : I => Bool) p.symm) ((Set.range e).domRestrict x) i
    rw [Equiv.piCongrLeft_apply_eq_cast]
    rfl
  rw [hcomp, ← Measure.map_map q.measurable (measurable_pi_iff.2 fun i => measurable_pi_apply i.1)]
  change ((Measure.infinitePi (fun _ : J => fairBit)).map (Set.range e).domRestrict).map q = fair I
  rw [Measure.infinitePi_map_restrict']
  exact Measure.infinitePi_map_piCongrLeft (fun _ : I => fairBit) p.symm

def tapePrefix (n : ℕ) (x : Stream) : Fin n → Bool := fun i => x i.1

abbrev Address := Σ n : ℕ, (Fin n → Bool) × (Fin n → Bool)
abbrev SeedIndex := Address ⊕ ℕ
abbrev Seed := SeedIndex → Bool

def address (b t : Stream) (n : ℕ) : Address :=
  ⟨n, (tapePrefix n b, tapePrefix n t)⟩

def twist (ξ : Seed) (b t : Stream) : Stream :=
  fun n => Bool.xor (t n) (ξ (.inl (address b t n)))

lemma address_eq_index {b t b' t' : Stream} {i j : ℕ}
    (h : address b t i = address b' t' j) : i = j :=
  congrArg Sigma.fst h

lemma address_eq_prefix {b t b' t' : Stream} {i : ℕ}
    (h : address b t i = address b' t' i) :
    tapePrefix i b = tapePrefix i b' ∧ tapePrefix i t = tapePrefix i t' := by
  unfold address at h
  simpa using h

lemma address_separates {b t b' t' : Stream} (h : (b,t) ≠ (b',t')) :
    ∃ N, ∀ n, N ≤ n → address b t n ≠ address b' t' n := by
  classical
  have de : b ≠ b' ∨ t ≠ t' := by by_contra! hx; exact h (Prod.ext hx.1 hx.2)
  rcases de with hb | ht
  · obtain ⟨j,hj⟩ : ∃ j, b j ≠ b' j := Function.ne_iff.mp hb
    exact ⟨j+1, fun n hn hh => hj (congrFun (address_eq_prefix hh).1 ⟨j,hn⟩)⟩
  · obtain ⟨j,hj⟩ : ∃ j, t j ≠ t' j := Function.ne_iff.mp ht
    exact ⟨j+1, fun n hn hh => hj (congrFun (address_eq_prefix hh).2 ⟨j,hn⟩)⟩

lemma measurable_indexed_eval {I : Type*} [Countable I] {Ω : Type*} [MeasurableSpace Ω]
    {k : I → Ω → Bool} (hk : ∀ a, Measurable (k a)) {s : Ω → I}
    (hs : ∀ a, MeasurableSet {x | s x = a}) : Measurable (fun x => k (s x) x) := by
  intro A hA
  have he : (fun x => k (s x) x) ⁻¹' A = ⋃ i : I, {x | s x = i} ∩ (k i) ⁻¹' A := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hx => ⟨s x, rfl, hx⟩, fun ⟨i, hi, hx⟩ => by rwa [hi]⟩
  rw [he]
  exact MeasurableSet.iUnion (fun i => (hs i).inter (hk i hA))

lemma seed_eval_measurable {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Seed} (hξ : Measurable ξ) {b t : Ω → Stream} (hb : Measurable b) (ht : Measurable t)
    (n : ℕ) : Measurable (fun x => ξ x (.inl (address (b x) (t x) n))) := by
  have haddr : ∀ a : SeedIndex, MeasurableSet {x | Sum.inl (address (b x) (t x) n) = a} := by
    intro a
    cases a with
    | inl a =>
      rcases a with ⟨i,p⟩
      by_cases hni : n = i
      · subst i
        have he : {x | Sum.inl (address (b x) (t x) n) = (Sum.inl ⟨n,p⟩ : SeedIndex)} =
            {x | tapePrefix n (b x) = p.1} ∩ {x | tapePrefix n (t x) = p.2} := by
          ext x
          simp [address, Prod.ext_iff]
        rw [he]
        have hbp : Measurable (fun x => tapePrefix n (b x)) :=
          measurable_pi_iff.2 fun j => (measurable_pi_apply j.1).comp hb
        have htp : Measurable (fun x => tapePrefix n (t x)) :=
          measurable_pi_iff.2 fun j => (measurable_pi_apply j.1).comp ht
        exact (hbp (measurableSet_singleton p.1)).inter (htp (measurableSet_singleton p.2))
      · have he : {x | Sum.inl (address (b x) (t x) n) = (Sum.inl ⟨i,p⟩ : SeedIndex)} = ∅ := by
          ext x
          exact ⟨fun hx => (hni (congrArg Sigma.fst (Sum.inl.inj hx))).elim,
            fun hx => hx.elim⟩
        rw [he]
        exact MeasurableSet.empty
    | inr i => simp
  exact measurable_indexed_eval (fun a => (measurable_pi_apply a).comp hξ) haddr

lemma twist_measurable {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Seed} (hξ : Measurable ξ) {b t : Ω → Stream} (hb : Measurable b) (ht : Measurable t) :
    Measurable (fun x => twist (ξ x) (b x) (t x)) := by
  apply measurable_pi_iff.2
  intro n
  exact (Measurable.of_discrete (f := fun v : Bool × Bool => Bool.xor v.1 v.2)).comp
    (((measurable_pi_apply n).comp ht).prodMk (seed_eval_measurable hξ hb ht n))

lemma fixed_input_fair (b t : Stream) :
    (fair SeedIndex).map (fun ξ => twist ξ b t) = fair ℕ := by
  let e : ℕ → SeedIndex := fun n => .inl (address b t n)
  have he : Function.Injective e := fun _ _ h => address_eq_index (Sum.inl.inj h)
  change (fair SeedIndex).map (shift t ∘ (fun (x : Seed) n => x (e n))) = fair ℕ
  rw [← Measure.map_map (measurable_shift t) (measurable_pi_iff.2 fun n => measurable_pi_apply (e n)),
    fair_map_injective e he, fair_map_shift]

lemma fair_pair_map (J : Type*) (e : Fin 2 × ℕ → J) (he : Function.Injective e)
    (a : Fin 2 → Stream) :
    (fair J).map (fun (x : J → Bool) =>
      (shift (a 0) (fun n => x (e (0,n))), shift (a 1) (fun n => x (e (1,n))))) =
        (fair ℕ).prod (fair ℕ) := by
  let f : (J → Bool) → (Fin 2 × ℕ → Bool) := fun x i => x (e i)
  let c := MeasurableEquiv.curry (Fin 2) ℕ Bool
  let g := MeasurableEquiv.finTwoArrow (α := Stream)
  have hf : Measurable f := measurable_pi_iff.2 fun i => measurable_pi_apply (e i)
  have heq : (fun (x : J → Bool) =>
      (shift (a 0) (fun n => x (e (0,n))), shift (a 1) (fun n => x (e (1,n))))) =
      g ∘ c ∘ shift (fun i => a i.1 i.2) ∘ f := rfl
  rw [heq, ← Measure.map_map g.measurable (c.measurable.comp ((measurable_shift _).comp hf)),
    ← Measure.map_map c.measurable ((measurable_shift _).comp hf),
    ← Measure.map_map (measurable_shift _) hf, fair_map_injective e he, fair_map_shift]
  change ((Measure.infinitePi (fun _ : Fin 2 × ℕ => fairBit)).map c).map g = _
  rw [Measure.infinitePi_map_curry (fun (_ : Fin 2) (_ : ℕ) => fairBit),
    Measure.infinitePi_eq_pi]
  exact (measurePreserving_finTwoArrow (fair ℕ)).map_eq

def correctedAddress (b t b' t' : Stream) (i : Fin 2 × ℕ) : SeedIndex :=
  if i.1 = 0 then .inl (address b t i.2)
  else if address b t i.2 = address b' t' i.2 then .inr i.2
  else .inl (address b' t' i.2)

lemma correctedAddress_injective (b t b' t' : Stream) :
    Function.Injective (correctedAddress b t b' t') := by
  rintro ⟨i,n⟩ ⟨j,m⟩ he
  fin_cases i <;> fin_cases j <;>
    simp only [correctedAddress, Fin.zero_eta, Fin.isValue, ↓reduceIte, Prod.mk.injEq] at *
  · exact ⟨trivial, address_eq_index (Sum.inl.inj he)⟩
  · simp only [Fin.reduceFinMk, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at he
    split at he
    · exact (Sum.inl_ne_inr he).elim
    · have hn := address_eq_index (Sum.inl.inj he)
      subst m
      exact (‹address b t n ≠ address b' t' n› (Sum.inl.inj he)).elim
  · simp only [Fin.reduceFinMk, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at he
    split at he
    · exact (Sum.inr_ne_inl he).elim
    · have hn := address_eq_index (Sum.inl.inj he)
      subst m
      exact (‹address b t n ≠ address b' t' n› (Sum.inl.inj he).symm).elim
  · simp only [Fin.reduceFinMk, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at he
    split at he <;> split at he
    · exact ⟨trivial, Sum.inr.inj he⟩
    · exact (Sum.inr_ne_inl he).elim
    · exact (Sum.inl_ne_inr he).elim
    · exact ⟨trivial, address_eq_index (Sum.inl.inj he)⟩

def padPrefix (N : ℕ) (a : Fin N → Bool) : Stream :=
  fun n => if h : n < N then a ⟨n,h⟩ else false

@[simp] lemma padPrefix_short {N : ℕ} (a : Fin N → Bool) (i : Fin N) :
    padPrefix N a i.1 = a i := by simp [padPrefix, i.2]

lemma shift_second_fair (a : Stream) :
    ((fair ℕ).prod (fair ℕ)).map (Prod.map id (shift a)) = (fair ℕ).prod (fair ℕ) := by
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_shift a),
    Measure.map_id, fair_map_shift]

lemma pair_input_absolutelyContinuous (b t b' t' : Stream) (h : (b,t) ≠ (b',t')) :
    (fair SeedIndex).map (fun ξ => (twist ξ b t, twist ξ b' t')) ≪
      (fair ℕ).prod (fair ℕ) := by
  classical
  obtain ⟨N,hN⟩ := address_separates h
  let a : Fin 2 → Stream := fun i => if i = 0 then t else t'
  let e := correctedAddress b t b' t'
  let P : Seed → Stream × Stream := fun ξ =>
    (shift (a 0) (fun n => ξ (e (0,n))), shift (a 1) (fun n => ξ (e (1,n))))
  let T : Seed → Stream × Stream := fun ξ => (twist ξ b t, twist ξ b' t')
  have hP : (fair SeedIndex).map P = (fair ℕ).prod (fair ℕ) :=
    fair_pair_map _ e (correctedAddress_injective _ _ _ _) a
  have mP : Measurable P := ((measurable_shift _).comp
    (measurable_pi_iff.2 fun n => measurable_pi_apply (e (0,n)))).prodMk
      ((measurable_shift _).comp (measurable_pi_iff.2 fun n => measurable_pi_apply (e (1,n))))
  have mT : Measurable T :=
    (twist_measurable measurable_id measurable_const measurable_const).prodMk
      (twist_measurable measurable_id measurable_const measurable_const)
  have hfirst (ξ : Seed) : (P ξ).1 = (T ξ).1 := by
    funext n
    simp [P,T,a,e,correctedAddress,shift,twist]
  have htail (ξ : Seed) (n : ℕ) (hn : N ≤ n) : (P ξ).2 n = (T ξ).2 n := by
    simp [P,T,a,e,correctedAddress,shift,twist,hN n hn]
  have hshift (ξ : Seed) : ∃ p : Fin N → Bool,
      Prod.map id (shift (padPrefix N p)) (P ξ) = T ξ := by
    refine ⟨fun i => Bool.xor ((T ξ).2 i.1) ((P ξ).2 i.1), Prod.ext (hfirst ξ) ?_⟩
    funext n
    by_cases hn : n < N
    · simp [shift, padPrefix, hn]
    · simp [shift, padPrefix, hn, htail ξ n (Nat.le_of_not_lt hn)]
  apply Measure.AbsolutelyContinuous.mk
  intro A hA h0
  rw [Measure.map_apply mT hA]
  let M (p : Fin N → Bool) := Prod.map id (shift (padPrefix N p)) ∘ P
  have mM (p : Fin N → Bool) : Measurable (M p) :=
    ((measurable_fst).prodMk ((measurable_shift _).comp measurable_snd)).comp mP
  have hnull (p : Fin N → Bool) : fair SeedIndex (M p ⁻¹' A) = 0 := by
    rw [← Measure.map_apply (mM p) hA]
    change ((fair SeedIndex).map (Prod.map id (shift (padPrefix N p)) ∘ P)) A = 0
    have hm : Measurable (Prod.map (id : Stream → Stream) (shift (padPrefix N p))) :=
      measurable_fst.prodMk ((measurable_shift (padPrefix N p)).comp measurable_snd)
    rw [← Measure.map_map hm mP, hP, shift_second_fair, h0]
  exact measure_mono_null (fun ξ hξ => by
    obtain ⟨p,hp⟩ := hshift ξ
    refine mem_iUnion.2 ⟨p, ?_⟩
    change Prod.map id (shift (padPrefix N p)) (P ξ) ∈ A
    rw [hp]
    exact hξ) (measure_iUnion_null hnull)

def untwist (ξ : Seed) (b y : Stream) (n : ℕ) : Bool :=
  Nat.strongRecOn n fun i r =>
    Bool.xor (y i) (ξ (.inl ⟨i,(tapePrefix i b,fun j => r j.1 j.2)⟩))

lemma untwist_step (ξ : Seed) (b y : Stream) (n : ℕ) :
    untwist ξ b y n = Bool.xor (y n) (ξ (.inl (address b (untwist ξ b y) n))) := by
  conv_lhs => unfold untwist
  rw [Nat.strongRecOn_eq]
  rfl

lemma twist_untwist (ξ : Seed) (b y : Stream) : twist ξ b (untwist ξ b y) = y := by
  funext n
  unfold twist
  rw [untwist_step ξ b y n, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

lemma untwist_twist (ξ : Seed) (b t : Stream) : untwist ξ b (twist ξ b t) = t := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hpre : tapePrefix n (untwist ξ b (twist ξ b t)) = tapePrefix n t :=
      funext (fun i => ih i.1 i.2)
    have ha : address b (untwist ξ b (twist ξ b t)) n = address b t n := by
      simp only [address,hpre]
    rw [untwist_step ξ b (twist ξ b t) n, ha]
    simp [twist]

lemma twist_prefix_congr (ξ : Seed) (b t t' : Stream) (n : ℕ)
    (h : tapePrefix n t = tapePrefix n t') :
    tapePrefix n (twist ξ b t) = tapePrefix n (twist ξ b t') := by
  funext i
  have hi : tapePrefix i.1 t = tapePrefix i.1 t' :=
    funext (fun j => congrFun h ⟨j.1, j.2.trans i.2⟩)
  change Bool.xor (t i.1) (ξ (.inl (address b t i.1))) =
    Bool.xor (t' i.1) (ξ (.inl (address b t' i.1)))
  unfold address
  rw [hi, show t i.1 = t' i.1 from congrFun h i]

def twistPrefix (ξ : Seed) (b : Stream) (n : ℕ) (p : Fin n → Bool) : Fin n → Bool :=
  tapePrefix n (twist ξ b (padPrefix n p))

lemma twist_prefix_factor (ξ : Seed) (b t : Stream) (n : ℕ) :
    tapePrefix n (twist ξ b t) = twistPrefix ξ b n (tapePrefix n t) := by
  apply twist_prefix_congr
  funext i
  exact (padPrefix_short (tapePrefix n t) i).symm

lemma twistPrefix_surjective (ξ : Seed) (b : Stream) (n : ℕ) :
    Function.Surjective (twistPrefix ξ b n) := by
  intro p
  let t := untwist ξ b (padPrefix n p)
  refine ⟨tapePrefix n t, ?_⟩
  rw [← twist_prefix_factor, twist_untwist]
  exact funext (fun i => padPrefix_short p i)

lemma fairBit_singleton (a : Bool) : fairBit {a} = (2 : ℝ≥0∞)⁻¹ := by
  cases a <;> simp [fairBit]

lemma prefix_twist_fair (ξ : Seed) (b : Stream) (n : ℕ) :
    (fair (Fin n)).map (twistPrefix ξ b n) = fair (Fin n) := by
  classical
  have hs := twistPrefix_surjective ξ b n
  have hi : Function.Injective (twistPrefix ξ b n) := Finite.injective_iff_surjective.2 hs
  apply Measure.ext_iff_singleton.2
  intro p
  obtain ⟨q,hq⟩ := hs p
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton p)]
  have hp : twistPrefix ξ b n ⁻¹' {p} = {q} := by
    ext a
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun ha => hi (ha.trans hq.symm), fun ha => ha.symm ▸ hq⟩
  rw [hp]
  change Measure.infinitePi _ {q} = Measure.infinitePi _ {p}
  simp only [Measure.infinitePi_singleton_of_fintype, fairBit_singleton]

lemma twist_measurePreserving (ξ : Seed) (b : Stream) :
    MeasurePreserving (twist ξ b) (fair ℕ) (fair ℕ) := by
  classical
  have hm : Measurable (twist ξ b) :=
    twist_measurable measurable_const measurable_const measurable_id
  refine ⟨hm, Measure.eq_infinitePi _ ?_⟩
  intro s u hu
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ∀ i ∈ s, i < n :=
    ⟨s.sup id + 1, fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
  let B : Set (Fin n → Bool) :=
    {p | ∀ i : s, p ⟨i.1, hn i.1 i.2⟩ ∈ u i.1}
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  have hpi : (s : Set ℕ).pi u = (tapePrefix n) ⁻¹' B := by
    ext x
    exact ⟨fun hx i => hx i.1 i.2, fun hx i hi => hx ⟨i,hi⟩⟩
  have hp : Measurable (tapePrefix n) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply i.1
  have hP : (fair ℕ).map (tapePrefix n) = fair (Fin n) :=
    fair_map_injective Fin.val Fin.val_injective
  have hf : tapePrefix n ∘ twist ξ b = twistPrefix ξ b n ∘ tapePrefix n :=
    funext (fun x => twist_prefix_factor ξ b x n)
  have he : ((fair ℕ).map (twist ξ b)).map (tapePrefix n) = (fair ℕ).map (tapePrefix n) := by
    rw [Measure.map_map hp hm, hf, ← Measure.map_map Measurable.of_discrete hp, hP,
      prefix_twist_fair]
  have hval := congrArg (fun ν : Measure (Fin n → Bool) => ν B) he
  rw [Measure.map_apply hp hB, Measure.map_apply hp hB, ← hpi] at hval
  exact hval.trans (Measure.infinitePi_pi _ (fun i _ => hu i))


lemma labeled_twist_measurePreserving {Z : Type*} [MeasurableSpace Z] (ζ : Measure Z)
    [SigmaFinite ζ] {b : Z → Stream} (hb : Measurable b) (ξ : Seed) :
    MeasurePreserving (fun (z : Z × Stream) => (z.1,twist ξ (b z.1) z.2))
      (ζ.prod (fair ℕ)) (ζ.prod (fair ℕ)) := by
  classical
  let f : Z × Stream → Z × Stream := fun z => (z.1,twist ξ (b z.1) z.2)
  have hm : Measurable f := measurable_fst.prodMk
    (twist_measurable measurable_const (hb.comp measurable_fst) measurable_snd)
  have h : ((ζ.prod (fair ℕ)).map f) = ζ.prod (fair ℕ) := by
    apply (Measure.prod_eq _).symm
    intro s t hs ht
    rw [Measure.map_apply hm (hs.prod ht), Measure.prod_apply (hm (hs.prod ht))]
    have he (z : Z) : Prod.mk z ⁻¹' (f ⁻¹' (s ×ˢ t)) =
        if z ∈ s then twist ξ (b z) ⁻¹' t else ∅ := by
      classical
      ext x
      by_cases hz : z ∈ s <;> simp [f,hz]
    have hf (z : Z) : fair ℕ (Prod.mk z ⁻¹' (f ⁻¹' (s ×ˢ t))) =
        s.indicator (fun _ => fair ℕ t) z := by
      classical
      rw [he]
      by_cases hz : z ∈ s
      · simp only [hz, ↓reduceIte, indicator_of_mem]
        rw [← Measure.map_apply (twist_measurePreserving ξ (b z)).measurable ht,
          (twist_measurePreserving ξ (b z)).map_eq]
      · simp [hz]
    simp_rw [hf]
    rw [lintegral_indicator hs, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, mul_comm]
  exact ⟨hm,h⟩


lemma untwist_measurable {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → Seed} (hξ : Measurable ξ) {b y : Ω → Stream} (hb : Measurable b) (hy : Measurable y) :
    Measurable (fun x => untwist (ξ x) (b x) (y x)) := by
  classical
  refine measurable_pi_iff.2 fun n => ?_
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let h : Ω → Stream := fun x i => if i < n then untwist (ξ x) (b x) (y x) i else false
    have hm : Measurable h := measurable_pi_iff.2 fun j => by
      by_cases hj : j < n
      · simpa [h,hj] using ih j hj
      · simp [h,hj]
    have he : (fun x => untwist (ξ x) (b x) (y x) n) =
        fun x => Bool.xor (y x n) (ξ x (.inl (address (b x) (h x) n))) := by
      funext x
      rw [untwist_step]
      have hf : tapePrefix n (untwist (ξ x) (b x) (y x)) = tapePrefix n (h x) := by
        funext i
        simp [tapePrefix,h,i.2]
      simp only [address,hf]
    rw [he]
    exact (Measurable.of_discrete (f := fun v : Bool × Bool => Bool.xor v.1 v.2)).comp
      (((measurable_pi_apply n).comp hy).prodMk (seed_eval_measurable hξ hb hm n))

def labeledTwistEquiv {Z : Type*} [MeasurableSpace Z] {b : Z → Stream}
    (hb : Measurable b) (ξ : Seed) : (Z × Stream) ≃ᵐ (Z × Stream) where
  toFun z := (z.1,twist ξ (b z.1) z.2)
  invFun z := (z.1,untwist ξ (b z.1) z.2)
  left_inv z := Prod.ext rfl (untwist_twist ξ (b z.1) z.2)
  right_inv z := Prod.ext rfl (twist_untwist ξ (b z.1) z.2)
  measurable_toFun := measurable_fst.prodMk
    (twist_measurable measurable_const (hb.comp measurable_fst) measurable_snd)
  measurable_invFun := measurable_fst.prodMk
    (untwist_measurable measurable_const (hb.comp measurable_fst) measurable_snd)


theorem ae_simultaneous_pair_avoidance {Ω : Type*} [MeasurableSpace Ω]
    {b t : Ω → Stream} (hb : Measurable b) (ht : Measurable t)
    (κ : ℕ → Measure (Ω × Ω)) [∀ i, SFinite (κ i)]
    (Bad : ℕ → Set ((Ω × Ω) × (Stream × Stream))) (hBad : ∀ i, MeasurableSet (Bad i))
    (hnull : ∀ i, ∀ᵐ w ∂κ i,
      (b w.1, t w.1) ≠ (b w.2, t w.2) →
        ((fair ℕ).prod (fair ℕ)) (Prod.mk w ⁻¹' Bad i) = 0) :
    ∀ᵐ ξ ∂fair SeedIndex, ∀ i, ∀ᵐ w ∂κ i,
      (b w.1, t w.1) ≠ (b w.2, t w.2) →
        (w, (twist ξ (b w.1) (t w.1), twist ξ (b w.2) (t w.2))) ∉ Bad i := by
  let sep : Ω × Ω → Prop := fun w => (b w.1, t w.1) ≠ (b w.2, t w.2)
  let F : (Ω × Ω) × Seed → (Ω × Ω) × (Stream × Stream) := fun z => (z.1,
    (twist z.2 (b z.1.1) (t z.1.1), twist z.2 (b z.1.2) (t z.1.2)))
  have mF : Measurable F := measurable_fst.prodMk
    ((twist_measurable measurable_snd (hb.comp (measurable_fst.comp measurable_fst))
      (ht.comp (measurable_fst.comp measurable_fst))).prodMk
      (twist_measurable measurable_snd (hb.comp (measurable_snd.comp measurable_fst))
        (ht.comp (measurable_snd.comp measurable_fst))))
  have msep : MeasurableSet {w | sep w} := by
    apply MeasurableSet.compl
    exact measurableSet_eq_fun
      ((hb.comp measurable_fst).prodMk (ht.comp measurable_fst))
      ((hb.comp measurable_snd).prodMk (ht.comp measurable_snd))
  have h₁ (i : ℕ) : ∀ᵐ ξ ∂fair SeedIndex, ∀ᵐ w ∂κ i, sep w → F (w,ξ) ∉ Bad i := by
    have hm : MeasurableSet {z : (Ω × Ω) × Seed | sep z.1 → F z ∉ Bad i} := by
      have he : {z : (Ω × Ω) × Seed | sep z.1 → F z ∉ Bad i} =
          ((Prod.fst ⁻¹' {w | sep w}) ∩ (F ⁻¹' Bad i))ᶜ := by
        ext z; simp [imp_iff_not_or]
      rw [he]
      exact ((msep.preimage measurable_fst).inter ((hBad i).preimage mF)).compl
    apply (Measure.ae_ae_comm hm).1
    filter_upwards [hnull i] with w hw
    by_cases hx : sep w
    · simp only [hx, true_implies]
      let A := Prod.mk w ⁻¹' Bad i
      let T : Seed → Stream × Stream := fun ξ =>
        (twist ξ (b w.1) (t w.1), twist ξ (b w.2) (t w.2))
      have mA : MeasurableSet A := (hBad i).preimage (measurable_const.prodMk measurable_id)
      have mT : Measurable T :=
        (twist_measurable measurable_id measurable_const measurable_const).prodMk
        (twist_measurable measurable_id measurable_const measurable_const)
      have h0 := (pair_input_absolutelyContinuous (b w.1) (t w.1) (b w.2) (t w.2) hx) (hw hx)
      rw [Measure.map_apply mT mA] at h0
      rw [ae_iff]
      change (fair SeedIndex) {ξ | ¬ ¬ (w,T ξ) ∈ Bad i} = 0
      change (fair SeedIndex) {ξ | (w,T ξ) ∈ Bad i} = 0 at h0
      simpa only [not_not] using h0
    · exact Filter.Eventually.of_forall (fun _ h => (hx h).elim)
  exact ae_all_iff.2 h₁


theorem ae_simultaneous_single_avoidance {Ω : Type*} [MeasurableSpace Ω]
    {b t : Ω → Stream} (hb : Measurable b) (ht : Measurable t)
    (κ : ℕ → Measure Ω) [∀ i, SFinite (κ i)]
    (Bad : ℕ → Set (Ω × Stream)) (hBad : ∀ i, MeasurableSet (Bad i))
    (hnull : ∀ i, ∀ᵐ w ∂κ i, (fair ℕ) (Prod.mk w ⁻¹' Bad i) = 0) :
    ∀ᵐ ξ ∂fair SeedIndex, ∀ i, ∀ᵐ w ∂κ i,
      (w, twist ξ (b w) (t w)) ∉ Bad i := by
  let F : Ω × Seed → Ω × Stream := fun z => (z.1, twist z.2 (b z.1) (t z.1))
  have mF : Measurable F := measurable_fst.prodMk
    (twist_measurable measurable_snd (hb.comp measurable_fst) (ht.comp measurable_fst))
  apply ae_all_iff.2
  intro i
  apply (Measure.ae_ae_comm ((hBad i).preimage mF).compl).1
  filter_upwards [hnull i] with w hw
  let A := Prod.mk w ⁻¹' Bad i
  let T : Seed → Stream := fun ξ => twist ξ (b w) (t w)
  have mA : MeasurableSet A := (hBad i).preimage (measurable_const.prodMk measurable_id)
  have mT : Measurable T := twist_measurable measurable_id measurable_const measurable_const
  have h0 : (fair SeedIndex).map T A = 0 := by rw [fixed_input_fair]; exact hw
  rw [Measure.map_apply mT mA] at h0
  rw [ae_iff]
  change (fair SeedIndex) {ξ | ¬ ¬ (w,T ξ) ∈ Bad i} = 0
  change (fair SeedIndex) {ξ | (w,T ξ) ∈ Bad i} = 0 at h0
  simpa only [not_not] using h0

noncomputable instance fairStream_nullSingleton : NullSingletonClass (fair ℕ) where
  measure_singleton x := by
    by_contra hn
    let f (i : ℕ) : Stream := fun j => decide (i = j)
    have hf : Function.Injective f := by
      intro i j hij
      simpa [f, eq_comm] using (congrFun hij i).symm
    have hs (y : Stream) : fair ℕ {x} = fair ℕ {y} := by
      let a : Stream := fun n => Bool.xor (y n) (x n)
      have hp : shift a ⁻¹' {y} = {x} := by
        ext r
        simp only [mem_preimage, mem_singleton_iff]
        constructor
        · intro h
          funext n
          have hn := congrFun h n
          change Bool.xor (Bool.xor (y n) (x n)) (r n) = y n at hn
          have aux (a b c : Bool) : Bool.xor (Bool.xor a b) c = a → c = b := by
            cases a <;> cases b <;> cases c <;> decide
          exact aux _ _ _ hn
        · rintro rfl
          funext n
          simp [shift,a]
      rw [← hp, ← Measure.map_apply (measurable_shift a) (measurableSet_singleton y), fair_map_shift]
    exact (measure_ne_top _ _) ((infinite_range_of_injective hf).meas_eq_top
      ⟨_, hn, fun y _ => (hs y).le⟩)


end
end InvariantsUniversality.Transport.Transfer


open MeasureTheory Set
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
noncomputable section

def classSet {X : Type*} (R : Set (X × X)) (x : X) : Set X :=
  {y | (x,y) ∈ R}

def visibleClass {X : Type*} [MeasurableSpace X] (R : Set (X × X)) (μ : Measure X) (x : X) :
    Measure X := μ.restrict (classSet R x)

lemma measurable_classSet {X : Type*} [MeasurableSpace X] {R : Set (X × X)}
    (hR : MeasurableSet R) (x : X) : MeasurableSet (classSet R x) :=
  hR.preimage (measurable_const.prodMk measurable_id)

lemma classSet_eq_of_rel {X : Type*} {R : Set (X × X)}
    (hE : Equivalence (fun x y => (x,y) ∈ R)) {x y : X} (h : (x,y) ∈ R) :
    classSet R x = classSet R y := by
  ext z
  exact ⟨fun h' => hE.trans (hE.symm h) h', fun h' => hE.trans h h'⟩

lemma classSet_disjoint_of_not_rel {X : Type*} {R : Set (X × X)}
    (hE : Equivalence (fun x y => (x,y) ∈ R)) {x y : X} (h : (x,y) ∉ R) :
    Disjoint (classSet R x) (classSet R y) :=
  Set.disjoint_left.2 fun _ hx hy => h (hE.trans hx (hE.symm hy))

lemma visibleClass_eq_of_rel {X : Type*} [MeasurableSpace X] {R : Set (X × X)}
    (hE : Equivalence (fun x y => (x,y) ∈ R)) (μ : Measure X) {x y : X}
    (h : (x,y) ∈ R) : visibleClass R μ x = visibleClass R μ y := by
  unfold visibleClass
  rw [classSet_eq_of_rel hE h]

lemma rel_of_visibleClass_eq_nonzero {X : Type*} [MeasurableSpace X] {R : Set (X × X)}
    (hR : MeasurableSet R) (hE : Equivalence (fun x y => (x,y) ∈ R))
    {μ : Measure X} {x y : X} (he : visibleClass R μ x = visibleClass R μ y)
    (hn : visibleClass R μ x ≠ 0) : (x,y) ∈ R := by
  by_contra h
  apply hn
  apply Measure.restrict_eq_zero.2
  have he' := congrArg (fun η : Measure X => η (classSet R x)) he
  change (μ.restrict (classSet R x)) (classSet R x) =
    (μ.restrict (classSet R y)) (classSet R x) at he'
  rwa [Measure.restrict_apply_self, Measure.restrict_apply (measurable_classSet hR x),
    (classSet_disjoint_of_not_rel hE h).inter_eq, measure_empty] at he'


theorem visibleClass_countable {X : Type*} [MeasurableSpace X] {R : Set (X × X)}
    (hR : MeasurableSet R) (hE : Equivalence (fun x y => (x,y) ∈ R))
    (μ : Measure X) [SFinite μ] : (Set.range (visibleClass R μ)).Countable := by
  classical
  let V := {η : Measure X | η ∈ Set.range (visibleClass R μ) ∧ η ≠ 0}
  let x (η : V) : X := η.2.1.choose
  have hx (η : V) : visibleClass R μ (x η) = η.1 := η.2.1.choose_spec
  have hd : Pairwise (fun η η' : V => Disjoint (classSet R (x η)) (classSet R (x η'))) := by
    intro η η' hne
    apply classSet_disjoint_of_not_rel hE
    intro hrel
    exact hne (Subtype.ext ((hx η).symm.trans ((visibleClass_eq_of_rel hE μ hrel).trans (hx η'))))
  have hp := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ)
    (fun η : V => measurable_classSet hR (x η)) hd
  have hu : { η : V | 0 < μ (classSet R (x η)) } = univ := by
    ext η
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    change 0 < μ (classSet R (x η))
    apply pos_iff_ne_zero.2
    intro hz
    exact η.2.2 ((hx η).symm.trans (Measure.restrict_eq_zero.2 hz))
  rw [hu] at hp
  have hV : V.Countable := Set.countable_coe_iff.mp (Set.countable_univ_iff.mp hp)
  refine (hV.union (Set.countable_singleton 0)).mono ?_
  intro η hη
  by_cases h : η = 0
  · exact Or.inr h
  · exact Or.inl ⟨hη,h⟩


theorem zero_visibleClass_annihilates {X : Type*} [MeasurableSpace X]
    {R : Set (X × X)} (hE : Equivalence (fun x y => (x,y) ∈ R))
    {μ κ : Measure X} (hκ : κ ≪ μ)
    (hzero : κ {x | visibleClass R μ x ≠ 0} = 0) (y : X) :
    κ (classSet R y) = 0 := by
  by_cases hy : visibleClass R μ y = 0
  · exact hκ (Measure.restrict_eq_zero.mp hy)
  · apply measure_mono_null _ hzero
    exact fun x hx h => hy ((visibleClass_eq_of_rel hE μ hx).trans h)


theorem measurable_visibleClass_chart {Z U X : Type*}
    [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace X]
    (ν : Measure U) [SFinite ν] {Y : Z × U → X} (hY : Measurable Y)
    {R : Set (X × X)} (hR : MeasurableSet R) :
    Measurable (fun (p : Z × X) => visibleClass R (ν.map (fun u => Y (p.1,u))) p.2) := by
  apply Measure.measurable_measure.2
  intro S hS
  let H : (Z × X) × U → X := fun p => Y (p.1.1,p.2)
  have mH : Measurable H := hY.comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  let B : Set ((Z × X) × U) :=
    {p | (p.1.2,H p) ∈ R ∧ H p ∈ S}
  have mB : MeasurableSet B := (((measurable_snd.comp measurable_fst).prodMk mH) hR).inter (mH hS)
  have he (p : Z × X) : visibleClass R (ν.map (fun u => Y (p.1,u))) p.2 S =
      ν (Prod.mk p ⁻¹' B) := by
    have hm : Measurable (fun u => Y (p.1,u)) :=
      hY.comp (measurable_const.prodMk measurable_id)
    rw [visibleClass, Measure.restrict_apply hS,
      Measure.map_apply hm (hS.inter (measurable_classSet hR p.2))]
    congr 1
    ext u
    exact and_comm
  simp_rw [he]
  exact measurable_measure_prodMk_left mB

lemma countable_range_positive_cell_ae {U C : Type*} [MeasurableSpace U] [MeasurableSpace C]
    [MeasurableSingletonClass C] {μ : Measure U} {c : U → C}
    (hr : (Set.range c).Countable) :
    ∀ᵐ x ∂μ, 0 < μ (c ⁻¹' {c x}) := by
  rw [ae_iff]
  let V : Set C := {r | r ∈ Set.range c ∧ μ (c ⁻¹' {r}) = 0}
  let hCount : Countable V := Set.countable_coe_iff.mp (hr.mono fun _ h => h.1)
  have he : {a | ¬0 < μ (c ⁻¹' {c a})} ⊆ ⋃ r : V, c ⁻¹' {r.1} := fun a ha => by
    have h : μ (c ⁻¹' {c a}) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp ha)
    exact mem_iUnion.2 ⟨⟨c a, mem_range_self a,h⟩,rfl⟩
  exact measure_mono_null he (measure_iUnion_null fun r => r.2.2)

lemma measurable_cellMass {Z U C : Type*} [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace C]
    [MeasurableEq C] (μ : Measure U) [SFinite μ] {c : Z × U → C} (hc : Measurable c) :
    Measurable (fun p : Z × U => μ {u | c (p.1,u) = c p}) := by
  have hs : MeasurableSet {q : (Z × U) × U | c (q.1.1,q.2) = c q.1} :=
    measurableSet_eq_fun
      (hc.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      (hc.comp measurable_fst)
  exact measurable_measure_prodMk_left hs


theorem countable_cell_fiberwise_good {Z U C : Type*}
    [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace C] [MeasurableEq C]
    [MeasurableSingletonClass C] (η : Measure Z) (μ : Measure U) [SFinite μ]
    {c : Z × U → C} (hc : Measurable c)
    (hcount : ∀ z, (Set.range (fun u => c (z,u))).Countable) :
    ∀ᵐ p ∂η.prod μ, 0 < μ {u | c (p.1,u) = c p} := by
  apply (Measure.ae_prod_iff_ae_ae
    (measurableSet_lt measurable_const (measurable_cellMass μ hc))).2
  exact Filter.Eventually.of_forall fun z =>
    countable_range_positive_cell_ae (hcount z)



def visibleCode {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (μ : Measure X) (s : Finset ℕ) : ℝ≥0∞ :=
  μ (⋂ i ∈ s, MeasurableSpace.natGeneratingSequence X i)

lemma visibleCode_measurable {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] :
    Measurable (visibleCode (X := X)) := by
  refine measurable_pi_iff.2 fun s => Measure.measurable_coe ?_
  exact MeasurableSet.biInter s.countable_toSet
    (fun i _ => MeasurableSpace.measurableSet_natGeneratingSequence (α := X) i)

lemma visibleCode_detects_finiteMeasure {X : Type*} [m : MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X]
    {μ ν : Measure X} [IsFiniteMeasure μ] (he : visibleCode μ = visibleCode ν) : μ = ν := by
  classical
  let C (s : Finset ℕ) := ⋂ i ∈ s, MeasurableSpace.natGeneratingSequence X i
  let A := Set.range C
  have hu : univ ∈ A := ⟨∅, by simp [C]⟩
  have hpi : IsPiSystem A := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    refine ⟨s ∪ t, ?_⟩
    ext x
    simp only [C, mem_iInter, Finset.mem_union, mem_inter_iff]
    exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
      fun h i hi => hi.elim (h.1 i) (h.2 i)⟩
  have hm : m = MeasurableSpace.generateFrom A := by
    apply le_antisymm
    · rw [← MeasurableSpace.generateFrom_natGeneratingSequence (α := X)]
      apply MeasurableSpace.generateFrom_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨{i}, by simp [C]⟩
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨s,rfl⟩
      exact MeasurableSet.biInter s.countable_toSet
        (fun i _ => MeasurableSpace.measurableSet_natGeneratingSequence (α := X) i)
  exact Measure.ext_of_generateFrom_of_iUnion A (fun _ => univ) hm hpi
    (iUnion_const _) (fun _ => hu) (fun _ => measure_ne_top _ _)
    (by rintro _ ⟨s,rfl⟩; exact congrFun he s)


end
end InvariantsUniversality.Transport.Transfer


open scoped ENNReal Topology MeasureTheory
open MeasureTheory Set Filter

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.ConditionalRead

noncomputable section

variable {A : Type*} [MeasurableSpace A]

def readReal (ρ : Measure (A × ℝ)) (z : A × ℝ) : A × ℝ :=
  (z.1, cdf ρ z.1 z.2)

def writeReal (ρ : Measure (A × ℝ)) (z : A × ℝ) : A × ℝ :=
  (z.1, quantile (cdf ρ) z)

lemma measurable_readReal (ρ : Measure (A × ℝ)) : Measurable (readReal ρ) :=
  measurable_fst.prodMk (measurable_joint_cdf ρ)

lemma measurable_writeReal (ρ : Measure (A × ℝ)) : Measurable (writeReal ρ) :=
  measurable_fst.prodMk (measurable_cdf_quantile ρ)


theorem real_chart_two_sided (ρ : Measure (A × ℝ)) [IsFiniteMeasure ρ]
    (hd : ∀ᵐ a ∂ρ.fst, NullSingletonClass (conditionalReal ρ a)) :
    MeasurePreserving (readReal ρ) ρ (ρ.fst.prod uniformReal) ∧
    MeasurePreserving (writeReal ρ) (ρ.fst.prod uniformReal) ρ ∧
    (∀ᵐ z ∂ρ.fst.prod uniformReal, readReal ρ (writeReal ρ z) = z) ∧
    (∀ᵐ z ∂ρ, writeReal ρ (readReal ρ z) = z) := by
  have hG : MeasurePreserving (writeReal ρ) (ρ.fst.prod uniformReal) ρ :=
    ⟨measurable_writeReal _, exact_real_replay _⟩
  have hH : MeasurePreserving (readReal ρ) ρ (ρ.fst.prod uniformReal) :=
    ⟨measurable_readReal _, joint_cdf_is_uniform_of_conditional_diffuse _ hd⟩
  have hHG2 : ∀ᵐ z ∂ρ.fst.prod uniformReal, (readReal ρ (writeReal ρ z)).2 = z.2 := by
    have hm : Measurable (fun z => cdf ρ z.1 (quantile (cdf ρ) z)) :=
      (measurable_joint_cdf ρ).comp (measurable_writeReal ρ)
    change ∀ᵐ z : A × ℝ ∂ρ.fst.prod uniformReal, cdf ρ z.1 (quantile (cdf ρ) z) = z.2
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm measurable_snd)]
    filter_upwards [hd] with a ha
    filter_upwards [ae_uniformReal_between] with u hu
    exact cdf_at_quantile_of_noAtoms ρ a ha hu
  have hHG : ∀ᵐ z ∂ρ.fst.prod uniformReal, readReal ρ (writeReal ρ z) = z :=
    hHG2.mono fun z hz => Prod.ext rfl hz
  have hGH2 : ∀ᵐ z ∂ρ, (writeReal ρ (readReal ρ z)).2 = z.2 := by
    have hm : Measurable (fun z => (writeReal ρ (readReal ρ z)).2) :=
      measurable_snd.comp (hG.measurable.comp hH.measurable)
    have hx : ∀ᵐ z ∂(ρ.fst.prod uniformReal).map (writeReal ρ),
        (writeReal ρ (readReal ρ z)).2 = z.2 :=
      (ae_map_iff hG.measurable.aemeasurable (measurableSet_eq_fun hm measurable_snd)).2
        (hHG.mono fun _ hz => congrArg (fun x => (writeReal ρ x).2) hz)
    rwa [hG.map_eq] at hx
  exact ⟨hH,hG,hHG,hGH2.mono fun z hz => Prod.ext rfl hz⟩

theorem exists_observation_chart {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] [MeasurableEq A] (μ : Measure Y) [IsFiniteMeasure μ]
    {S : Y → A} (hS : Measurable S)
    (hd : ∀ᵐ a ∂μ.map S, NullSingletonClass (conditionalStandard (observationLaw μ S) a)) :
    ∃ U : Y → ℝ, ∃ Q : A × ℝ → Y,
      MeasurePreserving (fun y => (S y,U y)) μ ((μ.map S).prod uniformReal) ∧
      MeasurePreserving Q ((μ.map S).prod uniformReal) μ ∧
      (∀ᵐ y ∂μ, Q (S y,U y) = y) ∧
      (∀ᵐ p ∂(μ.map S).prod uniformReal, (S (Q p),U (Q p)) = p) := by
  let e := embeddingReal Y
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal Y
  let η := encode (observationLaw μ S)
  let E : Y → A × ℝ := fun y => (S y,e y)
  have hE : Measurable E := hS.prodMk he.measurable
  have heη : μ.map E = η := by
    change μ.map E = (μ.map (fun y => (S y,y))).map (fun z : A × Y => (z.1,e z.2))
    have m₁ : Measurable (fun y : Y => (S y,y)) := hS.prodMk measurable_id
    have m₂ : Measurable (fun z : A × Y => (z.1,e z.2)) :=
      measurable_fst.prodMk (he.measurable.comp measurable_snd)
    rw [Measure.map_map m₂ m₁]
    rfl
  have hmarg : η.fst = μ.map S := (encode_fst _).trans (observationLaw_fst _ hS)
  have hd' : ∀ᵐ a ∂η.fst, NullSingletonClass (conditionalReal η a) := by
    rw [encode_fst, ← ae_diffuse_conditionalStandard_iff_real, observationLaw_fst _ hS]
    exact hd
  obtain ⟨hH,hG,_,hInv⟩ := real_chart_two_sided η hd'
  let U : Y → ℝ := fun y => (readReal η (E y)).2
  let Q : A × ℝ → Y := fun p => he.invFun (writeReal η p).2
  have hreal : MeasurePreserving E μ η := ⟨hE,heη⟩
  have hread : MeasurePreserving (fun y => (S y,U y)) μ ((μ.map S).prod uniformReal) := by
    rw [← hmarg]
    exact hH.comp hreal
  have hQ : Measurable Q := he.measurable_invFun.comp (measurable_snd.comp hG.measurable)
  have hwrite : MeasurePreserving Q ((μ.map S).prod uniformReal) μ := by
    refine ⟨hQ,?_⟩
    rw [← hmarg]
    change ((η.fst.prod uniformReal).map ((he.invFun ∘ Prod.snd) ∘ writeReal η)) = μ
    rw [← Measure.map_map (he.measurable_invFun.comp measurable_snd) hG.measurable,
      hG.map_eq, ← heη, Measure.map_map (he.measurable_invFun.comp measurable_snd) hE]
    have h : (he.invFun ∘ Prod.snd) ∘ E = id := funext fun y => he.leftInverse_invFun y
    rw [h,Measure.map_id]
  have hinv : ∀ᵐ y ∂μ, Q (S y,U y) = y := by
    have h : ∀ᵐ y ∂μ, writeReal η (readReal η (E y)) = E y := by
      exact ae_of_ae_map (μ := μ) (p := fun z => writeReal η (readReal η z) = z)
        hE.aemeasurable (by rwa [heη])
    exact h.mono fun y hy =>
      (congrArg (fun z : A × ℝ => he.invFun z.2) hy).trans (he.leftInverse_invFun y)
  have hout : ∀ᵐ p ∂(μ.map S).prod uniformReal, (S (Q p),U (Q p)) = p := by
    let h (p : A × ℝ) := (S (Q p),U (Q p))
    have mh : Measurable h := hread.measurable.comp hwrite.measurable
    have heq : MeasurableSet {p | h p = p} := by
      simp only [Prod.ext_iff]
      exact (measurableSet_eq_fun (measurable_fst.comp mh) measurable_fst).inter
        (measurableSet_eq_fun (measurable_snd.comp mh) measurable_snd)
    have hx : ∀ᵐ p ∂μ.map (fun y => (S y,U y)), h p = p :=
      (ae_map_iff hread.measurable.aemeasurable heq).2
        (hinv.mono fun y hy => congrArg (fun y => (S y,U y)) hy)
    rwa [hread.map_eq] at hx
  exact ⟨U,Q,hread,hwrite,hinv,hout⟩

theorem exists_unconditional_uniform_iso {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
    [Nonempty Y] (μ : Measure Y) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ U : Y → ℝ, ∃ Q : ℝ → Y,
      MeasurePreserving U μ uniformReal ∧ MeasurePreserving Q uniformReal μ ∧
      (∀ᵐ y ∂μ, Q (U y) = y) ∧ (∀ᵐ u ∂uniformReal, U (Q u) = u) := by
  let S : Y → Unit := fun _ => ()
  have hS : Measurable S := measurable_const
  have hd : ∀ᵐ a ∂μ.map S, NullSingletonClass (conditionalStandard (observationLaw μ S) a) :=
    .of_forall fun a => by cases a; rw [conditionalStandard_constant_eq μ]; infer_instance
  obtain ⟨U,Q,hread,hwrite,hinv,hout⟩ := exists_observation_chart μ hS hd
  have hprod : (μ.map S).prod uniformReal = uniformReal.map (Prod.mk ()) := by
    rw [show μ.map S = Measure.dirac () by simp [S,Measure.map_const],
      Measure.dirac_prod]
  have hmk : MeasurePreserving (Prod.mk ()) uniformReal ((μ.map S).prod uniformReal) :=
    ⟨measurable_prodMk_left,hprod.symm⟩
  have hsnd : MeasurePreserving Prod.snd ((μ.map S).prod uniformReal) uniformReal := by
    refine ⟨measurable_snd,?_⟩
    rw [Measure.map_snd_prod,Measure.map_apply hS MeasurableSet.univ, preimage_univ,
      measure_univ,one_smul]
  refine ⟨U,fun u => Q ((),u),hsnd.comp hread,hwrite.comp hmk,hinv,?_⟩
  have he := ae_of_ae_map hmk.measurable.aemeasurable (hmk.map_eq.symm ▸ hout)
  exact he.mono fun u h => congrArg Prod.snd h


end
end InvariantsUniversality.Transport.Transfer

open scoped ENNReal
open MeasureTheory Set Filter

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.ConditionalRead

noncomputable section

private lemma pullPreserving {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {f : A → B} {P : B → Prop}
    (hf : MeasurePreserving f μ ν) (h : ∀ᵐ y ∂ν, P y) :
    ∀ᵐ x ∂μ, P (f x) :=
  ae_of_ae_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ h)

private lemma preserving_spare {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (η : Measure A) {μ : Measure B} {ν : Measure C} [SFinite μ]
    {f : B → C} (hf : MeasurePreserving f μ ν) :
    MeasurePreserving (Prod.map (id : A → A) f) (η.prod μ) (η.prod ν) := by
  refine ⟨measurable_fst.prodMk (hf.measurable.comp measurable_snd),?_⟩
  rw [← Measure.map_prod_map _ _ measurable_id hf.measurable,Measure.map_id,hf.map_eq]


theorem exists_observation_fair_chart {A Y : Type*} [MeasurableSpace A] [MeasurableEq A]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure Y) [IsFiniteMeasure μ] {S : Y → A} (mS : Measurable S)
    (hd : ∀ᵐ a ∂μ.map S, NullSingletonClass (conditionalStandard (observationLaw μ S) a)) :
    ∃ U : Y → Stream, ∃ Q : A × Stream → Y,
      MeasurePreserving (fun y => (S y,U y)) μ ((μ.map S).prod (fair ℕ)) ∧
      MeasurePreserving Q ((μ.map S).prod (fair ℕ)) μ ∧
      (∀ᵐ y ∂μ, Q (S y,U y) = y) ∧
      (∀ᵐ p ∂(μ.map S).prod (fair ℕ), (S (Q p),U (Q p)) = p) := by
  obtain ⟨U,Q,hread,hwrite,hinv,hout⟩ := exists_observation_chart μ mS hd
  obtain ⟨F,G,hF,hG,hGF,hFG⟩ := exists_unconditional_uniform_iso (fair ℕ)
  let E : Y → A × ℝ := fun y => (S y,U y)
  let R : A × ℝ → A × Stream := Prod.map id G
  let W : A × Stream → A × ℝ := Prod.map id F
  let D : Y → A × Stream := R ∘ E
  let J : A × Stream → Y := Q ∘ W
  have hR : MeasurePreserving R ((μ.map S).prod uniformReal) ((μ.map S).prod (fair ℕ)) :=
    preserving_spare _ hG
  have hW : MeasurePreserving W ((μ.map S).prod (fair ℕ)) ((μ.map S).prod uniformReal) :=
    preserving_spare _ hF
  have hWR : ∀ᵐ p ∂(μ.map S).prod uniformReal, W (R p) = p := by
    have he : ∀ᵐ p : A × ℝ ∂(μ.map S).prod uniformReal, F (G p.2) = p.2 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
        ((hF.measurable.comp hG.measurable).comp measurable_snd) measurable_snd)).2
          (Filter.Eventually.of_forall fun _ => hFG)
    exact he.mono fun _ h => Prod.ext rfl h
  have hRW : ∀ᵐ p ∂(μ.map S).prod (fair ℕ), R (W p) = p := by
    have he : ∀ᵐ p : A × Stream ∂(μ.map S).prod (fair ℕ), G (F p.2) = p.2 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
        ((hG.measurable.comp hF.measurable).comp measurable_snd) measurable_snd)).2
          (Filter.Eventually.of_forall fun _ => hGF)
    exact he.mono fun _ h => Prod.ext rfl h
  have hleft : ∀ᵐ y ∂μ, J (D y) = y := by
    filter_upwards [hinv, pullPreserving hread hWR] with y hy hcomp
    change Q (W (R (E y))) = y
    rw [hcomp]
    exact hy
  have hright : ∀ᵐ p ∂(μ.map S).prod (fair ℕ), D (J p) = p := by
    filter_upwards [hRW, pullPreserving hW hout] with p hp hcomp
    change R (E (Q (W p))) = p
    change E (Q (W p)) = W p at hcomp
    rw [hcomp]
    exact hp
  exact ⟨G ∘ U,J,hR.comp hread,hwrite.comp hW,hleft,hright⟩


end
end InvariantsUniversality.Transport.Transfer


open MeasureTheory Set Filter
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer

noncomputable section

variable {Z U C : Type*} [MeasurableSpace Z] [MeasurableSpace U] [MeasurableSpace C]
variable [MeasurableEq C]

def labelCell (c : Z × U → C) (p : Z × C) : Set U := {u | c (p.1,u) = p.2}

lemma measurable_labelCell {c : Z × U → C} (hc : Measurable c) (p : Z × C) :
    MeasurableSet (labelCell c p) :=
  measurableSet_eq_fun (hc.comp (measurable_const.prodMk measurable_id)) measurable_const

lemma jointly_measurable_labelCell {c : Z × U → C} (hc : Measurable c) :
    MeasurableSet {q : (Z × C) × U | q.2 ∈ labelCell c q.1} :=
  measurableSet_eq_fun
    (hc.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    (measurable_snd.comp measurable_fst)

def cellRestrict (ν : Measure U) (c : Z × U → C) (p : Z × C) : Measure U :=
  ν.restrict (labelCell c p)

lemma measurable_cellRestrict (ν : Measure U) [SFinite ν]
    {c : Z × U → C} (hc : Measurable c) : Measurable (cellRestrict ν c) := by
  apply Measure.measurable_measure.2
  intro B hB
  let E : Set ((Z × C) × U) := {q | q.2 ∈ labelCell c q.1} ∩ (Prod.snd ⁻¹' B)
  have hE : MeasurableSet E :=
    (jointly_measurable_labelCell hc).inter (hB.preimage measurable_snd)
  have he (p : Z × C) : cellRestrict ν c p B = ν (Prod.mk p ⁻¹' E) := by
    rw [cellRestrict, Measure.restrict_apply hB]
    congr 1
    ext x
    exact and_comm
  simp_rw [he]
  exact measurable_measure_prodMk_left hE

def normCell (ν : Measure U) (c : Z × U → C) (p : Z × C) : Measure U :=
  if ν (labelCell c p) = 0 then ν else (ν (labelCell c p))⁻¹ • cellRestrict ν c p

omit [MeasurableSpace Z] [MeasurableSpace C] [MeasurableEq C] in
lemma normCell_probability (ν : Measure U) [IsProbabilityMeasure ν]
    (c : Z × U → C) (p : Z × C) : IsProbabilityMeasure (normCell ν c p) := by
  constructor
  by_cases h : ν (labelCell c p) = 0
  · simp [normCell,h]
  · simp only [normCell,h,↓reduceIte,Measure.smul_apply,cellRestrict,Measure.restrict_apply_univ,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel h (measure_ne_top _ _)

omit [MeasurableSpace Z] [MeasurableSpace C] [MeasurableEq C] in
lemma normCell_atomless (ν : Measure U) [NullSingletonClass ν]
    (c : Z × U → C) (p : Z × C) : NullSingletonClass (normCell ν c p) := by
  constructor
  intro x
  by_cases h : ν (labelCell c p) = 0
  · simp [normCell,h]
  · rw [normCell, ite_eq_right h, Measure.smul_apply, cellRestrict]
    have hn : (ν.restrict (labelCell c p)) {x} = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_le_self {x}).trans_eq (measure_singleton x))
    rw [hn, smul_zero]

lemma normCell_supported (ν : Measure U) [IsProbabilityMeasure ν] {c : Z × U → C}
    (hc : Measurable c) (p : Z × C) (h : ν (labelCell c p) ≠ 0) :
    normCell ν c p (labelCell c p)ᶜ = 0 := by
  rw [normCell,ite_eq_right h,Measure.smul_apply,cellRestrict,
    Measure.restrict_apply (measurable_labelCell hc p).compl,compl_inter_self,measure_empty,smul_zero]

omit [MeasurableSpace Z] [MeasurableSpace C] [MeasurableEq C] in
lemma normCell_mass_identity (ν : Measure U) [IsProbabilityMeasure ν] (c : Z × U → C)
    (p : Z × C) {B : Set U} (hB : MeasurableSet B) :
    ν (labelCell c p) * normCell ν c p B = ν (B ∩ labelCell c p) := by
  by_cases h : ν (labelCell c p) = 0
  · rw [h,zero_mul]
    exact (measure_mono_null inter_subset_right h).symm
  · rw [normCell,ite_eq_right h,Measure.smul_apply,cellRestrict,Measure.restrict_apply hB,smul_eq_mul,
      ← mul_assoc,ENNReal.mul_inv_cancel h (measure_ne_top _ _),one_mul]

lemma measurable_normCell (ν : Measure U) [IsProbabilityMeasure ν]
    {c : Z × U → C} (hc : Measurable c) : Measurable (normCell ν c) := by
  have hr := measurable_cellRestrict ν hc
  have hm : Measurable (fun p => ν (labelCell c p)) := by
    have h := (Measure.measurable_coe MeasurableSet.univ).comp hr
    simpa only [Function.comp_def,cellRestrict,Measure.restrict_apply_univ] using h
  apply Measure.measurable_measure.2
  intro B hB
  have hη : Measurable (fun p => cellRestrict ν c p B) := (Measure.measurable_coe hB).comp hr
  have he : (fun p => normCell ν c p B) =
      fun p => if ν (labelCell c p) = 0 then ν B
        else (ν (labelCell c p))⁻¹ * cellRestrict ν c p B := by
    funext p
    by_cases h : ν (labelCell c p) = 0 <;> simp [normCell,h,Measure.smul_apply]
  rw [he]
  exact Measurable.ite (hm (measurableSet_singleton 0)) measurable_const (hm.inv.mul hη)

omit [MeasurableSpace Z] [MeasurableSpace C] [MeasurableEq C] in
lemma normCell_absolutelyContinuous (ν : Measure U)
    (c : Z × U → C) (p : Z × C) : normCell ν c p ≪ ν := by
  by_cases h : ν (labelCell c p) = 0
  · simp only [normCell,ite_eq_left h]
    exact Measure.AbsolutelyContinuous.rfl
  · rw [normCell,ite_eq_right h]
    apply Measure.AbsolutelyContinuous.mk
    intro B hB h0
    rw [Measure.smul_apply,cellRestrict,Measure.restrict_apply hB,
      measure_mono_null inter_subset_left h0,smul_zero]



theorem normCell_fiber_integral (ν : Measure U) [IsProbabilityMeasure ν]
    {c : Z × U → C} (hc : Measurable c) (z : Z)
    (hcount : (Set.range (fun u => c (z,u))).Countable)
    {A : Set C} {B : Set U} (hB : MeasurableSet B) :
    (∫⁻ u in {u | c (z,u) ∈ A}, normCell ν c (z,c (z,u)) B ∂ν) =
      ν ({u | c (z,u) ∈ A} ∩ B) := by
  classical
  let k : U → C := fun u => c (z,u)
  let hCount : Countable (Set.range k ∩ A : Set C) :=
    Set.countable_coe_iff.mp (hcount.mono inter_subset_left)
  let V := {v : C // v ∈ Set.range k ∩ A}
  let S : V → Set U := fun q => labelCell c (z,q.1)
  have hunion : (⋃ q, S q) = {u | c (z,u) ∈ A} := by
    ext u
    constructor
    · intro hu
      obtain ⟨q,hq⟩ := mem_iUnion.1 hu
      change c (z,u) = q.1 at hq
      change c (z,u) ∈ A
      rw [hq]
      exact q.2.2
    · intro hu
      exact mem_iUnion.2 ⟨⟨k u,mem_range_self _,hu⟩,rfl⟩
  have hS (q : V) : MeasurableSet (S q) := measurable_labelCell hc _
  have hp : Pairwise (fun q r : V => Disjoint (S q) (S r)) := by
    intro q r hqr
    exact disjoint_left.2 fun u hq hr =>
      hqr (Subtype.ext (show q.1 = r.1 from (Eq.symm (show c (z,u) = q.1 from hq)).trans hr))
  have hsub : (⋃ q, S q ∩ B) = {u | c (z,u) ∈ A} ∩ B := by
    rw [← hunion]
    exact (iUnion_inter _ _).symm
  have hpB : Pairwise (fun q r : V => Disjoint (S q ∩ B) (S r ∩ B)) :=
    fun q r h => (hp h).mono inter_subset_left inter_subset_left
  rw [← hsub, measure_iUnion hpB (fun q => (hS q).inter hB), ← hunion,
    lintegral_iUnion hS hp]
  congr 1
  funext q
  have he := setLIntegral_congr_fun (μ := ν) (hS q)
    (f := fun u => normCell ν c (z,c (z,u)) B)
    (g := fun _ => normCell ν c (z,q.1) B) (fun u hu => by
      change c (z,u) = q.1 at hu
      change normCell ν c (z,c (z,u)) B = normCell ν c (z,q.1) B
      rw [hu])
  rw [he,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,mul_comm,
    normCell_mass_identity ν c (z,q.1) hB,inter_comm]



def labelJoint (η : Measure Z) (ν : Measure U) (c : Z × U → C) :
    Measure ((Z × C) × U) :=
  (η.prod ν).map (fun p => ((p.1,c p),p.2))


theorem normCell_joint_rectangle (η : Measure Z) (ν : Measure U) [IsProbabilityMeasure ν]
    {c : Z × U → C} (hc : Measurable c)
    (hcount : ∀ z, (Set.range (fun u => c (z,u))).Countable)
    {A : Set (Z × C)} (hA : MeasurableSet A) {B : Set U} (hB : MeasurableSet B) :
    (∫⁻ p in A, normCell ν c p B ∂(labelJoint η ν c).fst) =
      labelJoint η ν c (A ×ˢ B) := by
  let J : Z × U → (Z × C) × U := fun p => ((p.1,c p),p.2)
  let q : Z × U → Z × C := fun p => (p.1,c p)
  let K : Z × C → ℝ≥0∞ := fun p => normCell ν c p B
  have mq : Measurable q := measurable_fst.prodMk hc
  have mJ : Measurable J := mq.prodMk measurable_snd
  have mK : Measurable K := (Measure.measurable_coe hB).comp (measurable_normCell ν hc)
  have hf : (labelJoint η ν c).fst = (η.prod ν).map q := by
    change ((η.prod ν).map J).map Prod.fst = _
    rw [Measure.map_map measurable_fst mJ]
    rfl
  have mI : Measurable (A.indicator K) := mK.indicator hA
  rw [hf, ← lintegral_indicator hA, lintegral_map mI mq,
    lintegral_prod (fun a : Z × U => A.indicator K (q a)) (mI.comp mq).aemeasurable]
  change _ = ((η.prod ν).map J) (A ×ˢ B)
  rw [Measure.map_apply mJ (hA.prod hB), Measure.prod_apply (mJ (hA.prod hB))]
  apply lintegral_congr
  intro z
  let A' := Prod.mk z ⁻¹' A
  have hA' : MeasurableSet A' := hA.preimage measurable_prodMk_left
  have hS : MeasurableSet {u | c (z,u) ∈ A'} :=
    hA'.preimage (hc.comp measurable_prodMk_left)
  have hsec : (fun u => A.indicator K (q (z,u))) =
      {u | c (z,u) ∈ A'}.indicator (fun u => normCell ν c (z,c (z,u)) B) := rfl
  change (∫⁻ u, A.indicator K (q (z,u)) ∂ν) = _
  rw [hsec,lintegral_indicator hS,normCell_fiber_integral ν hc z (hcount z) hB]
  rfl


end
end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory Topology
open scoped BigOperators

namespace InvariantsUniversality.Transport.Transfer
noncomputable section

variable {P X : Type*} [MeasurableSpace P] [TopologicalSpace X] [CompactSpace X] [Nonempty X]

def zeros (g : ℕ → P → X → ℝ) (p : P) : Set X := {x | ∀ n, g n p x = 0}

omit [MeasurableSpace P] [CompactSpace X] [Nonempty X] in
lemma zeros_closed (g : ℕ → P → X → ℝ) (hg : ∀ n p, Continuous (g n p)) (p : P) :
    IsClosed (zeros g p) := by
  have h : zeros g p = ⋂ n, {x | g n p x = 0} := by ext x; simp [zeros]
  rw [h]
  exact isClosed_iInter fun n => isClosed_eq (hg n p) continuous_const

def penalty (g : ℕ → P → X → ℝ) (p : P) (n : ℕ) (x : X) : ℝ :=
  ∑ j ∈ Finset.range n, |g j p x|

omit [MeasurableSpace P] [TopologicalSpace X] [CompactSpace X] [Nonempty X] in
lemma penalty_nonneg (g : ℕ → P → X → ℝ) (p : P) (n : ℕ) (x : X) :
    0 ≤ penalty g p n x := Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [MeasurableSpace P] [CompactSpace X] [Nonempty X] in
lemma penalty_continuous (g : ℕ → P → X → ℝ) (hg : ∀ n p, Continuous (g n p))
    (p : P) (n : ℕ) : Continuous (penalty g p n) :=
  continuous_finsetSum _ fun j _ => (hg j p).abs

omit [TopologicalSpace X] [CompactSpace X] [Nonempty X] in
lemma penalty_measurable (g : ℕ → P → X → ℝ) (hg : ∀ n x, Measurable (fun p => g n p x))
    (n : ℕ) (x : X) : Measurable (fun p => penalty g p n x) :=
  Finset.measurable_sum _ fun j _ => (continuous_abs.measurable.comp (hg j x))

omit [MeasurableSpace P] [TopologicalSpace X] [CompactSpace X] [Nonempty X] in
lemma penalty_eq_zero (g : ℕ → P → X → ℝ) (p : P) (n : ℕ) (x : X) :
    penalty g p n x = 0 ↔ ∀ j < n, g j p x = 0 := by
  unfold penalty
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)]
  simp

omit [MeasurableSpace P] in
lemma compact_zeros_iff (d : ℕ → X) (hd : DenseRange d) (g : ℕ → P → X → ℝ)
    (hg : ∀ n p, Continuous (g n p)) (p : P) :
    (zeros g p).Nonempty ↔ ∀ n k : ℕ, ∃ i : ℕ, penalty g p n (d i) < 1 / (k+1 : ℝ) := by
  constructor
  · rintro ⟨x,hx⟩ n k
    have hp : penalty g p n x = 0 := (penalty_eq_zero _ _ _ _).2 (fun j _ => hx j)
    have ho : IsOpen {x | penalty g p n x < 1 / (k+1 : ℝ)} :=
      isOpen_lt (penalty_continuous g hg p n) continuous_const
    exact hd.exists_mem_open ho ⟨x,by change penalty g p n x < _; rw [hp]; positivity⟩
  · intro ht
    let F (n : ℕ) : Set X := {x | penalty g p n x = 0}
    have hF (n : ℕ) : IsClosed (F n) :=
      isClosed_eq (penalty_continuous g hg p n) continuous_const
    have hD (n : ℕ) : F (n+1) ⊆ F n := by
      intro x hx
      exact (penalty_eq_zero _ _ _ _).2 fun j hj =>
        (penalty_eq_zero _ _ _ _).1 hx j (hj.trans (Nat.lt_succ_self n))
    have hn (n : ℕ) : (F n).Nonempty := by
      obtain ⟨x,_,hx⟩ := (isCompact_univ : IsCompact (univ : Set X)).exists_isMinOn
        Set.univ_nonempty (penalty_continuous g hg p n).continuousOn
      refine ⟨x,le_antisymm ?_ (penalty_nonneg _ _ _ _)⟩
      by_contra h
      have hp : 0 < penalty g p n x := lt_of_not_ge h
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt hp
      obtain ⟨i,hi⟩ := ht n k
      exact not_lt_of_ge (hx (mem_univ (d i))) (hi.trans hk)
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      F hD hn ((hF 0).isCompact) hF
    exact ⟨x,fun n => (penalty_eq_zero _ _ _ _).1
      (mem_iInter.1 hx (n+1)) n (Nat.lt_succ_self n)⟩


theorem measurableSet_compact_zeros_nonempty (d : ℕ → X) (hd : DenseRange d)
    (g : ℕ → P → X → ℝ)
    (hcont : ∀ n p, Continuous (g n p))
    (hmeas : ∀ n x, Measurable (fun p => g n p x)) :
    MeasurableSet {p | (zeros g p).Nonempty} := by
  have h : {p | (zeros g p).Nonempty} =
      ⋂ n : ℕ, ⋂ k : ℕ, ⋃ i : ℕ, {p | penalty g p n (d i) < 1 / (k+1 : ℝ)} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    exact compact_zeros_iff d hd g hcont p
  rw [h]
  exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
    MeasurableSet.iUnion fun i => measurableSet_lt (penalty_measurable g hmeas n (d i)) measurable_const

def minimum (g : ℕ → P → X → ℝ) (c : X → ℝ) (p : P) : ℝ :=
  sInf (c '' zeros g p)

omit [MeasurableSpace P] [Nonempty X] in
lemma minimum_attained (g : ℕ → P → X → ℝ) (c : X → ℝ) (hc : Continuous c)
    (hcont : ∀ n p, Continuous (g n p)) (p : P) (hn : (zeros g p).Nonempty) :
    ∃ x ∈ zeros g p, c x = minimum g c p ∧ ∀ y ∈ zeros g p, c x ≤ c y := by
  obtain ⟨x,hx,hm⟩ := (zeros_closed g hcont p).isCompact.exists_isMinOn hn hc.continuousOn
  have hleast : IsLeast (c '' zeros g p) (c x) :=
    ⟨⟨x,hx,rfl⟩,fun _ ⟨y,hy,h⟩ => h ▸ hm hy⟩
  exact ⟨x,hx,hleast.csInf_eq.symm,fun y hy => hm hy⟩

lemma minimum_measurable (d : ℕ → X) (hd : DenseRange d)
    (g : ℕ → P → X → ℝ) (c : X → ℝ) (hc : Continuous c)
    (hcont : ∀ n p, Continuous (g n p))
    (hmeas : ∀ n x, Measurable (fun p => g n p x))
    (hn : ∀ p, (zeros g p).Nonempty) : Measurable (minimum g c) := by
  apply measurable_of_Iic
  intro r
  let h : ℕ → P → X → ℝ
    | 0 => fun _ x => max (c x-r) 0
    | n+1 => g n
  have hcont' (n : ℕ) (p : P) : Continuous (h n p) := by
    cases n with
    | zero => exact (hc.sub continuous_const).max continuous_const
    | succ n => exact hcont n p
  have hm' (n : ℕ) (x : X) : Measurable (fun p => h n p x) := by
    cases n with
    | zero => exact measurable_const
    | succ n => exact hmeas n x
  have he (p : P) : (zeros h p).Nonempty ↔ ∃ x ∈ zeros g p, c x ≤ r := by
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨x,fun n => hx (n+1),?_⟩
      have hmax : max (c x-r) 0 = 0 := hx 0
      exact sub_nonpos.mp ((le_max_left _ _).trans_eq hmax)
    · rintro ⟨x,hx,hr⟩
      refine ⟨x,?_⟩
      intro n
      cases n with
      | zero => exact max_eq_right (sub_nonpos.mpr hr)
      | succ n => exact hx n
  have hset : minimum g c ⁻¹' Iic r = {p | (zeros h p).Nonempty} := by
    ext p
    change minimum g c p ≤ r ↔ (zeros h p).Nonempty
    rw [he]
    obtain ⟨x,hx,heq,hmin⟩ := minimum_attained g c hc hcont p (hn p)
    exact ⟨fun hp => ⟨x,hx,heq.trans_le hp⟩,fun ⟨y,hy,hy'⟩ => heq.symm.trans_le ((hmin y hy).trans hy')⟩
  rw [hset]
  exact measurableSet_compact_zeros_nonempty d hd h hcont' hm'

def addPrefix (g : ℕ → P → X → ℝ) (c : ℕ → X → ℝ) (n : ℕ)
    (r : (i : ℕ) → i < n → P → ℝ) (j : ℕ) (p : P) (x : X) : ℝ :=
  if h : j < n then c j x-r j h p else g (j-n) p x

omit [MeasurableSpace P] [TopologicalSpace X] [CompactSpace X] [Nonempty X] in
lemma zeros_addPrefix (g : ℕ → P → X → ℝ) (c : ℕ → X → ℝ) (n : ℕ)
    (r : (i : ℕ) → i < n → P → ℝ) (p : P) (x : X) :
    x ∈ zeros (addPrefix g c n r) p ↔
      x ∈ zeros g p ∧ ∀ j (hj : j < n), c j x = r j hj p := by
  constructor
  · intro h
    refine ⟨fun i => ?_,fun j hj => ?_⟩
    · have hi : ¬ n+i < n := not_lt_of_ge (Nat.le_add_right n i)
      simpa [addPrefix,hi] using h (n+i)
    · have hz : c j x-r j hj p = 0 := by simpa [addPrefix,hj] using h j
      exact sub_eq_zero.mp hz
  · rintro ⟨h,hr⟩ j
    by_cases hj : j < n
    · exact (dite_eq_left hj).trans (sub_eq_zero.mpr (hr j hj))
    · exact (dite_eq_right hj).trans (h (j-n))

omit [MeasurableSpace P] [CompactSpace X] [Nonempty X] in
lemma continuous_addPrefix (g : ℕ → P → X → ℝ) (c : ℕ → X → ℝ)
    (hG : ∀ j p, Continuous (g j p)) (hC : ∀ j, Continuous (c j)) {n : ℕ}
    (r : (i : ℕ) → i < n → P → ℝ) : ∀ j p, Continuous (addPrefix g c n r j p) := by
  intro j p
  by_cases hj : j < n
  · have he : addPrefix g c n r j p = (fun x => c j x-r j hj p) :=
      funext (fun _ => dite_eq_left hj)
    rw [he]
    exact (hC j).sub continuous_const
  · have he : addPrefix g c n r j p = g (j-n) p :=
      funext (fun _ => dite_eq_right hj)
    rw [he]
    exact hG (j-n) p

omit [TopologicalSpace X] [CompactSpace X] [Nonempty X] in
lemma measurable_addPrefix (g : ℕ → P → X → ℝ) (c : ℕ → X → ℝ)
    (hG : ∀ j x, Measurable (fun p => g j p x)) {n : ℕ}
    {r : (i : ℕ) → i < n → P → ℝ} (hR : ∀ j hj, Measurable (r j hj)) :
    ∀ j x, Measurable (fun p => addPrefix g c n r j p x) := by
  intro j x
  by_cases hj : j < n
  · have he : (fun p => addPrefix g c n r j p x) = (fun p => c j x-r j hj p) :=
      funext (fun _ => dite_eq_left hj)
    rw [he]
    exact measurable_const.sub (hR j hj)
  · have he : (fun p => addPrefix g c n r j p x) = (fun p => g (j-n) p x) :=
      funext (fun _ => dite_eq_right hj)
    rw [he]
    exact hG (j-n) x

def lexCoordinate (g : ℕ → P → X → ℝ) (c : ℕ → X → ℝ) (n : ℕ) : P → ℝ :=
  Nat.strongRecOn n fun n r => minimum (addPrefix g c n r) (c n)

omit [MeasurableSpace P] [TopologicalSpace X] [CompactSpace X] [Nonempty X] in
lemma lexCoordinate_step (g : ℕ → P → X → ℝ) (c : ℕ → X → ℝ) (n : ℕ) :
    lexCoordinate g c n =
      minimum (addPrefix g c n (fun j _ => lexCoordinate g c j)) (c n) := by
  conv_lhs => unfold lexCoordinate
  rw [Nat.strongRecOn_eq]
  rfl

def lexSet (g : ℕ → P → X → ℝ) (c : ℕ → X → ℝ) (n : ℕ) (p : P) : Set X :=
  zeros (addPrefix g c n (fun j _ => lexCoordinate g c j)) p

omit [MeasurableSpace P] [CompactSpace X] [Nonempty X] in
lemma lexSet_closed (g : ℕ → P → X → ℝ) (c : ℕ → X → ℝ)
    (hG : ∀ j p, Continuous (g j p)) (hC : ∀ j, Continuous (c j))
    (n : ℕ) (p : P) : IsClosed (lexSet g c n p) :=
  zeros_closed _ (continuous_addPrefix g c hG hC _) p

omit [MeasurableSpace P] [Nonempty X] in
lemma lexSet_nonempty (g : ℕ → P → X → ℝ) (c : ℕ → X → ℝ)
    (hG : ∀ j p, Continuous (g j p)) (hC : ∀ j, Continuous (c j))
    (hN : ∀ p, (zeros g p).Nonempty) (n : ℕ) (p : P) : (lexSet g c n p).Nonempty := by
  induction n with
  | zero =>
    obtain ⟨x,hx⟩ := hN p
    exact ⟨x,(zeros_addPrefix _ _ _ _ _ _).2 ⟨hx,fun j hj => (Nat.not_lt_zero j hj).elim⟩⟩
  | succ n ih =>
    obtain ⟨x,hx,hmin,_⟩ := minimum_attained _ (c n) (hC n) (continuous_addPrefix g c hG hC _) p ih
    have hg := (zeros_addPrefix _ _ _ _ _ _).1 hx
    refine ⟨x,(zeros_addPrefix _ _ _ _ _ _).2 ⟨hg.1,?_⟩⟩
    intro j hj
    rcases (Nat.lt_succ_iff_lt_or_eq).1 hj with hlt | rfl
    · exact hg.2 _ hlt
    · rw [lexCoordinate_step]
      exact hmin

lemma measurable_lexCoordinate (d : ℕ → X) (hd : DenseRange d)
    (g : ℕ → P → X → ℝ) (c : ℕ → X → ℝ)
    (hG : ∀ j p, Continuous (g j p)) (hGm : ∀ j x, Measurable (fun p => g j p x))
    (hC : ∀ j, Continuous (c j)) (hN : ∀ p, (zeros g p).Nonempty) :
    ∀ n, Measurable (lexCoordinate g c n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [lexCoordinate_step]
    exact minimum_measurable d hd _ _ (hC n) (continuous_addPrefix g c hG hC _)
      (measurable_addPrefix g c hGm ih) (lexSet_nonempty g c hG hC hN n)


theorem exists_measurable_lexChoice [MeasurableSpace X] [BorelSpace X]
    (d : ℕ → X) (hd : DenseRange d)
    (g : ℕ → P → X → ℝ) (c : ℕ → X → ℝ)
    (hG : ∀ j p, Continuous (g j p)) (hGm : ∀ j x, Measurable (fun p => g j p x))
    (hC : ∀ j, Continuous (c j)) (hCinj : Function.Injective (fun x j => c j x))
    (hN : ∀ p, (zeros g p).Nonempty) :
    ∃ F : P → X, Measurable F ∧
      ∀ p, F p ∈ zeros g p ∧
        ∀ n, F p ∈ lexSet g c n p ∧ IsMinOn (c n) (lexSet g c n p) (F p) := by
  let b : P → ℕ → ℝ := fun p n => lexCoordinate g c n p
  let code : X → ℕ → ℝ := fun x n => c n x
  have he : MeasurableEmbedding code :=
    ((continuous_pi hC).isClosedEmbedding hCinj).measurableEmbedding
  let F := he.invFun ∘ b
  have hm : Measurable b := measurable_pi_iff.2 (measurable_lexCoordinate d hd g c hG hGm hC hN)
  refine ⟨F,he.measurable_invFun.comp hm,?_⟩
  intro p
  have hd' (n : ℕ) : lexSet g c (n+1) p ⊆ lexSet g c n p := by
    intro x hx
    have h := (zeros_addPrefix _ _ _ _ _ _).1 hx
    exact (zeros_addPrefix _ _ _ _ _ _).2 ⟨h.1,fun j hj => h.2 j (hj.trans (Nat.lt_succ_self _))⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => lexSet g c n p) hd' (fun n => lexSet_nonempty g c hG hC hN n p)
    ((lexSet_closed g c hG hC 0 p).isCompact) (fun n => lexSet_closed g c hG hC n p)
  have hg (n : ℕ) := (zeros_addPrefix _ _ _ _ _ _).1 (mem_iInter.1 hx n)
  have hcoord (j : ℕ) : c j x = lexCoordinate g c j p := (hg (j+1)).2 j (Nat.lt_succ_self j)
  have heq : F p = x := by
    have hcode : b p = code x := funext (fun n => (hcoord n).symm)
    change he.invFun (b p) = x
    rw [hcode,he.leftInverse_invFun]
  rw [heq]
  refine ⟨(hg 0).1,?_⟩
  intro n
  refine ⟨mem_iInter.1 hx n,?_⟩
  intro y hy
  obtain ⟨z,_,hz,hmin⟩ := minimum_attained _ (c n) (hC n) (continuous_addPrefix g c hG hC _)
    p (lexSet_nonempty g c hG hC hN n p)
  have h : c n x = c n z := by rw [hcoord n,lexCoordinate_step,hz]
  exact h.trans_le (hmin y hy)


omit [MeasurableSpace P] [TopologicalSpace X] [CompactSpace X] [Nonempty X] in

theorem lexChoice_no_nontrivial_midpoint (g : ℕ → P → X → ℝ) (c : ℕ → X → ℝ)
    (hCinj : Function.Injective (fun x j => c j x)) (p : P) {x y z : X}
    (hx : x ∈ zeros g p) (hy : y ∈ zeros g p)
    (hz : ∀ n, z ∈ lexSet g c n p ∧ IsMinOn (c n) (lexSet g c n p) z)
    (hmid : ∀ n, c n x + c n y = c n z + c n z) : x = z ∧ y = z := by
  have h (n : ℕ) : c n x = c n z ∧ c n y = c n z := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have hzn := (zeros_addPrefix _ _ _ _ _ _).1 (hz n).1
      have hxn : x ∈ lexSet g c n p :=
        (zeros_addPrefix _ _ _ _ _ _).2 ⟨hx,fun i hi => (ih i hi).1.trans (hzn.2 i hi)⟩
      have hyn : y ∈ lexSet g c n p :=
        (zeros_addPrefix _ _ _ _ _ _).2 ⟨hy,fun i hi => (ih i hi).2.trans (hzn.2 i hi)⟩
      have hxl : c n z ≤ c n x := (hz n).2 hxn
      have hyl : c n z ≤ c n y := (hz n).2 hyn
      constructor <;> linarith [hmid n]
  exact ⟨hCinj (funext fun n => (h n).1),hCinj (funext fun n => (h n).2)⟩


end
end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory Topology
open scoped ENNReal symmDiff

namespace InvariantsUniversality.Transport.Transfer
noncomputable section

variable {U : Type*} [MeasurableSpace U]
@[expose] def Dominated (μ : FiniteMeasure U) :=
  {ν : FiniteMeasure U // (ν : Measure U) ≤ μ}

@[expose] def Dominated.row {μ : FiniteMeasure U} (ν : Dominated μ) : FiniteMeasure U := ν.1

lemma Dominated.row_le {μ : FiniteMeasure U} (ν : Dominated μ) :
    (ν.row : Measure U) ≤ μ := ν.2

instance (μ : FiniteMeasure U) : Nonempty (Dominated μ) :=
  ⟨⟨0, by change (0 : Measure U) ≤ μ; exact bot_le⟩⟩

section Compact
variable [TopologicalSpace U] [T2Space U] [BorelSpace U] [CompactSpace U]

instance (μ : FiniteMeasure U) : TopologicalSpace (Dominated μ) :=
  inferInstanceAs (TopologicalSpace {ν : FiniteMeasure U // (ν : Measure U) ≤ μ})

instance (μ : FiniteMeasure U) : MeasurableSpace (Dominated μ) :=
  borel _

instance (μ : FiniteMeasure U) : BorelSpace (Dominated μ) := ⟨rfl⟩

omit [T2Space U] [CompactSpace U] in
lemma Dominated.row_continuous (μ : FiniteMeasure U) :
    Continuous (Dominated.row (μ := μ)) := continuous_subtype_val

omit [TopologicalSpace U] [T2Space U] [BorelSpace U] [CompactSpace U] in
lemma finiteMeasure_mass_le {μ ν : FiniteMeasure U} (h : (ν : Measure U) ≤ μ) :
    ν.mass ≤ μ.mass := by
  exact ENNReal.toNNReal_mono (measure_ne_top (μ : Measure U) _) (h univ)

variable [HasOuterApproxClosed U]


theorem compact_dominated (μ : FiniteMeasure U) :
    IsCompact {ν : FiniteMeasure U | (ν : Measure U) ≤ μ} := by
  let S : Set (FiniteMeasure U) := {ν | ν.mass ≤ μ.mass}
  have hS : IsCompact S := isCompact_setOfPred_finiteMeasure_le_of_compactSpace U μ.mass
  let T : Set (FiniteMeasure U × FiniteMeasure U) := {x | x.1+x.2 = μ}
  have hT : IsClosed T := isClosed_eq (continuous_fst.add continuous_snd) continuous_const
  have he : {ν : FiniteMeasure U | (ν : Measure U) ≤ μ} = Prod.fst '' ((S ×ˢ S) ∩ T) := by
    ext ν
    constructor
    · intro hν
      have uv : (μ : Measure U) - (ν : Measure U) + (ν : Measure U) = (μ : Measure U) :=
        Measure.sub_add_cancel_of_le hν
      have hM := Measure.le_add_right (ν' := (ν : Measure U)) (le_refl ((μ : Measure U)-(ν : Measure U)))
      rw [uv] at hM
      let τ : FiniteMeasure U := ⟨(μ : Measure U)-(ν : Measure U),isFiniteMeasure_of_le _ hM⟩
      refine ⟨(ν,τ),⟨⟨finiteMeasure_mass_le hν,finiteMeasure_mass_le hM⟩,?_⟩,rfl⟩
      apply FiniteMeasure.toMeasure_injective
      rw [FiniteMeasure.toMeasure_add,add_comm]
      exact uv
    · rintro ⟨⟨ν',τ⟩,⟨_,hE⟩,rfl⟩
      have hE' : (ν' : Measure U) + (τ : Measure U) = (μ : Measure U) :=
        congrArg FiniteMeasure.toMeasure hE
      have hh := Measure.le_add_right (ν' := (τ : Measure U)) (le_refl (ν' : Measure U))
      rwa [hE'] at hh
  rw [he]
  exact ((hS.prod hS).inter_right hT).image continuous_fst

instance (μ : FiniteMeasure U) : CompactSpace (Dominated μ) :=
  isCompact_iff_compactSpace.mp (compact_dominated μ)

omit [T2Space U] [CompactSpace U] [HasOuterApproxClosed U] in
lemma finiteMeasure_evalReal_clopen {C : Set U} (hC : IsClopen C) :
    Continuous (fun ν : FiniteMeasure U => (ν : Measure U).real C) := by
  let f := BoundedContinuousFunction.indicator C hC
  have h (ν : FiniteMeasure U) : ∫ x, f x ∂(ν : Measure U) = (ν : Measure U).real C :=
    integral_indicator_one hC.2.measurableSet
  simpa only [h] using FiniteMeasure.continuous_integral_boundedContinuousFunction f

variable [ZeroDimensionalSpace U]

omit [HasOuterApproxClosed U] in
lemma clopen_approx_measure (μ : FiniteMeasure U) [((μ : Measure U)).OuterRegular]
    [((μ : Measure U)).InnerRegularCompactLTTop]
    {B : Set U} (hB : MeasurableSet B) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Set U, IsClopen C ∧ (μ : Measure U) (B ∆ C) < ENNReal.ofReal ε := by
  let η : Measure U := μ
  have hε' : ENNReal.ofReal (ε/2) ≠ 0 := by positivity
  obtain ⟨O,hBO,hO,_,hOt⟩ := hB.exists_isOpen_sdiff_lt (μ := η) (measure_ne_top _ _) hε'
  obtain ⟨K,hKB,hK,hKt⟩ := hB.exists_isCompact_sdiff_lt (μ := η) (measure_ne_top _ _) hε'
  obtain ⟨C,hC,hKC,hCO⟩ := exists_clopen_of_closed_subset_open hK.isClosed hO (hKB.trans hBO)
  refine ⟨C,hC,?_⟩
  have hsub : B ∆ C ⊆ (B \ K) ∪ (O \ B) := by
    intro x hx
    rcases hx with ⟨hx,hx'⟩ | ⟨hx,hx'⟩
    · exact Or.inl ⟨hx,fun hxK => hx' (hKC hxK)⟩
    · exact Or.inr ⟨hCO hx,hx'⟩
  have hle : η (B ∆ C) ≤ η (B \ K) + η (O \ B) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  refine hle.trans_lt ?_
  have hsmall := ENNReal.add_lt_add hKt hOt
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    show ε/2+ε/2=ε by ring] at hsmall
  exact hsmall

omit [TopologicalSpace U] [T2Space U] [BorelSpace U] [CompactSpace U] [HasOuterApproxClosed U]
    [ZeroDimensionalSpace U] in
lemma abs_evalReal_sub_le_symmDiff (μ : FiniteMeasure U) (ν : Dominated μ) (A B : Set U) :
    |(ν.row : Measure U).real A - (ν.row : Measure U).real B| ≤ (μ : Measure U).real (A ∆ B) := by
  let η := (ν.row : Measure U)
  have hle (A B : Set U) : η A ≤ η B + η (A ∆ B) := by
    have hs : A ⊆ B ∪ (A ∆ B) := by
      intro x hx
      by_cases h : x ∈ B
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hx,h⟩)
    exact (measure_mono hs).trans (measure_union_le _ _)
  have hreal (A B : Set U) : η.real A ≤ η.real B + (μ : Measure U).real (A ∆ B) := by
    have hsum := ENNReal.add_ne_top.2 ⟨measure_ne_top η B,measure_ne_top (μ : Measure U) (A ∆ B)⟩
    have hr := ENNReal.toReal_mono hsum
      ((hle A B).trans (add_le_add (le_refl _) (ν.row_le (A ∆ B))))
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hr
  refine abs_le.2 ⟨?_,?_⟩
  · have h := hreal B A
    rw [symmDiff_comm B A] at h
    linarith
  · linarith [hreal A B]

omit [HasOuterApproxClosed U] in

theorem dominated_continuous_evalReal (μ : FiniteMeasure U)
    [((μ : Measure U)).OuterRegular] [((μ : Measure U)).InnerRegularCompactLTTop]
    {B : Set U} (hB : MeasurableSet B) :
    Continuous (fun ν : Dominated μ => (ν.row : Measure U).real B) := by
  apply continuous_iff_continuousAt.2
  intro ν
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨C,hC,hap⟩ := clopen_approx_measure μ hB (ε/3) (by positivity)
  have hsmall : (μ : Measure U).real (B ∆ C) < ε/3 := by
    have hh := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 hap
    rwa [ENNReal.toReal_ofReal (by positivity)] at hh
  let f : Dominated μ → ℝ := fun γ => (γ.row : Measure U).real C
  have hF : Continuous f := (finiteMeasure_evalReal_clopen hC).comp (Dominated.row_continuous μ)
  filter_upwards [(Metric.tendsto_nhds.1 hF.continuousAt) (ε/3) (by positivity)] with γ hγ
  have eγ := (abs_evalReal_sub_le_symmDiff μ γ B C).trans_lt hsmall
  have eν := (abs_evalReal_sub_le_symmDiff μ ν B C).trans_lt hsmall
  rw [Real.dist_eq] at *
  change |(γ.row : Measure U).real C - (ν.row : Measure U).real C| < ε/3 at hγ
  let a := (γ.row : Measure U).real B
  let b := (γ.row : Measure U).real C
  let c := (ν.row : Measure U).real C
  let d := (ν.row : Measure U).real B
  change |a-d| < ε
  have hcalc : |a-d| ≤ |a-b| + |b-c| + |d-c| := by
    rw [show a-d = (a-b)+(b-c)+(c-d) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_sub_comm c d]
    exact add_le_add (abs_add_le (a-b) (b-c)) (le_refl _)
  linarith

omit [HasOuterApproxClosed U] in

theorem dominated_joint_event_measurable {P : Type*} [MeasurableSpace P]
    (μ : FiniteMeasure U) [((μ : Measure U)).OuterRegular]
    [((μ : Measure U)).InnerRegularCompactLTTop]
    {B : Set (P × U)} (hB : MeasurableSet B) :
    Measurable (fun z : P × Dominated μ => (z.2.row : Measure U).real (Prod.mk z.1 ⁻¹' B)) := by
  let κ : ProbabilityTheory.Kernel (P × Dominated μ) U :=
    ⟨fun z => (z.2.row : Measure U), Measure.measurable_measure.2 (fun S hS => by
      have mE : Measurable (fun z : P × Dominated μ => (z.2.row : Measure U).real S) :=
        (dominated_continuous_evalReal μ hS).measurable.comp measurable_snd
      have h := mE.ennreal_ofReal
      have he (z : P × Dominated μ) :
          ENNReal.ofReal ((z.2.row : Measure U).real S) = (z.2.row : Measure U) S :=
        ENNReal.ofReal_toReal (measure_ne_top _ _)
      simpa only [he] using h)⟩
  let hFinite : ProbabilityTheory.IsFiniteKernel κ :=
    ⟨⟨(μ : Measure U) univ, measure_lt_top _ _, fun z => z.2.row_le _⟩⟩
  let E : Set ((P × Dominated μ) × U) := {z | (z.1.1,z.2) ∈ B}
  have hE : MeasurableSet E :=
    (((measurable_fst.comp measurable_fst).prodMk measurable_snd) hB)
  exact (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ) hE).ennreal_toReal


end Compact
end
end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
noncomputable section

variable {U : Type*} [MeasurableSpace U] [TopologicalSpace U] [T2Space U]
    [BorelSpace U] [CompactSpace U] [HasOuterApproxClosed U]


@[expose] def RowBox (μ : FiniteMeasure U) :=
  {w : ℕ → Dominated μ // ∀ n,
    ((∑ i ∈ Finset.range n, (w i).row : FiniteMeasure U) : Measure U) ≤ μ}

@[expose] def RowBox.row {μ : FiniteMeasure U} (w : RowBox μ) (i : ℕ) : Dominated μ := w.1 i

@[expose] def RowBox.measure {μ : FiniteMeasure U} (w : RowBox μ) (i : ℕ) : Measure U := (w.row i).row

instance {μ : FiniteMeasure U} (w : RowBox μ) (i : ℕ) : IsFiniteMeasure (w.measure i) :=
  (w.row i).row.isFiniteMeasure

instance (μ : FiniteMeasure U) : TopologicalSpace (RowBox μ) :=
  inferInstanceAs (TopologicalSpace {_w : ℕ → Dominated μ // _})

instance (μ : FiniteMeasure U) : MeasurableSpace (RowBox μ) := borel _
instance (μ : FiniteMeasure U) : BorelSpace (RowBox μ) := ⟨rfl⟩

omit [T2Space U] [CompactSpace U] [HasOuterApproxClosed U] in
lemma RowBox.row_continuous (μ : FiniteMeasure U) (i : ℕ) :
    Continuous (fun w : RowBox μ => w.row i) :=
  (continuous_apply i).comp continuous_subtype_val

omit [TopologicalSpace U] [T2Space U] [BorelSpace U] [CompactSpace U] [HasOuterApproxClosed U] in
lemma RowBox.sum_le {μ : FiniteMeasure U} (w : RowBox μ) : Measure.sum w.measure ≤ μ := by
  apply Measure.le_iff.2
  intro S hS
  rw [Measure.sum_apply _ hS, ENNReal.tsum_eq_iSup_nat]
  refine iSup_le ?_
  intro n
  have hl := w.2 n S
  rw [FiniteMeasure.toMeasure_sum,Measure.finsetSum_apply] at hl
  exact hl

@[expose] def rowBoxOfRows (μ : FiniteMeasure U) (r : ℕ → Measure U) (hr : Measure.sum r ≤ μ) : RowBox μ := by
  have hi (i : ℕ) : r i ≤ μ := (Measure.le_sum r i).trans hr
  refine ⟨fun i => ⟨⟨r i,isFiniteMeasure_of_le _ (hi i)⟩,hi i⟩,?_⟩
  intro n
  rw [FiniteMeasure.toMeasure_sum]
  apply Measure.le_iff.2
  intro S hS
  rw [Measure.finsetSum_apply]
  exact (ENNReal.sum_le_tsum _).trans ((Measure.sum_apply r hS).symm.trans_le (hr S))

omit [TopologicalSpace U] [T2Space U] [BorelSpace U] [CompactSpace U] [HasOuterApproxClosed U] in
lemma rowBoxOfRows_measure {μ : FiniteMeasure U} (r : ℕ → Measure U) (hr : Measure.sum r ≤ μ)
    (i : ℕ) : (rowBoxOfRows μ r hr).measure i = r i := rfl

instance (μ : FiniteMeasure U) : Nonempty (RowBox μ) :=
  ⟨rowBoxOfRows μ (fun _ => 0) (by rw [Measure.sum_zero]; exact bot_le)⟩

instance (μ : FiniteMeasure U) : CompactSpace (RowBox μ) := by
  have he : {w : ℕ → Dominated μ | ∀ n,
      ((∑ i ∈ Finset.range n, (w i).row : FiniteMeasure U) : Measure U) ≤ μ} =
    ⋂ n, (fun w : ℕ → Dominated μ => ∑ i ∈ Finset.range n, (w i).row) ⁻¹'
      {ν : FiniteMeasure U | (ν : Measure U) ≤ μ} := by
    ext w; simp
  apply isCompact_iff_compactSpace.mp
  change IsCompact {w : ℕ → Dominated μ | ∀ n,
    ((∑ i ∈ Finset.range n, (w i).row : FiniteMeasure U) : Measure U) ≤ μ}
  rw [he]
  apply IsClosed.isCompact
  refine isClosed_iInter fun n => (compact_dominated μ).isClosed.preimage ?_
  exact continuous_finsetSum _ fun j _ => (Dominated.row_continuous μ).comp (continuous_apply j)

section Code
variable [SecondCountableTopology U] [ZeroDimensionalSpace U]

omit [MeasurableSpace U] [T2Space U] [BorelSpace U] [HasOuterApproxClosed U]
    [ZeroDimensionalSpace U] in
lemma exists_clopen_sequence :
    ∃ D : ℕ → Set U, (∀ n, IsClopen (D n)) ∧ ∀ C : Set U, IsClopen C → C ∈ Set.range D := by
  classical
  let B := TopologicalSpace.countableBasis U
  let V := {C : Set U // IsClopen C}
  have h (v : V) : ∃ t : Finset B, v.1 = ⋃₀ (Subtype.val '' (t : Set B)) :=
    eq_sUnion_finset_of_isTopologicalBasis_of_isCompact_open B (TopologicalSpace.isBasis_countableBasis U)
      v.1 v.2.1.isCompact v.2.2
  let f (v : V) : Finset B := (h v).choose
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    have hx : x.1 = ⋃₀ (Subtype.val '' (f x : Set B)) := (h x).choose_spec
    have hy : y.1 = ⋃₀ (Subtype.val '' (f y : Set B)) := (h y).choose_spec
    rw [hx,hy,he]
  let cB : Countable B := Set.countable_coe_iff.mp (TopologicalSpace.countable_countableBasis U)
  let cV : Countable V := hf.countable
  let nV : Nonempty V := ⟨⟨∅,isClopen_empty⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat V
  refine ⟨fun n => (e n).1,fun _ => (e _).2,?_⟩
  intro C hC
  obtain ⟨n,hn⟩ := he ⟨C,hC⟩
  exact ⟨n,congrArg Subtype.val hn⟩

omit [T2Space U] [CompactSpace U] [HasOuterApproxClosed U] in
lemma finiteMeasure_eq_of_clopen_reads {ν τ : FiniteMeasure U}
    (h : ∀ C : Set U, IsClopen C → (ν : Measure U).real C = (τ : Measure U).real C) :
    ν = τ := by
  refine FiniteMeasure.toMeasure_injective
    (Measure.ext_of_generateFrom_of_iUnion {C | IsClopen C} (fun _ => univ) ?_ ?_
      (iUnion_const _) (fun _ => isClopen_univ) (fun _ => measure_ne_top _ _) ?_)
  · exact BorelSpace.measurable_eq.trans isTopologicalBasis_isClopen.borel_eq_generateFrom
  · intro C hC E hE _
    exact hC.inter hE
  · intro C hC
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h C hC)

def rowCode (μ : FiniteMeasure U) (D : ℕ → Set U) (n : ℕ) (w : RowBox μ) : ℝ :=
  (w.measure (Nat.pairEquiv.symm n).1).real (D (Nat.pairEquiv.symm n).2)

omit [T2Space U] [CompactSpace U] [HasOuterApproxClosed U] [SecondCountableTopology U]
    [ZeroDimensionalSpace U] in
lemma rowCode_continuous (μ : FiniteMeasure U) (D : ℕ → Set U) (hD : ∀ n, IsClopen (D n))
    (n : ℕ) : Continuous (rowCode μ D n) :=
  ((finiteMeasure_evalReal_clopen (hD _)).comp (Dominated.row_continuous μ)).comp
    (RowBox.row_continuous μ _)

omit [T2Space U] [CompactSpace U] [HasOuterApproxClosed U] in
lemma rowCode_injective (μ : FiniteMeasure U) (D : ℕ → Set U)
    (hs : ∀ C : Set U, IsClopen C → C ∈ Set.range D) :
    Function.Injective (fun w : RowBox μ => fun n => rowCode μ D n w) := by
  intro x y hxy
  apply Subtype.ext
  funext i
  have h0 : (x.row i).row = (y.row i).row := by
    apply finiteMeasure_eq_of_clopen_reads
    intro C hC
    obtain ⟨j,rfl⟩ := hs C hC
    have h := congrFun hxy (Nat.pairEquiv (i,j))
    change (x.measure i).real (D j) = (y.measure i).real (D j)
    simpa only [rowCode,Equiv.symm_apply_apply] using h
  exact Subtype.ext h0

lemma rowBox_dense (μ : FiniteMeasure U) (D : ℕ → Set U) (hD : ∀ n, IsClopen (D n))
    (hs : ∀ C : Set U, IsClopen C → C ∈ Set.range D) :
    ∃ d : ℕ → RowBox μ, DenseRange d := by
  have he := (continuous_pi (rowCode_continuous μ D hD)).isClosedEmbedding (rowCode_injective μ D hs)
  let hSecond : SecondCountableTopology (RowBox μ) := he.isEmbedding.secondCountableTopology
  exact TopologicalSpace.exists_dense_seq (RowBox μ)

variable {P : Type*} [MeasurableSpace P]

def rowTest (μ : FiniteMeasure U) (A : ℕ → Set (P × U)) (t : ℕ → P → ℝ) (n : ℕ)
    (p : P) (w : RowBox μ) : ℝ :=
  match Equiv.natSumNatEquivNat.symm n with
  | .inl i => (w.measure i).real univ - t i p
  | .inr i => (w.measure i).real ((Prod.mk p) ⁻¹' (A i))ᶜ

omit [TopologicalSpace U] [T2Space U] [BorelSpace U] [CompactSpace U] [HasOuterApproxClosed U]
    [SecondCountableTopology U] [ZeroDimensionalSpace U] [MeasurableSpace P] in
lemma rowTest_zeros (μ : FiniteMeasure U) (A : ℕ → Set (P × U)) (t : ℕ → P → ℝ)
    (p : P) (w : RowBox μ) :
    w ∈ zeros (rowTest μ A t) p ↔
      (∀ i, (w.measure i).real univ = t i p) ∧
      (∀ i, w.measure i ((Prod.mk p) ⁻¹' (A i))ᶜ = 0) := by
  constructor
  · intro h
    refine ⟨fun i => ?_,fun i => ?_⟩
    · have hi := h (Equiv.natSumNatEquivNat (.inl i))
      exact sub_eq_zero.mp (by simpa [rowTest] using hi)
    · have hi := h (Equiv.natSumNatEquivNat (.inr i))
      have he : (w.measure i).real ((Prod.mk p) ⁻¹' (A i))ᶜ = 0 := by simpa [rowTest] using hi
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 he
  · rintro ⟨hv,hs⟩ n
    unfold rowTest
    split
    · exact sub_eq_zero.mpr (hv _)
    · simp [measureReal_def,hs]


theorem exists_extreme_rowField (μ : FiniteMeasure U) [((μ : Measure U)).OuterRegular]
    [((μ : Measure U)).InnerRegularCompactLTTop]
    (A : ℕ → Set (P × U)) (hA : ∀ i, MeasurableSet (A i))
    (t : ℕ → P → ℝ) (ht : ∀ i, Measurable (t i))
    (hF : ∀ p, (zeros (rowTest μ A t) p).Nonempty) :
    ∃ F : P → RowBox μ, Measurable F ∧ ∀ p,
      F p ∈ zeros (rowTest μ A t) p ∧
      ∀ x y : RowBox μ, x ∈ zeros (rowTest μ A t) p → y ∈ zeros (rowTest μ A t) p →
      (∀ i, x.measure i + y.measure i = (F p).measure i + (F p).measure i) →
      x = F p ∧ y = F p := by
  obtain ⟨D,hD,hD'⟩ := exists_clopen_sequence (U := U)
  obtain ⟨d,hd⟩ := rowBox_dense μ D hD hD'
  have hcont (n : ℕ) (p : P) : Continuous (rowTest μ A t n p) := by
    unfold rowTest
    split
    · exact ((dominated_continuous_evalReal μ MeasurableSet.univ).comp
        (RowBox.row_continuous μ _)).sub continuous_const
    · exact (dominated_continuous_evalReal μ ((hA _).preimage measurable_prodMk_left).compl).comp
        (RowBox.row_continuous μ _)
  have hm (n : ℕ) (w : RowBox μ) : Measurable (fun p => rowTest μ A t n p w) := by
    rcases h : Equiv.natSumNatEquivNat.symm n with i | i
    · have he : (fun p => rowTest μ A t n p w) = fun p => (w.measure i).real univ - t i p :=
        funext (fun p => by simp [rowTest,h])
      rw [he]
      exact measurable_const.sub (ht i)
    · have he : (fun p => rowTest μ A t n p w) =
          fun p => (w.measure i).real (Prod.mk p ⁻¹' (A i)ᶜ) :=
        funext (fun p => by simp [rowTest,h,preimage_compl])
      rw [he]
      exact (dominated_joint_event_measurable μ (hA i).compl).comp (measurable_id.prodMk measurable_const)
  obtain ⟨F,hFm,hF⟩ := exists_measurable_lexChoice d hd _ _ hcont hm (rowCode_continuous μ D hD)
    (rowCode_injective μ D hD') hF
  refine ⟨F,hFm,fun p => ⟨(hF p).1,?_⟩⟩
  intro x y hx hy he
  apply lexChoice_no_nontrivial_midpoint _ _ (rowCode_injective μ D hD') p hx hy (hF p).2
  intro n
  change (x.measure _).real _ + (y.measure _).real _ = ((F p).measure _).real _ + ((F p).measure _).real _
  let i := (Nat.pairEquiv.symm n).1
  let S := D (Nat.pairEquiv.symm n).2
  have hf := congrArg (fun ν : Measure U => ν.real S) (he i)
  simpa only [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)] using hf


end Code
end
end InvariantsUniversality.Transport.Transfer


open MeasureTheory Set Filter
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.ConditionalRead
noncomputable section

variable {U : Type*} [MeasurableSpace U]


theorem split_diffuse_measure [StandardBorelSpace U] [Nonempty U]
    (γ : Measure U) [IsFiniteMeasure γ] [NullSingletonClass γ] (hγ : γ ≠ 0) :
    ∃ τ σ : Measure U, τ ≤ γ ∧ σ ≤ γ ∧ τ univ = σ univ ∧ τ ≠ σ := by
  let c := γ univ
  have hc0 : c ≠ 0 := fun e => hγ (Measure.measure_univ_eq_zero.mp e)
  have hcTop : c ≠ ∞ := measure_ne_top _ _
  let γ₁ := c⁻¹ • γ
  let hγ₁ : IsProbabilityMeasure γ₁ := ⟨by
    rw [show γ₁ univ = c⁻¹*c from Measure.smul_apply _ _ _,
      ENNReal.inv_mul_cancel hc0 hcTop]⟩
  let hd₁ : NullSingletonClass γ₁ := ⟨fun x => by
    change (c⁻¹ • γ) {x} = 0
    rw [Measure.smul_apply,measure_singleton,smul_zero]⟩
  obtain ⟨f,hf,hl⟩ := exists_uniform_read γ₁
  let B := f ⁻¹' Iic (1/2 : ℝ)
  have hB : MeasurableSet B := hf measurableSet_Iic
  have hm : γ₁ B = ENNReal.ofReal (1/2 : ℝ) := by
    rw [← Measure.map_apply hf measurableSet_Iic,hl,uniformReal_Iic _ (by norm_num) (by norm_num)]
  have hm' : γ₁ Bᶜ = ENNReal.ofReal (1/2 : ℝ) := by
    rw [prob_compl_eq_one_sub hB,hm,← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (by norm_num : (0 : ℝ) ≤ 1/2)]
    norm_num
  have hcu (S : Set U) : γ S = c * γ₁ S := by
    change γ S = c * ((c⁻¹ • γ) S)
    rw [Measure.smul_apply,smul_eq_mul,← mul_assoc,ENNReal.mul_inv_cancel hc0 hcTop,one_mul]
  have he : γ B = γ Bᶜ := by
    rw [hcu B,hcu Bᶜ,hm,hm']
  have hp : γ B ≠ 0 := by rw [hcu B,hm]; exact mul_ne_zero hc0 (by positivity)
  refine ⟨γ.restrict B,γ.restrict Bᶜ,Measure.restrict_le_self,Measure.restrict_le_self,?_ ,?_⟩
  · simpa only [Measure.restrict_apply_univ] using he
  · intro h
    have h' := congrArg (fun ν : Measure U => ν B) h
    rw [Measure.restrict_apply_self,Measure.restrict_apply hB,inter_compl_self,measure_empty] at h'
    exact hp h'

def twoRows (r : ℕ → Measure U) (i j : ℕ) (a b : Measure U) (n : ℕ) : Measure U :=
  if n = i then a else if n = j then b else r n

lemma sum_twoRows (r : ℕ → Measure U) (i j : ℕ) (hij : i ≠ j)
    (a b : Measure U) (he : a+b = r i+r j) :
    Measure.sum (twoRows r i j a b) = Measure.sum r := by
  let s : Finset ℕ := {i,j}
  rw [← Measure.sum_add_sum_compl (s : Set ℕ) (twoRows r i j a b),
    ← Measure.sum_add_sum_compl (s : Set ℕ) r]
  have hL : (∑ n ∈ s, twoRows r i j a b n) = ∑ n ∈ s, r n := by
    simpa [s,twoRows,hij,hij.symm,Finset.sum_pair] using he
  have hR : (Measure.sum fun n : ↑((s : Set ℕ)ᶜ) => twoRows r i j a b n) =
      Measure.sum fun n : ↑((s : Set ℕ)ᶜ) => r n := by
    congr 1
    funext n
    have hn : ¬ n.1 = i ∧ ¬ n.1 = j := by simpa [s,Set.mem_compl_iff] using n.2
    simp [twoRows,hn.1,hn.2]
  have hh : (Measure.sum fun n : s => twoRows r i j a b n) =
      Measure.sum fun n : s => r n :=
    (Measure.sum_coe_finset s _).trans (hL.trans (Measure.sum_coe_finset s _).symm)
  exact congrArg₂ (· + ·) hh hR

lemma swap_same_mass (a τ σ : Measure U) [IsFiniteMeasure τ]
    (hτ : τ ≤ a) (h : τ univ = σ univ) :
    (a-τ+σ) univ = a univ := by
  rw [Measure.add_apply,← h,Measure.sub_apply MeasurableSet.univ hτ,tsub_add_cancel_of_le (hτ _)]

lemma swap_zero_support (a τ σ : Measure U) [IsFiniteMeasure τ]
    (hτ : τ ≤ a) (hσ : σ ≤ a) {B : Set U} (hB : MeasurableSet B)
    (h : a B = 0) : (a-τ+σ) B = 0 := by
  have hz : σ B = 0 := le_antisymm ((hσ B).trans_eq h) bot_le
  rw [Measure.add_apply,Measure.sub_apply hB hτ,h,hz,zero_tsub,zero_add]

lemma swap_pair_sum (a b τ σ : Measure U) [IsFiniteMeasure τ] [IsFiniteMeasure σ]
    (hτ : τ ≤ a) (hσ : σ ≤ b) : (a-τ+σ)+(b-σ+τ) = a+b := by
  calc
    _ = (a-τ+τ)+(b-σ+σ) := by ac_rfl
    _ = _ := by rw [Measure.sub_add_cancel_of_le hτ,Measure.sub_add_cancel_of_le hσ]

lemma swap_nontrivial (a τ σ : Measure U) [IsFiniteMeasure a]
    [IsFiniteMeasure τ] (hτ : τ ≤ a) (hne : τ ≠ σ) : a-τ+σ ≠ a := by
  intro h
  have he : σ + (a-τ) = τ + (a-τ) := by
    rw [add_comm σ, h, add_comm τ, Measure.sub_add_cancel_of_le hτ]
  let hFin : IsFiniteMeasure (a-τ) := isFiniteMeasure_of_le _ Measure.sub_le
  exact hne ((Measure.add_left_inj _ _ _).mp he).symm


theorem disjoint_rows_of_no_midpoint [StandardBorelSpace U] [Nonempty U]
    (μ : Measure U) [IsFiniteMeasure μ] [NullSingletonClass μ] (r : ℕ → Measure U)
    (hrs : Measure.sum r ≤ μ) (A : ℕ → Set U) (hA : ∀ i, MeasurableSet (A i))
    (hR : ∀ i, r i (A i)ᶜ = 0)
    (hext : ∀ x y : ℕ → Measure U,
      Measure.sum x = Measure.sum r → Measure.sum y = Measure.sum r →
      (∀ i, x i univ = r i univ ∧ y i univ = r i univ) →
      (∀ i, x i (A i)ᶜ = 0 ∧ y i (A i)ᶜ = 0) →
      (∀ i, x i + y i = r i + r i) → x = r ∧ y = r) :
    Pairwise (fun i j => r i ⟂ₘ r j) := by
  classical
  intro i j hij
  rw [Measure.mutuallySingular_iff_disjoint,disjoint_iff]
  by_contra hn
  let γ := r i ⊓ r j
  have hri (i : ℕ) : r i ≤ μ := (Measure.le_sum r i).trans hrs
  have hγ : γ ≤ μ := inf_le_left.trans (hri i)
  let fiγ : IsFiniteMeasure γ := isFiniteMeasure_of_le _ hγ
  let ndγ : NullSingletonClass γ :=
    ⟨fun x => le_antisymm ((hγ _).trans_eq (measure_singleton x)) bot_le⟩
  obtain ⟨τ,σ,hτ,hσ,hm,hne⟩ := split_diffuse_measure γ hn
  have hτi : τ ≤ r i := hτ.trans inf_le_left
  have hτj : τ ≤ r j := hτ.trans inf_le_right
  have hσi : σ ≤ r i := hσ.trans inf_le_left
  have hσj : σ ≤ r j := hσ.trans inf_le_right
  let fiτ : IsFiniteMeasure τ := isFiniteMeasure_of_le _ (hτ.trans hγ)
  let fiσ : IsFiniteMeasure σ := isFiniteMeasure_of_le _ (hσ.trans hγ)
  let x := twoRows r i j (r i-τ+σ) (r j-σ+τ)
  let y := twoRows r i j (r i-σ+τ) (r j-τ+σ)
  have hxs : Measure.sum x = Measure.sum r :=
    sum_twoRows r i j hij _ _ (swap_pair_sum _ _ _ _ hτi hσj)
  have hys : Measure.sum y = Measure.sum r :=
    sum_twoRows r i j hij _ _ (swap_pair_sum _ _ _ _ hσi hτj)
  have hM (k : ℕ) : x k univ = r k univ ∧ y k univ = r k univ := by
    by_cases hi : k = i
    · subst k
      simp only [x,y,twoRows,↓reduceIte]
      exact ⟨swap_same_mass _ _ _ hτi hm,swap_same_mass _ _ _ hσi hm.symm⟩
    · by_cases hj : k = j
      · subst k
        simp only [x,y,twoRows,hi,↓reduceIte]
        exact ⟨swap_same_mass _ _ _ hσj hm.symm,swap_same_mass _ _ _ hτj hm⟩
      · simp [x,y,twoRows,hi,hj]
  have hS (k : ℕ) : x k (A k)ᶜ = 0 ∧ y k (A k)ᶜ = 0 := by
    by_cases hi : k = i
    · subst k
      simp only [x,y,twoRows,↓reduceIte]
      exact ⟨swap_zero_support _ _ _ hτi hσi (hA i).compl (hR i),
        swap_zero_support _ _ _ hσi hτi (hA i).compl (hR i)⟩
    · by_cases hj : k = j
      · subst k
        simp only [x,y,twoRows,hi,↓reduceIte]
        exact ⟨swap_zero_support _ _ _ hσj hτj (hA j).compl (hR j),
          swap_zero_support _ _ _ hτj hσj (hA j).compl (hR j)⟩
      · simp [x,y,twoRows,hi,hj,hR]
  have hmid (k : ℕ) : x k+y k = r k+r k := by
    by_cases hi : k = i
    · subst k
      simpa only [x,y,twoRows,↓reduceIte] using swap_pair_sum _ _ _ _ hτi hσi
    · by_cases hj : k = j
      · subst k
        simpa only [x,y,twoRows,hi,↓reduceIte] using swap_pair_sum _ _ _ _ hσj hτj
      · simp [x,y,twoRows,hi,hj]
  have he := congrFun (hext x y hxs hys hM hS hmid).1 i
  have hx : r i-τ+σ = r i := by simpa [x,twoRows] using he
  let fiRi : IsFiniteMeasure (r i) := isFiniteMeasure_of_le _ (hri i)
  exact swap_nontrivial _ _ _ hτi hne hx


end
end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory Topology
open scoped ENNReal symmDiff

namespace InvariantsUniversality.Transport.Transfer
noncomputable section

variable {U : Type*} [MeasurableSpace U] [TopologicalSpace U] [T2Space U] [BorelSpace U]
  [CompactSpace U] [HasOuterApproxClosed U] [SecondCountableTopology U] [ZeroDimensionalSpace U]
variable {P : Type*} [MeasurableSpace P]

omit [HasOuterApproxClosed U] in

theorem jointly_borel_carriers (μ : FiniteMeasure U)
    [((μ : Measure U)).OuterRegular] [((μ : Measure U)).InnerRegularCompactLTTop]
    {R : P → Dominated μ} (hR : Measurable R)
    (hcarrier : ∀ p, ∃ B : Set U, MeasurableSet B ∧ (R p).row.toMeasure = (μ : Measure U).restrict B) :
    ∃ E : Set (P × U), MeasurableSet E ∧
      ∀ p, (R p).row.toMeasure = (μ : Measure U).restrict (Prod.mk p ⁻¹' E) := by
  classical
  obtain ⟨D,hD,hD'⟩ := exists_clopen_sequence (U := U)
  let v := (μ : Measure U)
  let err (j : ℕ) (p : P) : ℝ≥0∞ :=
    v (D j)-(R p).row.toMeasure (D j) + (R p).row.toMeasure (D j)ᶜ
  have hE (p : P) {B : Set U} (hB : MeasurableSet B)
      (h : (R p).row.toMeasure = v.restrict B) (j : ℕ) :
      err j p = v (B ∆ D j) := by
    unfold err
    rw [h, Measure.restrict_apply (hD j).2.measurableSet,
      Measure.restrict_apply (hD j).2.measurableSet.compl]
    have hDJ : v (D j) = v (D j ∩ B) + v (D j \ B) :=
      (measure_inter_add_sdiff (D j) hB).symm
    rw [hDJ,add_comm (v (D j ∩ B)),ENNReal.add_sub_cancel_right (measure_ne_top _ _)]
    have hC : (D j)ᶜ ∩ B = B \ D j := by rw [inter_comm]; rfl
    rw [hC,measure_symmDiff_eq hB.nullMeasurableSet ((hD j).2.measurableSet.nullMeasurableSet),
      add_comm]
  have hmD (S : Set U) (hS : MeasurableSet S) :
      Measurable (fun p => (R p).row.toMeasure S) := by
    have h := (((dominated_continuous_evalReal μ hS).measurable).comp hR).ennreal_ofReal
    have he (p : P) : ENNReal.ofReal (((R p).row : Measure U).real S) = (R p).row.toMeasure S :=
      ENNReal.ofReal_toReal (measure_ne_top _ _)
    change Measurable (fun p => ENNReal.ofReal (((R p).row : Measure U).real S)) at h
    simpa only [he] using h
  have hmErr (j : ℕ) : Measurable (err j) := by
    exact (measurable_const.sub (hmD _ (hD j).2.measurableSet)).add
      (hmD _ (hD j).2.measurableSet.compl)
  let δ (n : ℕ) : ℝ≥0∞ := (2⁻¹)^n
  have hδ (n : ℕ) : δ n = ENNReal.ofReal ((2⁻¹ : ℝ)^n) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  have hp (n : ℕ) (p : P) : ∃ j, err j p < δ n := by
    obtain ⟨B,hB,he⟩ := hcarrier p
    obtain ⟨C,hC,hm⟩ := clopen_approx_measure μ hB ((2⁻¹ : ℝ)^n) (by positivity)
    obtain ⟨j,hj⟩ := hD' C hC
    exact ⟨j,by rw [hE p hB he,hj,hδ]; exact hm⟩
  let M (n : ℕ) (p : P) : ℕ := Nat.find (hp n p)
  have hm (n : ℕ) : Measurable (M n) :=
    Measurable.find (fun j => measurable_const (a := j))
      (fun j => measurableSet_lt (hmErr j) measurable_const) (hp n)
  let C (n : ℕ) : Set (P × U) := {q | q.2 ∈ D (M n q.1)}
  have hC (n : ℕ) : MeasurableSet (C n) := by
    have h : C n = ⋃ j : ℕ, (M n ⁻¹' {j}) ×ˢ D j := by
      ext q
      simp only [C,mem_ofPred_eq,mem_iUnion,mem_prod,mem_preimage,mem_singleton_iff]
      exact ⟨fun hx => ⟨M n q.1,rfl,hx⟩,fun ⟨j,hj,hx⟩ => by rwa [hj]⟩
    rw [h]
    exact MeasurableSet.iUnion fun j => ((hm n) (measurableSet_singleton j)).prod (hD j).2.measurableSet
  let E := ⋃ k : ℕ, ⋂ n : ℕ, {q : P × U | k ≤ n → q ∈ C n}
  have hE_m : MeasurableSet E := MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n => by
    by_cases h : k ≤ n
    · simpa [h] using hC n
    · simp [h]
  refine ⟨E,hE_m,?_⟩
  intro p
  obtain ⟨B,hB,he⟩ := hcarrier p
  have ht : (∑' n, v (B ∆ D (M n p))) ≠ ∞ := by
    have hg : (∑' n, δ n) < ∞ := by
      change (∑' n : ℕ, (2⁻¹ : ℝ≥0∞)^n) < ∞
      rw [ENNReal.tsum_geometric_two]
      exact ENNReal.ofNat_lt_top
    have hl : (∑' n, v (B ∆ D (M n p))) ≤ ∑' n, δ n := ENNReal.tsum_le_tsum fun n => by
      rw [← hE p hB he]
      exact (Nat.find_spec (hp n p)).le
    exact (hl.trans_lt hg).ne
  have hn := ae_eventually_notMem (μ := v) ht
  have ha : B =ᵐ[v] (Prod.mk p ⁻¹' E) := by
    filter_upwards [hn] with x hx
    have htail := eventually_atTop.1 hx
    change (x ∈ B) = (x ∈ Prod.mk p ⁻¹' E)
    ext
    constructor
    · intro h
      obtain ⟨k,hk⟩ := htail
      exact mem_iUnion.2 ⟨k,mem_iInter.2 fun n hn =>
        by_contra fun hd => hk n hn (Or.inl ⟨h,hd⟩)⟩
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.1 h
      obtain ⟨l,hl⟩ := htail
      by_contra hxB
      have hD : x ∈ D (M (max k l) p) := mem_iInter.1 hk _ (le_max_left k l)
      exact hl _ (le_max_right k l) (Or.inr ⟨hD,hxB⟩)
  exact he.trans (Measure.restrict_congr_set ha)


end
end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
noncomputable section

section Pure
variable {U : Type*} [MeasurableSpace U]

lemma disjoint_row_is_restriction (μ : Measure U) (r : ℕ → Measure U)
    (hsum : Measure.sum r = μ) (hd : Pairwise (fun i j => r i ⟂ₘ r j)) (i : ℕ) :
    ∃ B : Set U, MeasurableSet B ∧ r i = μ.restrict B := by
  classical
  let s : Finset ℕ := {i}
  let rem := Measure.sum (fun j : ↑((s : Set ℕ)ᶜ) => r j.1)
  have he : r i + rem = μ := by
    have h := Measure.sum_add_sum_compl (s : Set ℕ) r
    have h' : (Measure.sum fun j : s => r j.1) = r i :=
      (Measure.sum_coe_finset s r).trans (by simp [s])
    exact ((congrArg (fun a => a+rem) h').symm.trans h).trans hsum
  have hsing : r i ⟂ₘ rem := Measure.MutuallySingular.sum_right.2 fun j =>
    hd (fun he => by
      have hj : j.1 ≠ i := by simpa [s,Set.mem_compl_iff] using j.2
      exact hj he.symm)
  let B := hsing.nullSetᶜ
  have hB : MeasurableSet B := hsing.measurableSet_nullSet.compl
  have hr : (r i).restrict B = r i := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simpa only [B,Set.mem_compl_iff,not_not,Set.ofPred_mem_eq] using hsing.measure_nullSet
  refine ⟨B,hB,?_⟩
  rw [← he,Measure.restrict_add,hr,show rem.restrict B = 0 from hsing.restrict_compl_nullSet,
    add_zero]

theorem actual_map_of_borel_carriers {P : Type*} [MeasurableSpace P]
    (μ : Measure U) (r : P → ℕ → Measure U) (E : ℕ → Set (P × U))
    (hE : ∀ i, MeasurableSet (E i))
    (hcarrier : ∀ p i, r p i = μ.restrict (Prod.mk p ⁻¹' E i))
    (hsum : ∀ p, Measure.sum (r p) = μ)
    (hd : ∀ p, Pairwise (fun i j => r p i ⟂ₘ r p j)) :
    ∃ Q : P × U → ℕ, Measurable Q ∧
      ∀ p i, μ.restrict {u | Q (p,u) = i} = r p i := by
  classical
  let H (i : ℕ) (q : P × U) := q ∈ E i ∨ (i=0 ∧ ∀ j, q ∉ E j)
  have hH (i : ℕ) : MeasurableSet {q | H i q} := by
    by_cases hi : i=0
    · have he : {q | H i q} = E i ∪ (⋃ j, E j)ᶜ := by
        ext x; simp [H,hi]
      exact he ▸ (hE i).union (MeasurableSet.iUnion hE).compl
    · simpa [H,hi] using hE i
  have hn (q : P × U) : ∃ i, H i q := by
    by_cases h : ∃ i, q ∈ E i
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,Or.inl hi⟩
    · exact ⟨0,Or.inr ⟨rfl,fun j hj => h ⟨j,hj⟩⟩⟩
  let Q (q : P × U) := Nat.find (hn q)
  refine ⟨Q,Measurable.find (fun i => measurable_const (a := i)) hH hn,?_⟩
  intro p i
  let C (i : ℕ) := Prod.mk p ⁻¹' E i
  have hC (i : ℕ) : MeasurableSet (C i) := (hE i).preimage measurable_prodMk_left
  have hcover : ∀ᵐ u ∂μ, ∃ i, u ∈ C i := by
    rw [← hsum p,Measure.ae_sum_iff]
    intro j
    rw [hcarrier p j]
    exact (ae_restrict_mem (hC j)).mono (fun u hu => ⟨j,hu⟩)
  have hpair (i j : ℕ) : ∀ᵐ u ∂μ, i ≠ j → u ∈ C i → u ∉ C j := by
    by_cases he : i=j
    · exact Filter.Eventually.of_forall fun _ h => (h he).elim
    · have h0 : μ (C i ∩ C j) = 0 := by
        have hS := (Measure.mutuallySingular_iff_disjoint).1 (hd p he)
        have hLe (k : ℕ) (hk : C i ∩ C j ⊆ C k) :
            μ.restrict (C i ∩ C j) ≤ r p k := by
          rw [hcarrier p k]
          exact Measure.restrict_mono hk le_rfl
        have hl := le_inf (hLe i inter_subset_left) (hLe j inter_subset_right)
        rw [disjoint_iff.1 hS] at hl
        exact Measure.restrict_eq_zero.1 (le_bot_iff.1 hl)
      have ha : ∀ᵐ u ∂μ, u ∉ C i ∩ C j := by
        rw [ae_iff]
        simpa only [not_not,Set.ofPred_mem_eq] using h0
      exact ha.mono fun _ hu _ hx hy => hu ⟨hx,hy⟩
  have hpair' : ∀ᵐ u ∂μ, ∀ i j, i ≠ j → u ∈ C i → u ∉ C j :=
    ae_all_iff.2 (fun i => ae_all_iff.2 (hpair i))
  have he : {u | Q (p,u) = i} =ᵐ[μ] C i := by
    filter_upwards [hcover,hpair'] with u hc hj
    have hr : (p,u) ∈ E (Q (p,u)) := by
      rcases Nat.find_spec (hn (p,u)) with hg | ⟨_,hf⟩
      · exact hg
      · obtain ⟨j,hj'⟩ := hc
        exact (hf j hj').elim
    change ((Q (p,u) = i) = (u ∈ C i))
    ext
    constructor
    · intro h
      exact h ▸ hr
    · intro hi
      by_contra h
      exact (hj (Q (p,u)) i h hr) hi
  exact (Measure.restrict_congr_set he).trans (hcarrier p i).symm
end Pure

section Purification
variable {P U : Type*} [MeasurableSpace P] [MeasurableSpace U]
  [TopologicalSpace U] [T2Space U] [BorelSpace U] [CompactSpace U] [HasOuterApproxClosed U]
  [SecondCountableTopology U] [ZeroDimensionalSpace U] [StandardBorelSpace U] [Nonempty U]


theorem jointly_borel_countable_label_purification
    (μ : FiniteMeasure U) [NullSingletonClass (μ : Measure U)]
    [((μ : Measure U)).OuterRegular] [((μ : Measure U)).InnerRegularCompactLTTop]
    (A : ℕ → Set (P × U)) (hA : ∀ i, MeasurableSet (A i))
    (t : ℕ → P → ℝ) (ht : ∀ i, Measurable (t i))
    (hfrac : ∀ p, ∃ r : ℕ → Measure U, Measure.sum r = μ ∧
      (∀ i, (r i).real univ = t i p) ∧
      (∀ i, r i (Prod.mk p ⁻¹' (A i))ᶜ = 0)) :
    ∃ Q : P × U → ℕ, Measurable Q ∧
      (∀ p i, (μ : Measure U).real {u | Q (p,u) = i} = t i p) ∧
      (∀ p, ∀ᵐ u ∂(μ : Measure U), (p,u) ∈ A (Q (p,u))) := by
  classical
  have hF (p : P) : (zeros (rowTest μ A t) p).Nonempty := by
    obtain ⟨r,hrs,hrm,hra⟩ := hfrac p
    refine ⟨rowBoxOfRows μ r hrs.le,(rowTest_zeros _ _ _ _ _).2 ?_⟩
    exact ⟨hrm,hra⟩
  obtain ⟨F,hFm,hFext⟩ := exists_extreme_rowField μ A hA t ht hF
  let r (p : P) (i : ℕ) := (F p).measure i
  have hrM (p : P) (i : ℕ) : (r p i).real univ = t i p :=
    ((rowTest_zeros _ _ _ _ _).1 (hFext p).1).1 i
  have hrS (p : P) (i : ℕ) : r p i (Prod.mk p ⁻¹' (A i))ᶜ = 0 :=
    ((rowTest_zeros _ _ _ _ _).1 (hFext p).1).2 i
  have hrLe (p : P) : Measure.sum (r p) ≤ μ := (F p).sum_le
  have hrSum (p : P) : Measure.sum (r p) = μ := by
    let hf : IsFiniteMeasure (Measure.sum (r p)) := isFiniteMeasure_of_le _ (hrLe p)
    apply Measure.eq_of_le_of_measure_univ_eq (hrLe p)
    obtain ⟨q,hq,hmq,_⟩ := hfrac p
    rw [← hq,Measure.sum_apply _ MeasurableSet.univ,Measure.sum_apply _ MeasurableSet.univ]
    congr 1
    funext i
    have h : IsFiniteMeasure (q i) :=
      isFiniteMeasure_of_le _ ((Measure.le_sum q i).trans hq.le)
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
      ((hrM p i).trans (hmq i).symm)
  have hd (p : P) : Pairwise (fun i j => r p i ⟂ₘ r p j) := by
    apply disjoint_rows_of_no_midpoint μ (r p) (hrLe p) (fun n => Prod.mk p ⁻¹' (A n))
      (fun j => (hA j).preimage measurable_prodMk_left) (hrS p)
    intro x y hxs hys hM hS he
    let X := rowBoxOfRows μ x (hxs.trans (hrSum p)).le
    let Y := rowBoxOfRows μ y (hys.trans (hrSum p)).le
    have hx : X ∈ zeros (rowTest μ A t) p := (rowTest_zeros _ _ _ _ _).2
      ⟨fun i => (congrArg ENNReal.toReal (hM i).1).trans (hrM p i),fun i => (hS i).1⟩
    have hy : Y ∈ zeros (rowTest μ A t) p := (rowTest_zeros _ _ _ _ _).2
      ⟨fun i => (congrArg ENNReal.toReal (hM i).2).trans (hrM p i),fun i => (hS i).2⟩
    obtain ⟨hx',hy'⟩ := (hFext p).2 X Y hx hy he
    exact ⟨congrArg (fun z : RowBox μ => z.measure) hx',congrArg (fun z : RowBox μ => z.measure) hy'⟩
  have hE (i : ℕ) : ∃ E : Set (P × U), MeasurableSet E ∧
      ∀ p, r p i = (μ : Measure U).restrict (Prod.mk p ⁻¹' E) :=
    jointly_borel_carriers μ ((RowBox.row_continuous μ i).measurable.comp hFm)
      (fun p => by
        change ∃ B : Set U, MeasurableSet B ∧ r p i = (μ : Measure U).restrict B
        exact disjoint_row_is_restriction μ (r p) (hrSum p) (hd p) i)
  choose E hEm hEc using hE
  obtain ⟨Q,hQ,hQlaw⟩ := actual_map_of_borel_carriers μ r E hEm (fun p i => hEc i p) hrSum hd
  refine ⟨Q,hQ,?_ ,?_⟩
  · intro p i
    have h := congrArg (fun γ : Measure U => γ.real univ) (hQlaw p i)
    rw [measureReal_def,Measure.restrict_apply_univ] at h
    exact h.trans (hrM p i)
  · intro p
    have hbad (i : ℕ) : ∀ᵐ u ∂(μ : Measure U), Q (p,u) = i → (p,u) ∈ A i := by
      have h0 := hrS p i
      rw [← hQlaw p i,Measure.restrict_apply ((hA i).preimage measurable_prodMk_left).compl] at h0
      rw [ae_iff]
      have hh : {u | ¬ (Q (p,u) = i → (p,u) ∈ A i)} =
          (Prod.mk p ⁻¹' A i)ᶜ ∩ {u | Q (p,u) = i} := by
        ext u
        simp [and_comm]
      rwa [hh]
    exact (ae_all_iff.2 hbad).mono fun _ hu => hu _ rfl


end Purification



lemma fairStream_zeroDimensional : ZeroDimensionalSpace Stream := by
  apply ZeroDimensionalSpace.of_isTopologicalBasis _
    (isTopologicalBasis_pi (fun _ : ℕ => isTopologicalBasis_singletons Bool))
  rintro S ⟨Y,f,hY,rfl⟩
  rw [Set.pi_def]
  exact isClopen_biInter_finset (fun i _ => by
    have h : IsClopen (Y i) := ⟨isClosed_discrete _,isOpen_discrete _⟩
    exact h.preimage (continuous_apply i))

theorem jointly_borel_fair_countable_label_purification {P : Type*} [MeasurableSpace P]
    (A : ℕ → Set (P × Stream)) (hA : ∀ i, MeasurableSet (A i))
    (t : ℕ → P → ℝ) (ht : ∀ i, Measurable (t i))
    (hfrac : ∀ p, ∃ r : ℕ → Measure Stream, Measure.sum r = fair ℕ ∧
      (∀ i, (r i).real univ = t i p) ∧
      (∀ i, r i (Prod.mk p ⁻¹' (A i))ᶜ = 0)) :
    ∃ Q : P × Stream → ℕ, Measurable Q ∧
      (∀ p i, (fair ℕ).real {u | Q (p,u) = i} = t i p) ∧
      (∀ p, ∀ᵐ u ∂fair ℕ, (p,u) ∈ A (Q (p,u))) := by
  let hZero : ZeroDimensionalSpace Stream := fairStream_zeroDimensional
  let M : FiniteMeasure Stream := ⟨fair ℕ,inferInstance⟩
  let hNo : NullSingletonClass (M : Measure Stream) := fairStream_nullSingleton
  exact jointly_borel_countable_label_purification M A hA t ht hfrac


end
end InvariantsUniversality.Transport.Transfer


open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.ConditionalRead

noncomputable section
variable {A U : Type*} [MeasurableSpace A] [MeasurableSpace U]

lemma ae_transport_preserving {ν : Measure A} {μ : Measure U} {f : U → A}
    {P : A → Prop} (hf : MeasurePreserving f μ ν) (ha : ∀ᵐ a ∂ν, P a) :
    ∀ᵐ u ∂μ, P (f u) :=
  ae_of_ae_map hf.measurable.aemeasurable (hf.map_eq.symm ▸ ha)

lemma ae_marginal_left {Q : Type*} [MeasurableSpace Q] {μ : Measure A}
    {κ : Measure (A × Q)} (hκ : κ.fst ≪ μ) {P : A → Prop} (hp : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ z ∂κ, P z.1 :=
  ae_of_ae_map measurable_fst.aemeasurable (hp.filter_mono hκ.ae_le)

lemma ae_marginal_right {Q : Type*} [MeasurableSpace Q] {μ : Measure A}
    {κ : Measure (Q × A)} (hκ : κ.snd ≪ μ) {P : A → Prop} (hp : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ z ∂κ, P z.2 :=
  ae_of_ae_map measurable_snd.aemeasurable (hp.filter_mono hκ.ae_le)

theorem map_writer_rect {V : Type*} [MeasurableSpace V]
    (η : Measure A) (m : Measure U) [SFinite m]
    {q : A × U → V} (hq : Measurable q) {S : Set A} (hS : MeasurableSet S)
    {T : Set V} (hT : MeasurableSet T) :
    ((η.prod m).map (fun z => (z.1,q z))) (S ×ˢ T) =
      ∫⁻ a in S, (m.map (fun u => q (a,u))) T ∂η := by
  classical
  have hq' : Measurable (fun z => (z.1,q z)) := measurable_fst.prodMk hq
  rw [Measure.map_apply hq' (hS.prod hT), Measure.prod_apply (hq' (hS.prod hT))]
  have he (a : A) :
      Prod.mk a ⁻¹' ((fun z : A × U => (z.1,q z)) ⁻¹' (S ×ˢ T)) =
      if a ∈ S then (fun u => q (a,u)) ⁻¹' T else ∅ := by
    by_cases h : a ∈ S <;> ext <;> simp [h]
  rw [← lintegral_indicator hS]
  apply lintegral_congr
  intro a
  have ham : Measurable (fun u => q (a,u)) := hq.comp measurable_prodMk_left
  rw [he]
  by_cases ha : a ∈ S <;> simp [ha,Measure.map_apply ham hT]

lemma measurable_writer_kernel {V : Type*} [MeasurableSpace V] (m : Measure U) [SFinite m]
    {q : A × U → V} (hq : Measurable q) :
    Measurable (fun a => m.map (fun u => q (a,u))) := by
  apply Measure.measurable_measure.2
  intro S hS
  have he (a : A) :
      m.map (fun u => q (a,u)) S = m (Prod.mk a ⁻¹' (q ⁻¹' S)) :=
    Measure.map_apply (hq.comp measurable_prodMk_left) hS
  simp_rw [he]
  exact measurable_measure_prodMk_left (hq hS)

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]

def stdCondKernel (ρ : Measure (A × X)) : Kernel A X :=
  ⟨conditionalStandard ρ, measurable_conditionalStandard ρ⟩

instance stdCondKernel_markov (ρ : Measure (A × X)) : IsMarkovKernel (stdCondKernel ρ) :=
  ⟨conditionalStandard_isProbability ρ⟩

lemma conditionalStandard_compProd (ρ : Measure (A × X)) [IsFiniteMeasure ρ] :
    ρ = ρ.fst ⊗ₘ stdCondKernel ρ := by
  apply Measure.ext_prod
  intro S T hS hT
  rw [Measure.compProd_apply_prod hS hT]
  exact (conditionalStandard_rect ρ hS hT).symm

lemma conditionalStandard_support (ρ : Measure (A × X)) [IsFiniteMeasure ρ]
    {S : Set (A × X)} (hS : MeasurableSet S) (h0 : ρ S = 0) :
    ∀ᵐ a ∂ρ.fst, conditionalStandard ρ a (Prod.mk a ⁻¹' S) = 0 := by
  have hh : ∫⁻ a, conditionalStandard ρ a (Prod.mk a ⁻¹' S) ∂ρ.fst = 0 := by
    have he := Measure.compProd_apply (μ := ρ.fst) (κ := stdCondKernel ρ) hS
    rw [← conditionalStandard_compProd ρ] at he
    exact he.symm.trans h0
  exact (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left
    (κ := stdCondKernel ρ) hS)).mp hh

theorem conditionalStandard_eq_of_rect (ρ : Measure (A × X)) [IsFiniteMeasure ρ]
    {κ : A → Measure X} [∀ a, IsFiniteMeasure (κ a)] (hκ : Measurable κ)
    (hrect : ∀ {S T}, MeasurableSet S → MeasurableSet T →
      (∫⁻ a in S, κ a T ∂ρ.fst) = ρ (S ×ˢ T)) :
    ∀ᵐ a ∂ρ.fst, conditionalStandard ρ a = κ a := by
  let B (n : Finset ℕ) : Set X := ⋂ i ∈ n, MeasurableSpace.natGeneratingSequence X i
  have hm (n : Finset ℕ) : MeasurableSet (B n) :=
    MeasurableSet.biInter n.countable_toSet
      (fun i _ => MeasurableSpace.measurableSet_natGeneratingSequence (α := X) i)
  have htest (n : Finset ℕ) : ∀ᵐ a ∂ρ.fst, conditionalStandard ρ a (B n) = κ a (B n) := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      ((Measure.measurable_coe (hm n)).comp (measurable_conditionalStandard ρ))
      ((Measure.measurable_coe (hm n)).comp hκ)
    intro S hS _
    change (∫⁻ a in S, conditionalStandard ρ a (B n) ∂ρ.fst) =
      ∫⁻ a in S, κ a (B n) ∂ρ.fst
    rw [conditionalStandard_rect ρ hS (hm n),hrect hS (hm n)]
  filter_upwards [ae_all_iff.2 htest] with a ha
  exact visibleCode_detects_finiteMeasure (funext ha)

theorem conditionalStandard_writer (ν : Measure X) [IsFiniteMeasure ν] (T : X → A)
    (hT : Measurable T) {q : A × Stream → X}
    (hq : MeasurePreserving q ((ν.map T).prod (fair ℕ)) ν)
    (hmark : ∀ᵐ p ∂(ν.map T).prod (fair ℕ), T (q p) = p.1) :
    ∀ᵐ a ∂ν.map T,
      conditionalStandard (observationLaw ν T) a = (fair ℕ).map (fun u => q (a,u)) := by
  let ρ := observationLaw ν T
  have hfst : ρ.fst = ν.map T := observationLaw_fst _ hT
  have hj : ((ν.map T).prod (fair ℕ)).map (fun p => (p.1,q p)) = ρ := by
    have hm : Measurable (fun x => (T x,x)) := hT.prodMk measurable_id
    change _ = ν.map (fun x => (T x,x))
    conv_rhs => rw [← hq.map_eq,Measure.map_map hm hq.measurable]
    apply Measure.map_congr
    exact hmark.mono fun p hp => Prod.ext hp.symm rfl
  rw [← hfst]
  exact conditionalStandard_eq_of_rect ρ (measurable_writer_kernel (fair ℕ) hq.measurable)
    (by
      intro S B hS hB
      rw [hfst, ← map_writer_rect (ν.map T) (fair ℕ) hq.measurable hS hB, hj])

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]


theorem conditionalStandard_map_output (ρ : Measure (A × X)) [IsFiniteMeasure ρ]
    {q : X → Y} (hq : Measurable q) :
    ∀ᵐ a ∂ρ.fst, conditionalStandard (ρ.map (Prod.map (id : A → A) q)) a =
      (conditionalStandard ρ a).map q := by
  let ρ' := ρ.map (Prod.map (id : A → A) q)
  have hg : Measurable (Prod.map (id : A → A) q) :=
    measurable_fst.prodMk (hq.comp measurable_snd)
  have hfst : ρ'.fst = ρ.fst := by
    change (ρ.map _).map Prod.fst = _
    rw [Measure.map_map measurable_fst hg]
    rfl
  let K : A → Measure Y := fun a => (conditionalStandard ρ a).map q
  let hK (a : A) : IsFiniteMeasure (K a) :=
    inferInstanceAs (IsFiniteMeasure ((conditionalStandard ρ a).map q))
  have mK : Measurable K := (Measure.measurable_map q hq).comp (measurable_conditionalStandard ρ)
  have hh : ∀ᵐ a ∂ρ'.fst, conditionalStandard ρ' a = K a := by
    apply conditionalStandard_eq_of_rect ρ' mK
    intro S T hS hT
    rw [hfst]
    simp_rw [K,Measure.map_apply hq hT]
    rw [conditionalStandard_rect ρ hS (hq hT)]
    change ρ (S ×ˢ (q ⁻¹' T)) = (ρ.map (Prod.map (id : A → A) q)) (S ×ˢ T)
    rw [Measure.map_apply hg (hS.prod hT)]
    rfl
  rwa [hfst] at hh

lemma conditionalStandard_const_prod {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] (η : Measure A) [IsFiniteMeasure η]
    (m : Measure X) [IsProbabilityMeasure m] :
    ∀ᵐ a ∂η, conditionalStandard (η.prod m) a = m := by
  have h : ∀ᵐ a ∂(η.prod m).fst, conditionalStandard (η.prod m) a = m := by
    apply conditionalStandard_eq_of_rect (η.prod m) (κ := fun _ => m) measurable_const
    intro S T hS _
    rw [lintegral_const,Measure.fst_prod,Measure.restrict_apply MeasurableSet.univ,univ_inter,
      Measure.prod_prod,mul_comm]
  simpa only [Measure.fst_prod] using h


end
end InvariantsUniversality.Transport.Transfer


open MeasureTheory Set Filter
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.ConditionalRead

noncomputable section


structure TransferIso {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) where
  toFun : X → Y
  invFun : Y → X
  preserving : MeasurePreserving toFun μ ν
  invPreserving : MeasurePreserving invFun ν μ
  leftInv : ∀ᵐ x ∂μ, invFun (toFun x) = x
  rightInv : ∀ᵐ y ∂ν, toFun (invFun y) = y

def TransferIso.reverse {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (J : TransferIso μ ν) : TransferIso ν μ :=
  ⟨J.invFun,J.toFun,J.invPreserving,J.preserving,J.rightInv,J.leftInv⟩

def TransferIso.trans {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}
    (J : TransferIso μ ν) (K : TransferIso ν ρ) : TransferIso μ ρ := by
  refine ⟨K.toFun ∘ J.toFun,J.invFun ∘ K.invFun,K.preserving.comp J.preserving,
    J.invPreserving.comp K.invPreserving,?_ ,?_⟩
  · filter_upwards [J.leftInv,ae_transport_preserving J.preserving K.leftInv] with x hx hy
    change J.invFun (K.invFun (K.toFun (J.toFun x))) = x
    rwa [hy]
  · filter_upwards [K.rightInv,ae_transport_preserving K.invPreserving J.rightInv] with z hz hy
    change K.toFun (J.toFun (J.invFun (K.invFun z))) = z
    rwa [hy]

def labeledTwistIso {A : Type*} [MeasurableSpace A] (η : Measure A) [SigmaFinite η]
    {b : A → Stream} (hb : Measurable b) (ξ : Seed) :
    TransferIso (η.prod (fair ℕ)) (η.prod (fair ℕ)) := by
  let e := labeledTwistEquiv hb ξ
  have he : MeasurePreserving e (η.prod (fair ℕ)) (η.prod (fair ℕ)) :=
    labeled_twist_measurePreserving η hb ξ
  refine ⟨e,e.symm,he,?_ ,?_ ,?_⟩
  · refine ⟨e.symm.measurable,?_⟩
    nth_rw 1 [← he.map_eq]
    rw [Measure.map_map e.symm.measurable e.measurable]
    have h : ⇑e.symm ∘ ⇑e = id := funext (fun x => e.symm_apply_apply x)
    rw [h,Measure.map_id]
  · exact Filter.Eventually.of_forall e.symm_apply_apply
  · exact Filter.Eventually.of_forall e.apply_symm_apply


theorem common_label_pair_transfer {A X Y : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] [MeasurableEq A]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {S : X → A} {T : Y → A} (mS : Measurable S) (mT : Measurable T)
    (hlabel : ν.map T = μ.map S)
    (hDS : ∀ᵐ a ∂μ.map S, NullSingletonClass (conditionalStandard (observationLaw μ S) a))
    (hDT : ∀ᵐ a ∂ν.map T, NullSingletonClass (conditionalStandard (observationLaw ν T) a))
    (κ : ℕ → Measure (X × X)) [∀ i, SFinite (κ i)]
    (κ₁ : ℕ → Measure X) [∀ i, SFinite (κ₁ i)]
    (hk : ∀ i, (κ i).fst ≪ μ ∧ (κ i).snd ≪ μ)
    (hk₁ : ∀ i, κ₁ i ≪ μ)
    (Bad : ℕ → Set ((X × X) × (Y × Y))) (mB : ∀ i, MeasurableSet (Bad i))
    (Bad₁ : ℕ → Set (X × Y)) (mB₁ : ∀ i, MeasurableSet (Bad₁ i))
    (hn : ∀ i, ∀ᵐ w ∂κ i, w.1 ≠ w.2 →
      ((conditionalStandard (observationLaw ν T) (S w.1)).prod
        (conditionalStandard (observationLaw ν T) (S w.2))) (Prod.mk w ⁻¹' Bad i) = 0)
    (hn₁ : ∀ i, ∀ᵐ x ∂κ₁ i,
      (conditionalStandard (observationLaw ν T) (S x)) (Prod.mk x ⁻¹' Bad₁ i) = 0) :
    ∃ J : TransferIso μ ν,
      (∀ᵐ x ∂μ, T (J.toFun x) = S x) ∧
      (∀ i, ∀ᵐ w ∂κ i, w.1 ≠ w.2 → (w,(J.toFun w.1,J.toFun w.2)) ∉ Bad i) ∧
      (∀ i, ∀ᵐ x ∂κ₁ i, (x,J.toFun x) ∉ Bad₁ i) := by
  let η := μ.map S
  obtain ⟨u,Q,hread,hwrite,hIQ,hIR⟩ := exists_observation_fair_chart μ mS hDS
  obtain ⟨v,R,hread',hwrite',hIT,hRT⟩ := exists_observation_fair_chart ν mT hDT
  have hW : ∀ᵐ p ∂(ν.map T).prod (fair ℕ), T (R p) = p.1 :=
    hRT.mono fun _ h => congrArg Prod.fst h
  have hc0 := conditionalStandard_writer ν T mT hwrite' hW
  have hc : ∀ᵐ a ∂η, conditionalStandard (observationLaw ν T) a =
      (fair ℕ).map (fun t => R (a,t)) := by
    rwa [hlabel] at hc0
  have hcX : ∀ᵐ x ∂μ, conditionalStandard (observationLaw ν T) (S x) =
      (fair ℕ).map (fun t => R (S x,t)) :=
    ae_of_ae_map mS.aemeasurable hc
  have hWη : ∀ᵐ p ∂η.prod (fair ℕ), T (R p) = p.1 := by rwa [hlabel] at hW
  rw [hlabel] at hread' hwrite' hRT
  let JS : TransferIso μ (η.prod (fair ℕ)) :=
    ⟨fun x => (S x,u x),Q,hread,hwrite,hIQ,hIR⟩
  let JT : TransferIso ν (η.prod (fair ℕ)) :=
    ⟨fun y => (T y,v y),R,hread',hwrite',hIT,hRT⟩
  let b := MeasurableSpace.mapNatBool A
  have mb := MeasurableSpace.measurable_mapNatBool A
  have ib := MeasurableSpace.injective_mapNatBool A
  have mu : Measurable u := measurable_snd.comp hread.measurable
  have mBS : Measurable (b ∘ S) := mb.comp mS
  let B (i : ℕ) : Set ((X × X) × (Stream × Stream)) :=
    (fun z : (X × X) × (Stream × Stream) =>
      (z.1,(R (S z.1.1,z.2.1),R (S z.1.2,z.2.2)))) ⁻¹' Bad i
  let B₁ (i : ℕ) : Set (X × Stream) :=
    (fun z : X × Stream => (z.1,R (S z.1,z.2))) ⁻¹' Bad₁ i
  have mB' (i : ℕ) : MeasurableSet (B i) := by
    apply (mB i).preimage
    exact measurable_fst.prodMk
      ((hwrite'.measurable.comp ((mS.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_fst.comp measurable_snd))).prodMk
      (hwrite'.measurable.comp ((mS.comp (measurable_snd.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd))))
  have mB₁' (i : ℕ) : MeasurableSet (B₁ i) := (mB₁ i).preimage
    (measurable_fst.prodMk (hwrite'.measurable.comp ((mS.comp measurable_fst).prodMk measurable_snd)))
  have hnB (i : ℕ) : ∀ᵐ w ∂κ i, (b (S w.1),u w.1) ≠ (b (S w.2),u w.2) →
      ((fair ℕ).prod (fair ℕ)) (Prod.mk w ⁻¹' B i) = 0 := by
    filter_upwards [ae_marginal_left (hk i).1 hcX, ae_marginal_right (hk i).2 hcX,hn i] with
      w hc₁ hc₂ hnW hdist
    let R₁ : Stream → Y := fun t => R (S w.1,t)
    let R₂ : Stream → Y := fun t => R (S w.2,t)
    have hm₁ : Measurable R₁ := hwrite'.measurable.comp measurable_prodMk_left
    have hm₂ : Measurable R₂ := hwrite'.measurable.comp measurable_prodMk_left
    have hx : w.1 ≠ w.2 := fun e => hdist (by rw [e])
    have he := hnW hx
    rw [hc₁,hc₂] at he
    have he' : ((fair ℕ).map R₁).prod ((fair ℕ).map R₂)
        (Prod.mk w ⁻¹' Bad i) = 0 := he
    have hm : Measurable (Prod.map R₁ R₂) :=
      (hm₁.comp measurable_fst).prodMk (hm₂.comp measurable_snd)
    rw [Measure.map_prod_map _ _ hm₁ hm₂, Measure.map_apply
      hm ((mB i).preimage measurable_prodMk_left)] at he'
    exact he'
  have hnB₁ (i : ℕ) : ∀ᵐ x ∂κ₁ i, (fair ℕ) (Prod.mk x ⁻¹' B₁ i) = 0 := by
    filter_upwards [hcX.filter_mono (hk₁ i).ae_le,hn₁ i] with x hx hy
    rw [hx] at hy
    have hm : Measurable (fun u : Stream => R (S x,u)) :=
      hwrite'.measurable.comp measurable_prodMk_left
    rw [Measure.map_apply hm ((mB₁ i).preimage measurable_prodMk_left)] at hy
    exact hy
  have hPairs := ae_simultaneous_pair_avoidance mBS mu κ B mB' hnB
  have hSingles := ae_simultaneous_single_avoidance mBS mu κ₁ B₁ mB₁' hnB₁
  obtain ⟨ξ,hPair,hSingle⟩ := (hPairs.and hSingles).exists
  let Jmid := labeledTwistIso η mb ξ
  let J := (JS.trans Jmid).trans JT.reverse
  have hmid (x : X) : J.toFun x = R (S x, twist ξ (b (S x)) (u x)) := rfl
  refine ⟨J,?_ ,?_ ,?_⟩
  · have h0 := ae_transport_preserving (JS.trans Jmid).preserving hWη
    exact h0
  · intro i
    filter_upwards [hPair i,ae_marginal_left (hk i).1 hIQ,ae_marginal_right (hk i).2 hIQ] with
      w he hl hr hd
    have hsep : (b (S w.1),u w.1) ≠ (b (S w.2),u w.2) := fun heq => by
      have ha : S w.1 = S w.2 := ib (congrArg Prod.fst heq)
      have hb : u w.1 = u w.2 := congrArg Prod.snd heq
      exact hd (hl.symm.trans ((congrArg Q (Prod.ext ha hb)).trans hr))
    exact he hsep
  · intro i
    exact hSingle i


end
end InvariantsUniversality.Transport.Transfer


open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.ConditionalRead

noncomputable section
variable {A : Type*} [MeasurableSpace A]


def requestRow (K : Measure (Stream × ℕ)) (i : ℕ) : Measure Stream :=
  (K.restrict (Prod.snd ⁻¹' {i})).map Prod.fst

lemma requestRow_sum (K : Measure (Stream × ℕ)) :
    Measure.sum (requestRow K) = K.map Prod.fst := by
  apply Measure.ext
  intro S hS
  rw [Measure.sum_apply _ hS,Measure.map_apply measurable_fst hS]
  have he (i : ℕ) : requestRow K i S =
      K ((Prod.fst ⁻¹' S) ∩ (Prod.snd ⁻¹' {i})) := by
    rw [requestRow,Measure.map_apply measurable_fst hS,Measure.restrict_apply (hS.preimage measurable_fst)]
  simp_rw [he]
  rw [← measure_iUnion]
  · congr 1
    ext x
    simp
  · intro i j h
    exact Set.disjoint_left.2 fun x hx hy => h (hx.2.symm.trans hy.2)
  · exact fun _ => (hS.preimage measurable_fst).inter (measurable_snd (measurableSet_singleton _))

lemma requestRow_univ (K : Measure (Stream × ℕ)) (i : ℕ) :
    requestRow K i univ = K (Prod.snd ⁻¹' {i}) := by
  rw [requestRow,Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]

lemma requestRow_support {K : Measure (Stream × ℕ)} {B : Set (Stream × ℕ)}
    {C : Set Stream} (hC : MeasurableSet C) {i : ℕ}
    (hB : K B = 0) (h : ∀ (u : Stream), u ∉ C → (u,i) ∈ B) :
    requestRow K i Cᶜ = 0 := by
  rw [requestRow,Measure.map_apply measurable_fst hC.compl,
    Measure.restrict_apply (hC.compl.preimage measurable_fst)]
  apply measure_mono_null _ hB
  rintro ⟨u,j⟩ ⟨hu,hj⟩
  have ej : j=i := hj
  subst j
  exact h u hu


theorem purify_request_on_fair_chart (ρ : Measure (A × (Stream × ℕ))) [IsFiniteMeasure ρ]
    (Areq : ℕ → Set (A × Stream)) (mA : ∀ i, MeasurableSet (Areq i))
    (hTape : ρ.map (Prod.map (id : A → A) Prod.fst) = ρ.fst.prod (fair ℕ))
    (hReq : ∀ᵐ z ∂ρ, (z.1,z.2.1) ∈ Areq z.2.2) :
    ∃ q : A × Stream → ℕ, Measurable q ∧
      (∀ᵐ z ∂ρ.fst.prod (fair ℕ), z ∈ Areq (q z)) ∧
      ((ρ.fst.prod (fair ℕ)).map (fun z => (z.1,q z))) =
        ρ.map (Prod.map (id : A → A) Prod.snd) := by
  classical
  let K := conditionalStandard ρ
  let B : Set (A × (Stream × ℕ)) := {z | (z.1,z.2.1) ∉ Areq z.2.2}
  have mB : MeasurableSet B := by
    have he : B = ⋃ j : ℕ, {z : A × (Stream × ℕ) | z.2.2 = j} ∩
        ((fun z => (z.1,z.2.1)) ⁻¹' Areq j)ᶜ := by ext z; simp [B]
    rw [he]
    exact MeasurableSet.iUnion fun j => (((measurable_snd.comp measurable_snd)
      (measurableSet_singleton j))).inter
      (((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) (mA j)).compl)
  have hs : ∀ᵐ a ∂ρ.fst, K a (Prod.mk a ⁻¹' B) = 0 :=
    conditionalStandard_support ρ mB (ae_iff.1 hReq)
  have hK : ∀ᵐ a ∂ρ.fst, (K a).map Prod.fst = fair ℕ := by
    have h := conditionalStandard_map_output (A := A) ρ (q := Prod.fst) measurable_fst
    rw [hTape] at h
    exact (h.and (conditionalStandard_const_prod ρ.fst (fair ℕ))).mono
      (fun _ h' => h'.1.symm.trans h'.2)
  let D : Set A := {a | visibleCode ((K a).map Prod.fst) = visibleCode (fair ℕ) ∧
    K a (Prod.mk a ⁻¹' B) = 0}
  have hmK : Measurable K := measurable_conditionalStandard ρ
  have mD : MeasurableSet D := by
    exact (measurableSet_eq_fun
      ((visibleCode_measurable).comp ((Measure.measurable_map Prod.fst measurable_fst).comp hmK))
      measurable_const).inter
      (measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left (κ := stdCondKernel ρ) mB)
        measurable_const)
  have hD : ∀ᵐ a ∂ρ.fst, a ∈ D := (hK.and hs).mono fun _ h => ⟨congrArg visibleCode h.1,h.2⟩
  let liftD : D × Stream → A × Stream := fun z => (z.1.1,z.2)
  have mLift : Measurable liftD :=
    (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  let t (i : ℕ) (a : D) : ℝ := (K a.1).real (Prod.snd ⁻¹' {i})
  have mt (i : ℕ) : Measurable (t i) :=
    (((Measure.measurable_coe (measurable_snd (measurableSet_singleton i))).comp hmK).comp
      measurable_subtype_coe).ennreal_toReal
  have hf (a : D) : ∃ r : ℕ → Measure Stream, Measure.sum r = fair ℕ ∧
      (∀ i, (r i).real univ = t i a) ∧
      (∀ i, r i (Prod.mk a ⁻¹' (liftD ⁻¹' Areq i))ᶜ = 0) := by
    refine ⟨requestRow (K a.1), (requestRow_sum _).trans
      (visibleCode_detects_finiteMeasure a.2.1), ?_, ?_⟩
    · intro i
      change (requestRow (K a.1) i univ).toReal = (K a.1 (Prod.snd ⁻¹' {i})).toReal
      rw [requestRow_univ]
    · intro i
      change requestRow (K a.1) i ((Prod.mk a.1 ⁻¹' Areq i)ᶜ) = 0
      apply requestRow_support ((mA i).preimage measurable_prodMk_left) a.2.2
      intro u hu
      exact hu
  obtain ⟨q,hq,hqm,hqa⟩ :=
    jointly_borel_fair_countable_label_purification (fun i => liftD ⁻¹' Areq i)
      (fun i => mLift (mA i)) t mt hf
  let E : Set (A × Stream) := Prod.fst ⁻¹' D
  have mE : MeasurableSet E := mD.preimage measurable_fst
  let qq (z : A × Stream) : ℕ := if h : z ∈ E then q (⟨z.1,h⟩,z.2) else 0
  have hqq : Measurable qq := by
    have hm : Measurable (fun z : E => ((⟨z.1.1,z.2⟩ : D),z.1.2)) :=
      (((measurable_fst.comp measurable_subtype_coe).subtype_mk).prodMk
        (measurable_snd.comp measurable_subtype_coe))
    exact (hq.comp hm).dite measurable_const mE
  have he (a : D) (u : Stream) : qq (a.1,u) = q (a,u) := dite_eq_left a.2
  have hgood : ∀ᵐ a ∂ρ.fst, ∀ᵐ u ∂fair ℕ, (a,u) ∈ Areq (qq (a,u)) := by
    filter_upwards [hD] with a ha
    exact (hqa ⟨a,ha⟩).mono fun u hu => by
      change (a,u) ∈ Areq (q (⟨a,ha⟩,u)) at hu
      rwa [he ⟨a,ha⟩ u]
  have mGood : MeasurableSet {z : A × Stream | z ∈ Areq (qq z)} := by
    have hs' : {z : A × Stream | z ∈ Areq (qq z)} =
        ⋃ i, {z | qq z = i} ∩ Areq i := by ext z; simp
    rw [hs']
    exact MeasurableSet.iUnion fun i => (hqq (measurableSet_singleton i)).inter (mA i)
  refine ⟨qq,hqq,(Measure.ae_prod_iff_ae_ae mGood).2 hgood,?_⟩
  have hk : ∀ᵐ a ∂ρ.fst, (fair ℕ).map (fun u => qq (a,u)) = (K a).map Prod.snd := by
    filter_upwards [hD] with a ha
    apply Measure.ext_iff_singleton.2
    intro i
    have msec : Measurable (fun u => qq (a,u)) := hqq.comp measurable_prodMk_left
    rw [Measure.map_apply msec (measurableSet_singleton i),
      Measure.map_apply measurable_snd (measurableSet_singleton i)]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    change (fair ℕ).real {u | qq (a,u) = i} = t i ⟨a,ha⟩
    simpa only [he ⟨a,ha⟩] using hqm ⟨a,ha⟩ i
  apply Measure.ext_prod
  intro S T hS hT
  rw [map_writer_rect ρ.fst (fair ℕ) hqq hS hT]
  have hm : Measurable (Prod.map (id : A → A) (Prod.snd : Stream × ℕ → ℕ)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  rw [Measure.map_apply hm (hS.prod hT)]
  change (∫⁻ a in S, ((fair ℕ).map (fun u => qq (a,u))) T ∂ρ.fst) =
    ρ (S ×ˢ (Prod.snd ⁻¹' T))
  rw [← conditionalStandard_rect ρ hS (measurable_snd hT)]
  apply lintegral_congr_ae
  filter_upwards [hk.filter_mono (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le] with a ha
  rw [ha, Measure.map_apply measurable_snd hT]


end
end InvariantsUniversality.Transport.Transfer


open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.ConditionalRead

noncomputable section
variable {A : Type*} [MeasurableSpace A]


def physicalRequestCell (c : A × Stream → ℕ) (a : A × ℕ) : Measure (A × Stream) :=
  (normCell (fair ℕ) c a).map (Prod.mk a.1)

def requestLabel (c : A × Stream → ℕ) (z : A × Stream) : A × ℕ :=
  (z.1,c z)

lemma measurable_requestLabel {c : A × Stream → ℕ} (hc : Measurable c) :
    Measurable (requestLabel c) := measurable_fst.prodMk hc

lemma measurable_physicalRequestCell {c : A × Stream → ℕ} (hc : Measurable c) :
    Measurable (physicalRequestCell c) := by
  let κ : Kernel (A × ℕ) Stream := ⟨normCell (fair ℕ) c,measurable_normCell (fair ℕ) hc⟩
  let hFinite : IsMarkovKernel κ := ⟨normCell_probability (fair ℕ) c⟩
  apply Measure.measurable_measure.2
  intro B hB
  have he (a : A × ℕ) : physicalRequestCell c a B =
    κ a (Prod.mk a ⁻¹' {p : (A × ℕ) × Stream | (p.1.1,p.2) ∈ B}) :=
    Measure.map_apply measurable_prodMk_left hB
  simp_rw [he]
  apply Kernel.measurable_kernel_prodMk_left (κ := κ)
  exact ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hB

instance physicalRequestCell_probability (c : A × Stream → ℕ) (a : A × ℕ) :
    IsProbabilityMeasure (physicalRequestCell c a) := by
  have hc : IsProbabilityMeasure (normCell (fair ℕ) c a) := normCell_probability _ _ _
  exact ⟨by rw [physicalRequestCell,Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

lemma physicalRequestCell_ac (c : A × Stream → ℕ) (a : A × ℕ) :
    physicalRequestCell c a ≪ (fair ℕ).map (Prod.mk a.1) :=
  (normCell_absolutelyContinuous (fair ℕ) c a).map measurable_prodMk_left

lemma physicalRequestCell_diffuse [MeasurableSingletonClass A] (c : A × Stream → ℕ) (a : A × ℕ) :
    NullSingletonClass (physicalRequestCell c a) := by
  constructor
  intro z
  have h : Prod.mk a.1 ⁻¹' {z} ⊆ {z.2} := fun _ hx => congrArg Prod.snd hx
  rw [physicalRequestCell,Measure.map_apply measurable_prodMk_left (measurableSet_singleton z)]
  apply measure_mono_null h
  exact (normCell_atomless (fair ℕ) c a).measure_singleton _


theorem physicalRequestCell_conditional (η : Measure A) [IsFiniteMeasure η]
    [StandardBorelSpace A] [Nonempty A]
    {c : A × Stream → ℕ} (hc : Measurable c) :
    ∀ᵐ a ∂(η.prod (fair ℕ)).map (requestLabel c),
      conditionalStandard (observationLaw (η.prod (fair ℕ)) (requestLabel c)) a =
        physicalRequestCell c a := by
  let μ := η.prod (fair ℕ)
  let L := requestLabel c
  let ρ := observationLaw μ L
  let B := physicalRequestCell c
  have mL := measurable_requestLabel hc
  have hF : ρ.fst = μ.map L := observationLaw_fst μ mL
  have hh : ∀ᵐ a ∂ρ.fst, conditionalStandard ρ a = B a := by
    apply conditionalStandard_eq_of_rect ρ (measurable_physicalRequestCell hc)
    intro S T hS hT
    let K : A × ℕ → ℝ≥0∞ := fun p => B p T
    have mk : Measurable K := (Measure.measurable_coe hT).comp (measurable_physicalRequestCell hc)
    change (∫⁻ p in S, K p ∂ρ.fst) = ρ (S ×ˢ T)
    rw [hF, ← lintegral_indicator hS, lintegral_map (mk.indicator hS) mL,
      lintegral_prod (fun z => S.indicator K (L z)) ((mk.indicator hS).comp mL).aemeasurable]
    have mJ : Measurable (fun z => (L z,z)) := mL.prodMk measurable_id
    change _ = (μ.map (fun z => (L z,z))) (S ×ˢ T)
    rw [Measure.map_apply mJ (hS.prod hT)]
    have mT' : MeasurableSet ((fun z => (L z,z)) ⁻¹' (S ×ˢ T)) := mJ (hS.prod hT)
    change _ = (η.prod (fair ℕ)) _
    rw [Measure.prod_apply mT']
    apply lintegral_congr
    intro a
    let S' := Prod.mk a ⁻¹' S
    let T' := Prod.mk a ⁻¹' T
    have mS' : MeasurableSet S' := hS.preimage measurable_prodMk_left
    have mT'' : MeasurableSet T' := hT.preimage measurable_prodMk_left
    have hC : MeasurableSet {u | c (a,u) ∈ S'} :=
      mS'.preimage (hc.comp measurable_prodMk_left)
    have hf : (fun u => S.indicator K (L (a,u))) =
      {u | c (a,u) ∈ S'}.indicator (fun u => normCell (fair ℕ) c (a,c (a,u)) T') := by
      funext u
      have he : K (L (a,u)) = normCell (fair ℕ) c (a,c (a,u)) T' :=
        Measure.map_apply measurable_prodMk_left hT
      classical
      by_cases hs : L (a,u) ∈ S
      · have hs' : u ∈ {u | c (a,u) ∈ S'} := hs
        rwa [indicator_of_mem hs,indicator_of_mem hs']
      · have hs' : u ∉ {u | c (a,u) ∈ S'} := hs
        rw [indicator_of_notMem hs,indicator_of_notMem hs']
    rw [hf,lintegral_indicator hC,normCell_fiber_integral (fair ℕ) hc a (Set.to_countable (Set.range (fun u : Stream => c (a,u)))) mT'']
    rfl
  rwa [hF] at hh

lemma diffuse_request_target (η : Measure A) [IsFiniteMeasure η]
    [StandardBorelSpace A] [Nonempty A] {c : A × Stream → ℕ} (hc : Measurable c) :
    ∀ᵐ a ∂(η.prod (fair ℕ)).map (requestLabel c),
      NullSingletonClass (conditionalStandard (observationLaw (η.prod (fair ℕ)) (requestLabel c)) a) :=
  (physicalRequestCell_conditional η hc).mono fun a ha => ha.symm ▸ physicalRequestCell_diffuse c a


theorem independent_tape_observation_diffuse {W : Type*} [MeasurableSpace W]
    [StandardBorelSpace W] [Nonempty W] (ρ : Measure W) [IsFiniteMeasure ρ]
    {L : W → A} (hL : Measurable L) :
    ∀ᵐ a ∂(ρ.prod (fair ℕ)).map (L ∘ Prod.fst),
      NullSingletonClass
        (conditionalStandard (observationLaw (ρ.prod (fair ℕ)) (L ∘ Prod.fst)) a) := by
  let μ := ρ.prod (fair ℕ)
  let T : W × Stream → A := L ∘ Prod.fst
  let J := observationLaw μ T
  have hT : Measurable T := hL.comp measurable_fst
  have hfst : J.fst = μ.map T := observationLaw_fst _ hT
  have hμ : μ.map T = ρ.map L := by
    change μ.map (L ∘ Prod.fst) = _
    rw [← Measure.map_map hL measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
  have hJ : J.map (Prod.map (id : A → A) Prod.snd) = (ρ.map L).prod (fair ℕ) := by
    have m : Measurable (Prod.map (id : A → A) (Prod.snd : W × Stream → Stream)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    change (μ.map (fun x => (T x,x))).map (Prod.map (id : A → A) Prod.snd) = _
    have mJ : Measurable (fun x : W × Stream => (T x,x)) := hT.prodMk measurable_id
    rw [Measure.map_map m mJ]
    change (ρ.prod (fair ℕ)).map (Prod.map L (id : Stream → Stream)) = _
    rw [← Measure.map_prod_map _ _ hL measurable_id,Measure.map_id]
  have ht := conditionalStandard_map_output J (q := Prod.snd) measurable_snd
  rw [hJ,hfst,hμ] at ht
  have ht' := conditionalStandard_const_prod (ρ.map L) (fair ℕ)
  rw [show (ρ.prod (fair ℕ)).map (L ∘ Prod.fst) = ρ.map L from hμ]
  filter_upwards [ht,ht'] with a ha ha'
  constructor
  intro x
  let m := conditionalStandard J a
  have hm : m.map Prod.snd = fair ℕ := ha.symm.trans ha'
  have Hz := congrArg (fun ν : Measure Stream => ν {x.2}) hm
  rw [Measure.map_apply measurable_snd (measurableSet_singleton _), measure_singleton] at Hz
  exact measure_mono_null (fun y hy => congrArg Prod.snd hy) Hz


end
end InvariantsUniversality.Transport.Transfer


open MeasureTheory Set Filter
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.ConditionalRead
noncomputable section

abbrev Occurrence (W : Type*) := W × Stream


theorem transfer_on_supplied_fair_chart {A W : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (η : Measure A) [IsFiniteMeasure η] (ρ : Measure W) [IsFiniteMeasure ρ]
    {Y : W → A × Stream} (hY : MeasurePreserving Y ρ (η.prod (fair ℕ)))
    {ℓ : W → ℕ} (mℓ : Measurable ℓ)
    (Areq : ℕ → Set (A × Stream)) (mA : ∀ i, MeasurableSet (Areq i))
    (hReq : ∀ᵐ w ∂ρ, Y w ∈ Areq (ℓ w))
    (κ : ℕ → Measure (Occurrence W × Occurrence W)) [∀ i, SFinite (κ i)]
    (κ₁ : ℕ → Measure (Occurrence W)) [∀ i, SFinite (κ₁ i)]
    (hk : ∀ i, (κ i).fst ≪ (ρ.prod (fair ℕ)) ∧ (κ i).snd ≪ (ρ.prod (fair ℕ)))
    (hk₁ : ∀ i, κ₁ i ≪ (ρ.prod (fair ℕ)))
    (Bad : ℕ → Set ((Occurrence W × Occurrence W) × ((A × Stream) × (A × Stream))))
    (mB : ∀ i, MeasurableSet (Bad i))
    (Bad₁ : ℕ → Set (Occurrence W × (A × Stream))) (mB₁ : ∀ i, MeasurableSet (Bad₁ i))
    (hN : ∀ i, ∀ᵐ w ∂κ i, w.1 ≠ w.2 →
      ((fair ℕ).map (Prod.mk (Y w.1.1).1)).prod ((fair ℕ).map (Prod.mk (Y w.2.1).1))
        (Prod.mk w ⁻¹' Bad i) = 0)
    (hN₁ : ∀ i, ∀ᵐ x ∂κ₁ i,
      ((fair ℕ).map (Prod.mk (Y x.1).1)) (Prod.mk x ⁻¹' Bad₁ i) = 0) :
    ∃ J : TransferIso (ρ.prod (fair ℕ)) (η.prod (fair ℕ)),
      (∀ᵐ x ∂ρ.prod (fair ℕ), (J.toFun x).1 = (Y x.1).1 ∧ J.toFun x ∈ Areq (ℓ x.1)) ∧
      (∀ i, ∀ᵐ w ∂κ i, w.1 ≠ w.2 → (w,(J.toFun w.1,J.toFun w.2)) ∉ Bad i) ∧
      (∀ i, ∀ᵐ x ∂κ₁ i, (x,J.toFun x) ∉ Bad₁ i) := by
  let ν := η.prod (fair ℕ)
  let μ := ρ.prod (fair ℕ)
  let g : W → A × (Stream × ℕ) := fun w => ((Y w).1,((Y w).2,ℓ w))
  let ρ' := ρ.map g
  have mg : Measurable g := (measurable_fst.comp hY.measurable).prodMk
    ((measurable_snd.comp hY.measurable).prodMk mℓ)
  have hproj : ρ'.map (Prod.map (id : A → A) Prod.fst) = ν := by
    have hmp : Measurable (Prod.map (id : A → A) (Prod.fst : Stream × ℕ → Stream)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    change (ρ.map g).map _ = _
    rw [Measure.map_map hmp mg]
    exact hY.map_eq
  have hfst : ρ'.fst = η := by
    have hp := congrArg Measure.fst hproj
    have hmp : Measurable (Prod.map (id : A → A) (Prod.fst : Stream × ℕ → Stream)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    change (Measure.map _ ρ').map Prod.fst = ν.fst at hp
    rw [Measure.map_map measurable_fst hmp] at hp
    change ρ'.fst = ν.fst at hp
    rw [show ν.fst = η from by
      change (η.prod (fair ℕ)).map Prod.fst = η
      rw [Measure.map_fst_prod,measure_univ,one_smul]] at hp
    exact hp
  have hMeas : MeasurableSet {z : A × (Stream × ℕ) | (z.1,z.2.1) ∈ Areq z.2.2} := by
    have he : {z : A × (Stream × ℕ) | (z.1,z.2.1) ∈ Areq z.2.2} =
      ⋃ j : ℕ, {z : A × (Stream × ℕ) | z.2.2 = j} ∩ ((fun z => (z.1,z.2.1)) ⁻¹' Areq j) := by
      ext z; simp
    rw [he]
    exact MeasurableSet.iUnion fun j => (((measurable_snd.comp measurable_snd)
      (measurableSet_singleton j))).inter
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)) (mA j))
  have hP : ∀ᵐ z ∂ρ', (z.1,z.2.1) ∈ Areq z.2.2 :=
    (ae_map_iff mg.aemeasurable hMeas).2 hReq
  obtain ⟨q,mq,hq,hFine⟩ :=
    purify_request_on_fair_chart ρ' Areq mA (by rw [hfst]; exact hproj) hP
  rw [hfst] at hq hFine
  let T := requestLabel q
  let S₀ : W → A × ℕ := fun w => ((Y w).1,ℓ w)
  let S : Occurrence W → A × ℕ := S₀ ∘ Prod.fst
  have mS₀ : Measurable S₀ := (measurable_fst.comp hY.measurable).prodMk mℓ
  have mS : Measurable S := mS₀.comp measurable_fst
  have mT : Measurable T := measurable_requestLabel mq
  have hL : ν.map T = μ.map S := by
    have hm : Measurable (Prod.map (id : A → A) (Prod.snd : Stream × ℕ → ℕ)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    change _ = μ.map (S₀ ∘ Prod.fst)
    rw [← Measure.map_map mS₀ measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]
    change ν.map T = (ρ.map g).map (Prod.map (id : A → A) Prod.snd) at hFine
    rw [Measure.map_map hm mg] at hFine
    exact hFine
  have hSdif := independent_tape_observation_diffuse ρ mS₀
  have hTdif := diffuse_request_target η mq
  have hAc : ∀ᵐ x ∂μ, conditionalStandard (observationLaw ν T) (S x) ≪
      (fair ℕ).map (Prod.mk (Y x.1).1) := by
    have ha : ∀ᵐ a ∂ν.map T, conditionalStandard (observationLaw ν T) a ≪
        (fair ℕ).map (Prod.mk a.1) :=
      (physicalRequestCell_conditional η mq).mono fun a h => h.symm ▸ physicalRequestCell_ac q a
    rw [hL] at ha
    exact ae_of_ae_map mS.aemeasurable ha
  have hn (i : ℕ) : ∀ᵐ w ∂κ i, w.1 ≠ w.2 →
      ((conditionalStandard (observationLaw ν T) (S w.1)).prod
        (conditionalStandard (observationLaw ν T) (S w.2))) (Prod.mk w ⁻¹' Bad i) = 0 := by
    filter_upwards [ae_marginal_left (hk i).1 hAc,ae_marginal_right (hk i).2 hAc,hN i] with
      w h₁ h₂ hh hw
    exact (h₁.prod h₂) (hh hw)
  have hn₁ (i : ℕ) : ∀ᵐ x ∂κ₁ i,
      (conditionalStandard (observationLaw ν T) (S x)) (Prod.mk x ⁻¹' Bad₁ i) = 0 := by
    filter_upwards [hAc.filter_mono (hk₁ i).ae_le,hN₁ i] with x hx h'
    exact hx h'
  obtain ⟨J,hJ,hpair,hsingle⟩ :=
    common_label_pair_transfer μ ν mS mT hL hSdif hTdif κ κ₁ hk hk₁ Bad mB Bad₁ mB₁ hn hn₁
  refine ⟨J,?_ ,hpair,hsingle⟩
  filter_upwards [hJ,ae_transport_preserving J.preserving hq] with x hx hq'
  have Hβ : (J.toFun x).1 = (Y x.1).1 :=
    congrArg (Prod.fst : A × ℕ → A) hx
  have Hℓ : q (J.toFun x) = ℓ x.1 := congrArg (Prod.snd : A × ℕ → ℕ) hx
  exact ⟨Hβ,Hℓ ▸ hq'⟩


end
end InvariantsUniversality.Transport.Transfer


open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.ConditionalRead

noncomputable section
variable {A L : Type*} [MeasurableSpace A] [MeasurableSpace L] [MeasurableEq L]


def physicalReadingCell (c : A × Stream → L) (a : A × L) : Measure (A × Stream) :=
  (normCell (fair ℕ) c a).map (Prod.mk a.1)

def readingLabel (c : A × Stream → L) (z : A × Stream) : A × L :=
  (z.1,c z)

omit [MeasurableEq L] in
lemma measurable_readingLabel {c : A × Stream → L} (hc : Measurable c) :
    Measurable (readingLabel c) := measurable_fst.prodMk hc

lemma measurable_physicalReadingCell {c : A × Stream → L} (hc : Measurable c) :
    Measurable (physicalReadingCell c) := by
  let κ : Kernel (A × L) Stream := ⟨normCell (fair ℕ) c,measurable_normCell (fair ℕ) hc⟩
  let hFinite : IsMarkovKernel κ := ⟨normCell_probability (fair ℕ) c⟩
  apply Measure.measurable_measure.2
  intro B hB
  have he (a : A × L) : physicalReadingCell c a B =
    κ a (Prod.mk a ⁻¹' {p : (A × L) × Stream | (p.1.1,p.2) ∈ B}) :=
    Measure.map_apply measurable_prodMk_left hB
  simp_rw [he]
  apply Kernel.measurable_kernel_prodMk_left (κ := κ)
  exact ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hB

omit [MeasurableSpace L] [MeasurableEq L] in
instance physicalReadingCell_probability (c : A × Stream → L) (a : A × L) :
    IsProbabilityMeasure (physicalReadingCell c a) := by
  have hc : IsProbabilityMeasure (normCell (fair ℕ) c a) := normCell_probability _ _ _
  exact ⟨by rw [physicalReadingCell,Measure.map_apply measurable_prodMk_left MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

omit [MeasurableSpace L] [MeasurableEq L] in
lemma physicalReadingCell_ac (c : A × Stream → L) (a : A × L) :
    physicalReadingCell c a ≪ (fair ℕ).map (Prod.mk a.1) :=
  (normCell_absolutelyContinuous (fair ℕ) c a).map measurable_prodMk_left

omit [MeasurableSpace L] [MeasurableEq L] in
lemma physicalReadingCell_diffuse [MeasurableSingletonClass A] (c : A × Stream → L) (a : A × L) :
    NullSingletonClass (physicalReadingCell c a) := by
  constructor
  intro z
  have h : Prod.mk a.1 ⁻¹' {z} ⊆ {z.2} := fun _ hx => congrArg Prod.snd hx
  rw [physicalReadingCell,Measure.map_apply measurable_prodMk_left (measurableSet_singleton z)]
  apply measure_mono_null h
  exact (normCell_atomless (fair ℕ) c a).measure_singleton _


theorem physicalReadingCell_conditional (η : Measure A) [IsFiniteMeasure η]
    [StandardBorelSpace A] [Nonempty A]
    {c : A × Stream → L} (hc : Measurable c)
    (hcount : ∀ a : A, (Set.range (fun t : Stream => c (a,t))).Countable) :
    ∀ᵐ a ∂(η.prod (fair ℕ)).map (readingLabel c),
      conditionalStandard (observationLaw (η.prod (fair ℕ)) (readingLabel c)) a =
        physicalReadingCell c a := by
  let μ := η.prod (fair ℕ)
  let lab := readingLabel c
  let ρ := observationLaw μ lab
  let B := physicalReadingCell c
  have mL := measurable_readingLabel hc
  have hF : ρ.fst = μ.map lab := observationLaw_fst μ mL
  have hh : ∀ᵐ a ∂ρ.fst, conditionalStandard ρ a = B a := by
    apply conditionalStandard_eq_of_rect ρ (measurable_physicalReadingCell hc)
    intro S T hS hT
    let K : A × L → ℝ≥0∞ := fun p => B p T
    have mk : Measurable K := (Measure.measurable_coe hT).comp (measurable_physicalReadingCell hc)
    change (∫⁻ p in S, K p ∂ρ.fst) = ρ (S ×ˢ T)
    rw [hF, ← lintegral_indicator hS, lintegral_map (mk.indicator hS) mL,
      lintegral_prod (fun z => S.indicator K (lab z)) ((mk.indicator hS).comp mL).aemeasurable]
    have mJ : Measurable (fun z => (lab z,z)) := mL.prodMk measurable_id
    change _ = (μ.map (fun z => (lab z,z))) (S ×ˢ T)
    rw [Measure.map_apply mJ (hS.prod hT)]
    have mT' : MeasurableSet ((fun z => (lab z,z)) ⁻¹' (S ×ˢ T)) := mJ (hS.prod hT)
    change _ = (η.prod (fair ℕ)) _
    rw [Measure.prod_apply mT']
    apply lintegral_congr
    intro a
    let S' := Prod.mk a ⁻¹' S
    let T' := Prod.mk a ⁻¹' T
    have mS' : MeasurableSet S' := hS.preimage measurable_prodMk_left
    have mT'' : MeasurableSet T' := hT.preimage measurable_prodMk_left
    have hC : MeasurableSet {u | c (a,u) ∈ S'} :=
      mS'.preimage (hc.comp measurable_prodMk_left)
    have hf : (fun u => S.indicator K (lab (a,u))) =
      {u | c (a,u) ∈ S'}.indicator (fun u => normCell (fair ℕ) c (a,c (a,u)) T') := by
      funext u
      have he : K (lab (a,u)) = normCell (fair ℕ) c (a,c (a,u)) T' :=
        Measure.map_apply measurable_prodMk_left hT
      classical
      by_cases hs : lab (a,u) ∈ S
      · have hs' : u ∈ {u | c (a,u) ∈ S'} := hs
        rwa [indicator_of_mem hs,indicator_of_mem hs']
      · have hs' : u ∉ {u | c (a,u) ∈ S'} := hs
        rw [indicator_of_notMem hs,indicator_of_notMem hs']
    rw [hf,lintegral_indicator hC,normCell_fiber_integral (fair ℕ) hc a (hcount a) mT'']
    rfl
  rwa [hF] at hh


end
end InvariantsUniversality.Transport.Transfer


open MeasureTheory Set Filter
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.ConditionalRead


theorem transfer_with_countable_fiber_reading {A L W : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace L] [StandardBorelSpace L] [MeasurableEq L] [Nonempty L]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (η : Measure A) [IsFiniteMeasure η] (ρ : Measure W) [IsFiniteMeasure ρ]
    {Y : W → A × Stream} (hY : MeasurePreserving Y ρ (η.prod (fair ℕ)))
    {c : A × Stream → L} (mc : Measurable c)
    (hcount : ∀ a : A, (Set.range (fun t : Stream => c (a,t))).Countable)
    {ℓ : W → ℕ} (mℓ : Measurable ℓ)
    (Areq : ℕ → Set (A × Stream)) (mA : ∀ i, MeasurableSet (Areq i))
    (hReq : ∀ᵐ w ∂ρ, Y w ∈ Areq (ℓ w))
    (κ : ℕ → Measure ((W × Stream) × (W × Stream))) [∀ i, SFinite (κ i)]
    (κ₁ : ℕ → Measure (W × Stream)) [∀ i, SFinite (κ₁ i)]
    (hk : ∀ i, (κ i).fst ≪ ρ.prod (fair ℕ) ∧ (κ i).snd ≪ ρ.prod (fair ℕ))
    (hk₁ : ∀ i, κ₁ i ≪ ρ.prod (fair ℕ))
    (Bad : ℕ → Set (((W × Stream) × (W × Stream)) × ((A × Stream) × (A × Stream))))
    (mB : ∀ i, MeasurableSet (Bad i))
    (Bad₁ : ℕ → Set ((W × Stream) × (A × Stream))) (mB₁ : ∀ i, MeasurableSet (Bad₁ i))
    (hN : ∀ i, ∀ᵐ w ∂κ i, w.1 ≠ w.2 →
      ((physicalReadingCell c (readingLabel c (Y w.1.1))).prod
        (physicalReadingCell c (readingLabel c (Y w.2.1)))) (Prod.mk w ⁻¹' Bad i) = 0)
    (hN₁ : ∀ i, ∀ᵐ x ∂κ₁ i,
      (physicalReadingCell c (readingLabel c (Y x.1))) (Prod.mk x ⁻¹' Bad₁ i) = 0) :
    ∃ J : TransferIso (ρ.prod (fair ℕ)) (η.prod (fair ℕ)),
      (∀ᵐ x ∂ρ.prod (fair ℕ),
        readingLabel c (J.toFun x) = readingLabel c (Y x.1) ∧ J.toFun x ∈ Areq (ℓ x.1)) ∧
      (∀ i, ∀ᵐ w ∂κ i, w.1 ≠ w.2 → (w,(J.toFun w.1,J.toFun w.2)) ∉ Bad i) ∧
      (∀ i, ∀ᵐ x ∂κ₁ i, (x,J.toFun x) ∉ Bad₁ i) := by
  let ν := η.prod (fair ℕ)
  let S := readingLabel c
  let η' := ν.map S
  have mS := measurable_readingLabel mc
  have hCell := physicalReadingCell_conditional η mc hcount
  have hSelf : ∀ᵐ p ∂η', NullSingletonClass (conditionalStandard (observationLaw ν S) p) :=
    hCell.mono fun a ha => ha.symm ▸ physicalReadingCell_diffuse c a
  obtain ⟨v,Q,dRead,dWrite,dLeft,dRight⟩ := exists_observation_fair_chart ν mS hSelf
  let Read (w : A × Stream) := (S w,v w)
  let Old : W → (A × L) × Stream := Read ∘ Y
  let dIso : TransferIso (η'.prod (fair ℕ)) ν := ⟨Q,Read,dWrite,dRead,dRight,dLeft⟩
  have mark : ∀ᵐ p ∂η'.prod (fair ℕ), S (Q p) = p.1 :=
    dRight.mono fun p hp => congrArg (Prod.fst : (A × L) × Stream → A × L) hp
  have hWriter := conditionalStandard_writer ν S mS dWrite mark
  have hWriter' : ∀ᵐ a ∂η', (fair ℕ).map (fun t => Q (a,t)) = physicalReadingCell c a := by
    filter_upwards [hCell,hWriter] with a ha hb
    exact hb.symm.trans ha
  have hReadOld : MeasurePreserving (S ∘ Y ∘ Prod.fst) (ρ.prod (fair ℕ)) η' := by
    have mπ : MeasurePreserving (Prod.fst : W × Stream → W) (ρ.prod (fair ℕ)) ρ := by
      refine ⟨measurable_fst,?_⟩
      rw [Measure.map_fst_prod,measure_univ,one_smul]
    exact (MeasurePreserving.comp ⟨mS,rfl⟩ hY).comp mπ
  have hCoarse : ∀ᵐ x ∂ρ.prod (fair ℕ),
      (fair ℕ).map (fun t => Q ((Old x.1).1,t)) = physicalReadingCell c (S (Y x.1)) :=
    ae_transport_preserving hReadOld hWriter'
  let Areq' (i : ℕ) : Set ((A × L) × Stream) := Q ⁻¹' Areq i
  have hReq' : ∀ᵐ w ∂ρ, Old w ∈ Areq' (ℓ w) := by
    filter_upwards [hReq,ae_transport_preserving hY dLeft] with w h1 h2
    change Q (Read (Y w)) ∈ Areq (ℓ w)
    rwa [h2]
  let H (z : ((W × Stream) × (W × Stream)) × (((A × L) × Stream) × ((A × L) × Stream))) :=
    (z.1,(Q z.2.1,Q z.2.2))
  let H₁ (z : (W × Stream) × ((A × L) × Stream)) := (z.1,Q z.2)
  have mH : Measurable H :=
    measurable_fst.prodMk ((dWrite.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
      (dWrite.measurable.comp (measurable_snd.comp measurable_snd)))
  have mH₁ : Measurable H₁ := measurable_fst.prodMk (dWrite.measurable.comp measurable_snd)
  let B' (i : ℕ) := H ⁻¹' Bad i
  let B₁' (i : ℕ) := H₁ ⁻¹' Bad₁ i
  have hn (i : ℕ) : ∀ᵐ w ∂κ i, w.1 ≠ w.2 →
      ((fair ℕ).map (Prod.mk (Old w.1.1).1)).prod ((fair ℕ).map (Prod.mk (Old w.2.1).1))
        (Prod.mk w ⁻¹' B' i) = 0 := by
    filter_upwards [ae_marginal_left (hk i).1 hCoarse,ae_marginal_right (hk i).2 hCoarse,
      hN i] with w hL hR hphys hne
    have hB : MeasurableSet (Prod.mk w ⁻¹' Bad i) := (mB i).preimage measurable_prodMk_left
    let G₁ : Stream → (A × L) × Stream := Prod.mk (Old w.1.1).1
    let G₂ : Stream → (A × L) × Stream := Prod.mk (Old w.2.1).1
    have eB : Prod.mk w ⁻¹' B' i =
        (Prod.map Q Q) ⁻¹' (Prod.mk w ⁻¹' Bad i) := rfl
    have mG : Measurable (Prod.map Q Q) :=
      (dWrite.measurable.comp measurable_fst).prodMk (dWrite.measurable.comp measurable_snd)
    change ((fair ℕ).map G₁).prod ((fair ℕ).map G₂) (Prod.mk w ⁻¹' B' i) = 0
    rw [eB,← Measure.map_apply mG hB,← Measure.map_prod_map _ _ dWrite.measurable dWrite.measurable,
      Measure.map_map dWrite.measurable measurable_prodMk_left,
      Measure.map_map dWrite.measurable measurable_prodMk_left]
    exact (congrArg (fun m : Measure (A × Stream) => m.prod ((fair ℕ).map (Q ∘ G₂))
        (Prod.mk w ⁻¹' Bad i)) hL).trans
      ((congrArg (fun m : Measure (A × Stream) => (physicalReadingCell c (S (Y w.1.1))).prod m
        (Prod.mk w ⁻¹' Bad i)) hR).trans (hphys hne))
  have hn₁ (i : ℕ) : ∀ᵐ x ∂κ₁ i,
      ((fair ℕ).map (Prod.mk (Old x.1).1)) (Prod.mk x ⁻¹' B₁' i) = 0 := by
    filter_upwards [hCoarse.filter_mono (hk₁ i).ae_le,hN₁ i] with x hC hP
    have eB : Prod.mk x ⁻¹' B₁' i = Q ⁻¹' (Prod.mk x ⁻¹' Bad₁ i) := rfl
    rw [eB,← Measure.map_apply dWrite.measurable ((mB₁ i).preimage measurable_prodMk_left),
      Measure.map_map dWrite.measurable measurable_prodMk_left]
    exact (congrArg (fun u : Measure (A × Stream) => u (Prod.mk x ⁻¹' Bad₁ i)) hC).trans hP
  obtain ⟨J,hJ,hJ₂,hJ₁⟩ := transfer_on_supplied_fair_chart η' ρ (dRead.comp hY)
    mℓ Areq' (fun i => (mA i).preimage dWrite.measurable) hReq' κ κ₁ hk hk₁
    B' (fun i => (mB i).preimage mH) B₁' (fun i => (mB₁ i).preimage mH₁) hn hn₁
  refine ⟨J.trans dIso,?_ ,hJ₂,hJ₁⟩
  filter_upwards [hJ,ae_transport_preserving J.preserving mark] with x hx hh
  exact ⟨hh.trans hx.1,hx.2⟩


end InvariantsUniversality.Transport.Transfer


open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer


abbrev TypedVisibleRecord (I J : Type*) := ℕ × ((I × J) → Finset ℕ → ℝ≥0∞)

noncomputable def typedVisibleRecord {A X I J : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X]
    (c : A × Stream → ℕ) (read : A × Stream → X) (p : I → X → X) (E : J → Set (X × X))
    (w : A × Stream) : TypedVisibleRecord I J :=
  (c w,fun ij => visibleCode (visibleClass (E ij.2)
    ((fair ℕ).map (fun t => p ij.1 (read (w.1,t)))) (p ij.1 (read w))))

theorem typedVisibleRecord_measurable {A X I J : Type*} [MeasurableSpace A] [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X]
    {c : A × Stream → ℕ} (mc : Measurable c) {read : A × Stream → X} (mr : Measurable read)
    {p : I → X → X} (mp : ∀ i, Measurable (p i)) {E : J → Set (X × X)}
    (mE : ∀ j, MeasurableSet (E j)) : Measurable (typedVisibleRecord c read p E) := by
  refine mc.prodMk (measurable_pi_iff.2 fun ij => ?_)
  have h : Measurable (fun (w : A × Stream) => (w.1,p ij.1 (read w))) :=
    measurable_fst.prodMk ((mp ij.1).comp mr)
  exact visibleCode_measurable.comp
    ((measurable_visibleClass_chart (fair ℕ) ((mp ij.1).comp mr) (mE ij.2)).comp h)

theorem typedVisibleRecord_countable_fiber {A X I J : Type*} [Finite I] [Finite J]
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    (c : A × Stream → ℕ) (read : A × Stream → X) (p : I → X → X)
    (E : J → Set (X × X)) (mE : ∀ j, MeasurableSet (E j))
    (hE : ∀ j, Equivalence (fun x y => (x,y) ∈ E j)) (a : A) :
    (Set.range (fun u => typedVisibleRecord c read p E (a,u))).Countable := by
  let M (i : I) : Measure X := (fair ℕ).map (fun t => p i (read (a,t)))
  let V (ij : I × J) := visibleCode '' Set.range (visibleClass (E ij.2) (M ij.1))
  have hV (ij : I × J) : (V ij).Countable :=
    (visibleClass_countable (mE ij.2) (hE ij.2) (M ij.1)).image visibleCode
  apply ((Set.to_countable (univ : Set ℕ)).prod (Set.countable_pi hV)).mono
  rintro _ ⟨u,rfl⟩
  refine ⟨mem_univ _,fun ij => ?_⟩
  exact ⟨_,⟨p ij.1 (read (a,u)),rfl⟩,rfl⟩

theorem typedVisibleRecord_retains_one {A X I J : Type*}
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    {c : A × Stream → ℕ} {read : A × Stream → X} {p : I → X → X} {E : J → Set (X × X)}
    {a : A} {u v : Stream}
    (h : typedVisibleRecord c read p E (a,u) = typedVisibleRecord c read p E (a,v)) :
    c (a,u) = c (a,v) ∧ ∀ i j,
      visibleClass (E j) ((fair ℕ).map (fun t => p i (read (a,t)))) (p i (read (a,u))) =
      visibleClass (E j) ((fair ℕ).map (fun t => p i (read (a,t)))) (p i (read (a,v))) := by
  refine ⟨congrArg Prod.fst h,fun i j => ?_⟩
  have hCode := congrFun (congrArg Prod.snd h) (i,j)
  let hfin : IsFiniteMeasure (visibleClass (E j) ((fair ℕ).map (fun t => p i (read (a,t))))
      (p i (read (a,u)))) := by unfold visibleClass; infer_instance
  exact visibleCode_detects_finiteMeasure hCode


end InvariantsUniversality.Transport.Transfer


open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer

theorem physicalReadingCell_supports_actual_record {A L : Type*}
    [MeasurableSpace A] [MeasurableSpace L] [MeasurableEq L] [MeasurableSingletonClass L]
    (η : Measure A) {c : A × Stream → L} (mc : Measurable c)
    (hcount : ∀ a : A, (Set.range (fun t : Stream => c (a,t))).Countable) :
    ∀ᵐ z ∂η.prod (fair ℕ), ∀ᵐ u ∂normCell (fair ℕ) c (readingLabel c z),
      c (z.1,u) = c z := by
  filter_upwards [countable_cell_fiberwise_good η (fair ℕ) mc hcount] with z hz
  exact ae_iff.2 (normCell_supported (fair ℕ) mc (readingLabel c z) hz.ne')

theorem visibleCoordinate_of_refined_physicalReadingCell {A X I J : Type*}
    [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    [Finite I] [Finite J]
    (η : Measure A) {c : A × Stream → ℕ} (mc : Measurable c)
    {read : A × Stream → X} (mr : Measurable read)
    {p : I → X → X} (mp : ∀ i, Measurable (p i)) {E : J → Set (X × X)}
    (mE : ∀ j, MeasurableSet (E j)) (hE : ∀ j, Equivalence (fun x y => (x,y) ∈ E j)) :
    ∀ᵐ z ∂η.prod (fair ℕ), ∀ i j,
      ∀ᵐ v ∂(physicalReadingCell (typedVisibleRecord c read p E)
        (readingLabel (typedVisibleRecord c read p E) z)).map (p i ∘ read),
      visibleClass (E j) ((fair ℕ).map (fun t => p i (read (z.1,t)))) v =
      visibleClass (E j) ((fair ℕ).map (fun t => p i (read (z.1,t)))) (p i (read z)) := by
  let t := typedVisibleRecord c read p E
  have ht : Measurable t := typedVisibleRecord_measurable mc mr mp mE
  have hc (a : A) : (Set.range (fun u => t (a,u))).Countable :=
    typedVisibleRecord_countable_fiber c read p E mE hE a
  filter_upwards [physicalReadingCell_supports_actual_record η ht hc] with z hz
  intro i j
  have mQ : Measurable (p i ∘ read) := (mp i).comp mr
  have mE' : Measurable (visibleClass (E j) ((fair ℕ).map (fun t => p i (read (z.1,t))))) :=
    (measurable_visibleClass_chart (fair ℕ) ((mp i).comp mr) (mE j)).comp
      measurable_prodMk_left
  let D := visibleClass (E j) ((fair ℕ).map (fun t => p i (read (z.1,t))))
  have hmeas : MeasurableSet {v | D v = D (p i (read z))} := by
    have hh := (measurableSet_eq_fun (visibleCode_measurable.comp mE') measurable_const :
      MeasurableSet {v | visibleCode (D v) = visibleCode (D (p i (read z)))})
    convert hh using 1
    ext v
    change (D v = D (p i (read z))) ↔ (visibleCode (D v) = visibleCode (D (p i (read z))))
    let hFin : IsFiniteMeasure (D v) := by unfold D visibleClass; infer_instance
    exact ⟨congrArg visibleCode,visibleCode_detects_finiteMeasure⟩
  apply (ae_map_iff mQ.aemeasurable hmeas).2
  have mQ₀ : Measurable (Prod.mk z.1 : Stream → A × Stream) := measurable_prodMk_left
  have hh : ∀ᵐ u ∂normCell (fair ℕ) t (readingLabel t z),
      visibleClass (E j) ((fair ℕ).map (fun t => p i (read (z.1,t)))) (p i (read (z.1,u))) =
      visibleClass (E j) ((fair ℕ).map (fun t => p i (read (z.1,t)))) (p i (read z)) := by
    refine hz.mono fun u hu => ?_
    exact (typedVisibleRecord_retains_one (u := u) (v := z.2) hu).2 i j
  exact (ae_map_iff mQ₀.aemeasurable (hmeas.preimage mQ)).2 hh


end InvariantsUniversality.Transport.Transfer


open MeasureTheory Set Filter
open scoped ENNReal
namespace InvariantsUniversality.Transport.Transfer


theorem retained_visible_record_avoids_fixed {X : Type*} [MeasurableSpace X]
    {E : Set (X × X)} (mE : MeasurableSet E) (hE : Equivalence (fun x y => (x,y) ∈ E))
    {μ κ : Measure X} (ha : κ ≪ μ) {x y : X} (hxy : (x,y) ∉ E)
    (hRecord : ∀ᵐ w ∂κ, visibleClass E μ w = visibleClass E μ x) :
    κ (classSet E y) = 0 := by
  by_cases hx : visibleClass E μ x = 0
  · exact zero_visibleClass_annihilates hE ha
      (ae_iff.1 (hRecord.mono fun _ h => h.trans hx)) y
  · apply measure_mono_null ?_ (ae_iff.1 hRecord)
    intro w hw hs
    have hrel := rel_of_visibleClass_eq_nonzero mE hE hs.symm hx
    exact hxy (hE.trans hrel (hE.symm hw))


theorem retained_visible_records_avoid_pair {X : Type*} [MeasurableSpace X]
    {E : Set (X × X)} (mE : MeasurableSet E) (hE : Equivalence (fun x y => (x,y) ∈ E))
    {μ₁ μ₂ κ₁ κ₂ : Measure X} [SFinite κ₁] [SFinite κ₂]
    (ha₁ : κ₁ ≪ μ₁) (ha₂ : κ₂ ≪ μ₂) {x y : X} (hxy : (x,y) ∉ E)
    (h₁ : ∀ᵐ w ∂κ₁, visibleClass E μ₁ w = visibleClass E μ₁ x)
    (h₂ : ∀ᵐ w ∂κ₂, visibleClass E μ₂ w = visibleClass E μ₂ y) :
    (κ₁.prod κ₂) E = 0 := by
  rw [Measure.prod_apply mE]
  calc
    _ = ∫⁻ _ : X, (0 : ℝ≥0∞) ∂κ₁ := by
      apply lintegral_congr_ae
      have hnull := retained_visible_record_avoids_fixed mE hE ha₁ hxy h₁
      have hn : ∀ᵐ a ∂κ₁, a ∉ classSet E y := by
        apply ae_iff.2
        have he : {a | ¬ a ∉ classSet E y} = classSet E y := by ext a; simp
        rwa [he]
      filter_upwards [hn] with a ha
      have hya : (y,a) ∉ E := ha
      exact retained_visible_record_avoids_fixed mE hE ha₂ hya h₂
    _ = 0 := lintegral_zero


end InvariantsUniversality.Transport.Transfer


open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer

theorem physicalReadingCell_coordinate_ac {A L X : Type*}
    [MeasurableSpace A] [MeasurableSpace L] [MeasurableEq L] [MeasurableSpace X]
    (c : A × Stream → L) (z : A × Stream) {g : A × Stream → X} (mg : Measurable g) :
    (physicalReadingCell c (readingLabel c z)).map g ≪
      (fair ℕ).map (fun t => g (z.1,t)) := by
  have h := (physicalReadingCell_ac c (readingLabel c z)).map mg
  rwa [Measure.map_map mg measurable_prodMk_left] at h

theorem physicalReadingCell_pair_test {A X : Type*}
    [MeasurableSpace A] [MeasurableSpace X]
    {E : Set (X × X)} (mE : MeasurableSet E) (hE : Equivalence (fun x y => (x,y) ∈ E))
    {L : Type*} [MeasurableSpace L] [MeasurableEq L]
    (c : A × Stream → L) {g h : A × Stream → X} (mg : Measurable g) (mh : Measurable h)
    {z w : A × Stream}
    (hz : ∀ᵐ v ∂(physicalReadingCell c (readingLabel c z)).map g,
      visibleClass E ((fair ℕ).map (fun t => g (z.1,t))) v =
      visibleClass E ((fair ℕ).map (fun t => g (z.1,t))) (g z))
    (hw : ∀ᵐ v ∂(physicalReadingCell c (readingLabel c w)).map h,
      visibleClass E ((fair ℕ).map (fun t => h (w.1,t))) v =
      visibleClass E ((fair ℕ).map (fun t => h (w.1,t))) (h w))
    (hne : (g z,h w) ∉ E) :
    ((physicalReadingCell c (readingLabel c z)).prod
      (physicalReadingCell c (readingLabel c w))) ((Prod.map g h) ⁻¹' E) = 0 := by
  have mG : Measurable (Prod.map g h) :=
    (mg.comp measurable_fst).prodMk (mh.comp measurable_snd)
  rw [← Measure.map_apply mG mE,← Measure.map_prod_map _ _ mg mh]
  exact retained_visible_records_avoid_pair mE hE
    (physicalReadingCell_coordinate_ac c z mg) (physicalReadingCell_coordinate_ac c w mh)
    hne hz hw

theorem physicalReadingCell_single_test {A X : Type*}
    [MeasurableSpace A] [MeasurableSpace X]
    {E : Set (X × X)} (mE : MeasurableSet E) (hE : Equivalence (fun x y => (x,y) ∈ E))
    {L : Type*} [MeasurableSpace L] [MeasurableEq L]
    (c : A × Stream → L) {g : A × Stream → X} (mg : Measurable g) {z : A × Stream}
    (hz : ∀ᵐ v ∂(physicalReadingCell c (readingLabel c z)).map g,
      visibleClass E ((fair ℕ).map (fun t => g (z.1,t))) v =
      visibleClass E ((fair ℕ).map (fun t => g (z.1,t))) (g z)) {y : X} (hne : (g z,y) ∉ E) :
    physicalReadingCell c (readingLabel c z) (g ⁻¹' classSet E y) = 0 := by
  rw [← Measure.map_apply mg (measurable_classSet mE y)]
  exact retained_visible_record_avoids_fixed mE hE (physicalReadingCell_coordinate_ac c z mg) hne hz


end InvariantsUniversality.Transport.Transfer


open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer


theorem transfer_preserving_visible_inequivalences {A X I K W : Type*}
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X]
    [Finite I] [Finite K]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (η : Measure A) [IsFiniteMeasure η] (ρ : Measure W) [IsFiniteMeasure ρ]
    {Y : W → A × Stream} (hY : MeasurePreserving Y ρ (η.prod (fair ℕ)))
    {c : A × Stream → ℕ} (mc : Measurable c)
    {read : A × Stream → X} (mr : Measurable read)
    {p : I → X → X} (mp : ∀ i, Measurable (p i))
    {E : K → Set (X × X)} (mE : ∀ j, MeasurableSet (E j))
    (hE : ∀ j, Equivalence (fun x y => (x,y) ∈ E j))
    {ℓ : W → ℕ} (mℓ : Measurable ℓ)
    (Areq : ℕ → Set (A × Stream)) (mA : ∀ i, MeasurableSet (Areq i))
    (hReq : ∀ᵐ w ∂ρ, Y w ∈ Areq (ℓ w))
    (κ : ℕ → Measure ((W × Stream) × (W × Stream))) [∀ i, SFinite (κ i)]
    (κ₁ : ℕ → Measure (W × Stream)) [∀ i, SFinite (κ₁ i)]
    (hk : ∀ i, (κ i).fst ≪ ρ.prod (fair ℕ) ∧ (κ i).snd ≪ ρ.prod (fair ℕ))
    (hk₁ : ∀ i, κ₁ i ≪ ρ.prod (fair ℕ))
    (i₀ i₁ iSingle : ℕ → I) (e eSingle : ℕ → K)
    (fixed : ℕ → W × Stream → X) (mFix : ∀ n, Measurable (fixed n))
    (O : ℕ → Set ((A × Stream) × (A × Stream))) (mO : ∀ n, MeasurableSet (O n))
    (hO : ∀ n a b, (((fair ℕ).map (Prod.mk a)).prod ((fair ℕ).map (Prod.mk b))) (O n) = 0) :
    ∃ J : TransferIso (ρ.prod (fair ℕ)) (η.prod (fair ℕ)),
      (∀ᵐ x ∂ρ.prod (fair ℕ), (J.toFun x).1 = (Y x.1).1 ∧
        c (J.toFun x) = c (Y x.1) ∧ J.toFun x ∈ Areq (ℓ x.1)) ∧
      (∀ n, ∀ᵐ w ∂κ n, w.1 ≠ w.2 →
        ((p (i₀ n) (read (Y w.1.1)),p (i₁ n) (read (Y w.2.1))) ∉ E (e n) →
          (p (i₀ n) (read (J.toFun w.1)),p (i₁ n) (read (J.toFun w.2))) ∉ E (e n)) ∧
        (J.toFun w.1,J.toFun w.2) ∉ O n) ∧
      (∀ n, ∀ᵐ x ∂κ₁ n, (p (iSingle n) (read (Y x.1)),fixed n x) ∉ E (eSingle n) →
        (p (iSingle n) (read (J.toFun x)),fixed n x) ∉ E (eSingle n)) := by
  let F := typedVisibleRecord c read p E
  have mF : Measurable F := typedVisibleRecord_measurable mc mr mp mE
  have hF (a : A) : (Set.range (fun u => F (a,u))).Countable :=
    typedVisibleRecord_countable_fiber c read p E mE hE a
  let V (i : I) := p i ∘ read
  have mV (i : I) : Measurable (V i) := (mp i).comp mr
  let U := W × Stream
  let Z := A × Stream
  let Old : U → Z := Y ∘ Prod.fst
  have hOld : MeasurePreserving Old (ρ.prod (fair ℕ)) (η.prod (fair ℕ)) := by
    apply hY.comp
    exact ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have hS := ae_transport_preserving hOld
    (visibleCoordinate_of_refined_physicalReadingCell η mc mr mp mE hE)
  let B (n : ℕ) : Set ((U × U) × (Z × Z)) := {w |
    ((V (i₀ n) (Old w.1.1),V (i₁ n) (Old w.1.2)) ∉ E (e n) ∧
      (V (i₀ n) w.2.1,V (i₁ n) w.2.2) ∈ E (e n)) ∨ w.2 ∈ O n}
  let B₁ (n : ℕ) : Set (U × Z) := {w |
    (V (iSingle n) (Old w.1),fixed n w.1) ∉ E (eSingle n) ∧
      (V (iSingle n) w.2,fixed n w.1) ∈ E (eSingle n)}
  have mB (n : ℕ) : MeasurableSet (B n) := by
    apply MeasurableSet.union _ ((mO n).preimage measurable_snd)
    apply MeasurableSet.inter
    · exact ((mE (e n)).preimage
        (((mV _).comp (hOld.measurable.comp (measurable_fst.comp measurable_fst))).prodMk
          ((mV _).comp (hOld.measurable.comp (measurable_snd.comp measurable_fst))))).compl
    · exact (mE (e n)).preimage
        (((mV _).comp (measurable_fst.comp measurable_snd)).prodMk
          ((mV _).comp (measurable_snd.comp measurable_snd)))
  have mB₁ (n : ℕ) : MeasurableSet (B₁ n) := by
    have mT : Measurable (fun w : U × Z => fixed n w.1) := (mFix n).comp measurable_fst
    exact (((mE (eSingle n)).preimage
      (((mV _).comp (hOld.measurable.comp measurable_fst)).prodMk mT)).compl).inter
        ((mE (eSingle n)).preimage (((mV _).comp measurable_snd).prodMk mT))
  let C (z : Z) := physicalReadingCell F (readingLabel F z)
  have hN (n : ℕ) : ∀ᵐ w ∂κ n, w.1 ≠ w.2 →
      ((C (Old w.1)).prod (C (Old w.2))) (Prod.mk w ⁻¹' B n) = 0 := by
    filter_upwards [ae_marginal_left (hk n).1 hS,ae_marginal_right (hk n).2 hS] with w hl hr _
    have hOther : ((C (Old w.1)).prod (C (Old w.2))) (O n) = 0 :=
      ((physicalReadingCell_ac F (readingLabel F (Old w.1))).prod
        (physicalReadingCell_ac F (readingLabel F (Old w.2)))) (hO n _ _)
    by_cases hOld : (V (i₀ n) (Old w.1),V (i₁ n) (Old w.2)) ∈ E (e n)
    · have he : Prod.mk w ⁻¹' B n = O n := by
        ext z
        change (((V (i₀ n) (Old w.1),V (i₁ n) (Old w.2)) ∉ E (e n) ∧
          (V (i₀ n) z.1,V (i₁ n) z.2) ∈ E (e n)) ∨ z ∈ O n) ↔ z ∈ O n
        exact or_iff_right (fun h => h.1 hOld)
      rwa [he]
    · have hNew := physicalReadingCell_pair_test (mE (e n)) (hE (e n)) F
        (mV (i₀ n)) (mV (i₁ n)) (hl (i₀ n) (e n)) (hr (i₁ n) (e n)) hOld
      refine measure_mono_null ?_ (measure_union_null hNew hOther)
      intro z hz
      exact hz.elim (fun h => Or.inl h.2) Or.inr
  have hN₁ (n : ℕ) : ∀ᵐ x ∂κ₁ n, C (Old x) (Prod.mk x ⁻¹' B₁ n) = 0 := by
    filter_upwards [hS.filter_mono (hk₁ n).ae_le] with x hx
    by_cases hOld : (V (iSingle n) (Old x),fixed n x) ∈ E (eSingle n)
    · have he : Prod.mk x ⁻¹' B₁ n = (∅ : Set Z) := by
        ext z
        exact ⟨fun hz => (hz.1 hOld).elim,fun hz => hz.elim⟩
      rw [he,measure_empty]
    · have hs : Prod.mk x ⁻¹' B₁ n ⊆ V (iSingle n) ⁻¹' classSet (E (eSingle n)) (fixed n x) :=
        fun _ hz => (hE (eSingle n)).symm hz.2
      exact measure_mono_null hs
        (physicalReadingCell_single_test (mE (eSingle n)) (hE (eSingle n)) F
          (mV (iSingle n)) (hx (iSingle n) (eSingle n)) hOld)
  obtain ⟨J,hJ,hPair,hSingle⟩ := transfer_with_countable_fiber_reading η ρ hY mF hF
    mℓ Areq mA hReq κ κ₁ hk hk₁ B mB B₁ mB₁ hN hN₁
  refine ⟨J,hJ.mono ?_,fun n => (hPair n).mono ?_,fun n => (hSingle n).mono ?_⟩
  · intro x hx
    exact ⟨congrArg (Prod.fst : A × TypedVisibleRecord I K → A) hx.1,
      congrArg (fun a : A × TypedVisibleRecord I K => a.2.1) hx.1,hx.2⟩
  · intro w hw hd
    refine ⟨fun h h' => hw hd (Or.inl ⟨h,h'⟩),fun h => hw hd (Or.inr h)⟩
  · intro x hx h h'
    exact hx ⟨h,h'⟩


end InvariantsUniversality.Transport.Transfer


namespace InvariantsUniversality.Transport.Transfer

variable {I P W : Type*} [MeasurableSpace P] [MeasurableSpace W]
variable (n : I → ℕ) (κ : I → Measure P) (O : ∀ i, Fin (n i+1) → P → W)

def typedInput (i : I) (j : Fin (n i+1)) (p : P × Stream) : W × Stream :=
  (O i j p.1,p.2)

noncomputable def typedPairLaw (i : I) (j : Fin (n i)) : Measure ((W × Stream) × (W × Stream)) :=
  ((κ i).prod (fair ℕ)).map
    (fun p => (typedInput n O i j.castSucc p,typedInput n O i j.succ p))

noncomputable def typedLastInputLaw (i : I) : Measure (W × Stream) :=
  ((κ i).prod (fair ℕ)).map (typedInput n O i (Fin.last (n i)))

lemma measurable_typedInput (mO : ∀ i j, Measurable (O i j)) (i j) :
    Measurable (typedInput n O i j) := ((mO i j).comp measurable_fst).prodMk measurable_snd

theorem typed_test_laws_are_absolutely_continuous
    [∀ i, IsFiniteMeasure (κ i)] (ρ : Measure W) [IsFiniteMeasure ρ]
    (mO : ∀ i j, Measurable (O i j))
    (hO : ∀ i j, (κ i).map (O i j) ≤ ρ) :
    (∀ i j, (typedPairLaw n κ O i j).fst ≪ ρ.prod (fair ℕ) ∧
      (typedPairLaw n κ O i j).snd ≪ ρ.prod (fair ℕ)) ∧
    (∀ i, typedLastInputLaw n κ O i ≪ ρ.prod (fair ℕ)) := by
  have h (i j) : ((κ i).prod (fair ℕ)).map (typedInput n O i j) ≪ ρ.prod (fair ℕ) := by
    apply Measure.absolutelyContinuous_of_le
    change ((κ i).prod (fair ℕ)).map (Prod.map (O i j) (id : Stream → Stream)) ≤ _
    rw [← Measure.map_prod_map _ _ (mO i j) measurable_id,Measure.map_id]
    exact Measure.prod_mono (hO i j) le_rfl
  refine ⟨fun i j => ?_,fun i => h _ _⟩
  have mP : Measurable (fun p => (typedInput n O i j.castSucc p,typedInput n O i j.succ p)) :=
    (measurable_typedInput n O mO i j.castSucc).prodMk (measurable_typedInput n O mO i j.succ)
  constructor
  · change (((κ i).prod (fair ℕ)).map _).map Prod.fst ≪ _
    rw [Measure.map_map measurable_fst mP]
    exact h _ _
  · change (((κ i).prod (fair ℕ)).map _).map Prod.snd ≪ _
    rw [Measure.map_map measurable_snd mP]
    exact h _ _

set_option maxHeartbeats 1500000 in

theorem tested_typed_paths_have_common_borel_domain {X : Type*} [MeasurableSpace X]
    (mO : ∀ i j, Measurable (O i j))
    (dO : ∀ i (j : Fin (n i)), Disjoint (Set.range (O i j.castSucc)) (Set.range (O i j.succ)))
    {f : W × Stream → X} (mf : Measurable f) {A : Set X} (mA : MeasurableSet A)
    (Bad : ∀ i, Fin (n i) → Set (((W × Stream) × (W × Stream)) × (X × X)))
    (mBad : ∀ i j, MeasurableSet (Bad i j))
    (EndBad : I → Set ((W × Stream) × X)) (mEndBad : ∀ i, MeasurableSet (EndBad i))
    (hb : ∀ i j, ∀ᵐ w ∂typedPairLaw n κ O i j,
      w.1 ≠ w.2 → (w,(f w.1,f w.2)) ∉ Bad i j)
    (he : ∀ i, ∀ᵐ w ∂typedLastInputLaw n κ O i, (w,f w) ∉ EndBad i)
    (hs : ∀ i, ∀ᵐ p ∂(κ i).prod (fair ℕ), f (typedInput n O i 0 p) ∉ A)
    (hh : ∀ i (j : Fin (n i)), ∀ᵐ p ∂(κ i).prod (fair ℕ), f (typedInput n O i j.succ p) ∈ A) :
    ∃ Good : I → Set (P × Stream), (∀ i, MeasurableSet (Good i)) ∧
      (∀ i, ∀ᵐ p ∂(κ i).prod (fair ℕ), p ∈ Good i) ∧
      (∀ i p, p ∈ Good i → f (typedInput n O i 0 p) ∉ A) ∧
      (∀ i (j : Fin (n i)) p, p ∈ Good i → f (typedInput n O i j.succ p) ∈ A) ∧
      (∀ i (j : Fin (n i)) p, p ∈ Good i →
        ((typedInput n O i j.castSucc p,typedInput n O i j.succ p),
          (f (typedInput n O i j.castSucc p),f (typedInput n O i j.succ p))) ∉ Bad i j) ∧
      (∀ i p, p ∈ Good i →
        (typedInput n O i (Fin.last (n i)) p,f (typedInput n O i (Fin.last (n i)) p)) ∉ EndBad i) := by
  let u := typedInput n O
  let pair (i : I) (j : Fin (n i)) (p : P × Stream) := (u i j.castSucc p,u i j.succ p)
  let last (i : I) := u i (Fin.last (n i))
  let D (i : I) (j : Fin (n i)) : Set ((W × Stream) × (W × Stream)) :=
    (fun w => (w,(f w.1,f w.2))) ⁻¹' (Bad i j)ᶜ
  let E (i : I) : Set (W × Stream) := (fun w => (w,f w)) ⁻¹' (EndBad i)ᶜ
  have mpair (i j) : Measurable (pair i j) :=
    (measurable_typedInput n O mO i j.castSucc).prodMk (measurable_typedInput n O mO i j.succ)
  have mlast (i) : Measurable (last i) := measurable_typedInput n O mO _ _
  have mD (i j) : MeasurableSet (D i j) := (mBad i j).compl.preimage
    (measurable_id.prodMk ((mf.comp measurable_fst).prodMk (mf.comp measurable_snd)))
  have mE (i) : MeasurableSet (E i) := (mEndBad i).compl.preimage (measurable_id.prodMk mf)
  have hne (i j p) : (pair i j p).1 ≠ (pair i j p).2 := by
    intro eq
    have H : O i j.castSucc p.1 = O i j.succ p.1 := congrArg Prod.fst eq
    exact disjoint_left.1 (dO i j) (mem_range_self p.1) ⟨p.1,H.symm⟩
  have hStep (i j) : ∀ᵐ p ∂(κ i).prod (fair ℕ), pair i j p ∈ D i j := by
    have htest := ae_of_ae_map (mpair i j).aemeasurable (hb i j)
    exact htest.mono fun p hp => hp (hne i j p)
  have hEnd (i) : ∀ᵐ p ∂(κ i).prod (fair ℕ), last i p ∈ E i :=
    (ae_map_iff (mlast i).aemeasurable (mE i)).1 (he i)
  let Good (i : I) : Set (P × Stream) :=
    (f ∘ u i 0) ⁻¹' Aᶜ ∩
      (⋂ j : Fin (n i), (f ∘ u i j.succ) ⁻¹' A) ∩
      (⋂ j : Fin (n i), (pair i j) ⁻¹' (D i j)) ∩ (last i) ⁻¹' E i
  refine ⟨Good,fun i => ?_,fun i => ?_,fun i p h => h.1.1.1,
    fun i j p h => mem_iInter.1 h.1.1.2 j,
    fun i j p h => mem_iInter.1 h.1.2 j,fun i p h => h.2⟩
  · unfold Good
    have m0 : MeasurableSet ((f ∘ u i 0) ⁻¹' Aᶜ) :=
      mA.compl.preimage (mf.comp (measurable_typedInput n O mO i 0))
    have m1 : MeasurableSet (⋂ j : Fin (n i), (f ∘ u i j.succ) ⁻¹' A) :=
      MeasurableSet.iInter fun j => mA.preimage (mf.comp (measurable_typedInput n O mO i j.succ))
    have m2 : MeasurableSet (⋂ j : Fin (n i), pair i j ⁻¹' D i j) :=
      MeasurableSet.iInter fun j => (mD i j).preimage (mpair i j)
    have m3 : MeasurableSet (last i ⁻¹' E i) := (mE i).preimage (mlast i)
    exact ((m0.inter m1).inter m2).inter m3
  · filter_upwards [hs i,ae_all_iff.2 (hh i),ae_all_iff.2 (hStep i),hEnd i] with p h0 h1 h2 h3
    exact ⟨⟨⟨h0,mem_iInter.2 h1⟩,mem_iInter.2 h2⟩,h3⟩


end InvariantsUniversality.Transport.Transfer


open MeasureTheory Set Filter
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer


theorem finite_path_chart_transfer_physical_outputs {I K P W A X : Type*}
    [Fintype I] [Finite K] [Nonempty K]
    [MeasurableSpace P] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] [Nonempty X]
    (n : I → ℕ) (κ : I → Measure P) [∀ i, IsFiniteMeasure (κ i)]
    (ρ : Measure W) [IsFiniteMeasure ρ] (η : Measure A) [IsFiniteMeasure η]
    (O : ∀ i, Fin (n i+1) → P → W) (mO : ∀ i j, MeasurableEmbedding (O i j))
    (dO : ∀ i (j : Fin (n i)), Disjoint (Set.range (O i j.castSucc)) (Set.range (O i j.succ)))
    (hO : ∀ i j, (κ i).map (O i j) ≤ ρ)
    {Y : W → A × Stream} (hY : MeasurePreserving Y ρ (η.prod (fair ℕ)))
    {read : A × Stream → X} (mReadX : Measurable read)
    {T : X → X} (mT : Measurable T)
    (E : K → Set (X × X)) (mE : ∀ e, MeasurableSet (E e))
    (hE : ∀ e, Equivalence (fun x y => (x,y) ∈ E e))
    (lastWord : I → P → X) (mLast : ∀ i, Measurable (lastWord i))
    {c : A × Stream → ℕ} (mc : Measurable c)
    {ℓ : W → ℕ} (mℓ : Measurable ℓ)
    (Req : ℕ → Set (A × Stream)) (mReq : ∀ i, MeasurableSet (Req i))
    (hReq : ∀ᵐ w ∂ρ, Y w ∈ Req (ℓ w)) :
    ∃ J : TransferIso (ρ.prod (fair ℕ)) (η.prod (fair ℕ)),
      (∀ᵐ x ∂ρ.prod (fair ℕ), (J.toFun x).1 = (Y x.1).1 ∧
        c (J.toFun x) = c (Y x.1) ∧ J.toFun x ∈ Req (ℓ x.1)) ∧
      (∀ i (j : Fin (n i)) e, ∀ᵐ w ∂(κ i).prod (fair ℕ),
        (read (Y (O i j.castSucc w.1)),T (read (Y (O i j.succ w.1)))) ∉ E e →
        (read (J.toFun (O i j.castSucc w.1,w.2)),T (read (J.toFun (O i j.succ w.1,w.2)))) ∉ E e) ∧
      (∀ i e, ∀ᵐ w ∂(κ i).prod (fair ℕ),
        (read (Y (O i (Fin.last (n i)) w.1)),lastWord i w.1) ∉ E e →
        (read (J.toFun (O i (Fin.last (n i)) w.1,w.2)),lastWord i w.1) ∉ E e) := by
  classical
  let U := W × Stream
  let F := (Σ i : I, Fin (n i)) × K
  let L := I × K
  let fEnc : Encodable F := Encodable.ofCountable F
  let lEnc : Encodable L := Encodable.ofCountable L
  let e0 := Classical.choice ‹Nonempty K›
  let K₂ (a : ℕ) : Measure (U × U) :=
    (Encodable.decode (α := F) a).elim 0 (fun p => typedPairLaw n κ O p.1.1 p.1.2)
  let K₁ (a : ℕ) : Measure U :=
    (Encodable.decode (α := L) a).elim 0 (fun p => typedLastInputLaw n κ O p.1)
  let E₂ (a : ℕ) : K := (Encodable.decode (α := F) a).elim e0 Prod.snd
  let E₁ (a : ℕ) : K := (Encodable.decode (α := L) a).elim e0 Prod.snd
  let Read (b : Bool) (z : X) := if b then T z else z
  have mRead : ∀ b, Measurable (Read b) := by
    intro b
    cases b
    · exact measurable_id
    · exact mT
  let z0 : X := Classical.choice ‹Nonempty X›
  let End (i : I) (w : U) : X :=
    Function.extend (O i (Fin.last (n i))) (lastWord i) (fun _ => z0) w.1
  have mEnd (i : I) : Measurable (End i) :=
    ((mO i _).measurable_extend (mLast i) measurable_const).comp measurable_fst
  have eEnd (i : I) (w : P × Stream) : End i (O i (Fin.last (n i)) w.1,w.2) = lastWord i w.1 :=
    (mO i _).injective.extend_apply _ _ _
  let y (a : ℕ) : U → X := (Encodable.decode (α := L) a).elim (fun _ => z0) (fun p => End p.1)
  have mY (a : ℕ) : Measurable (y a) := by
    unfold y
    cases Encodable.decode (α := L) a with
    | none => exact measurable_const
    | some p => exact mEnd p.1
  have hAC := typed_test_laws_are_absolutely_continuous n κ O ρ
    (fun i j => (mO i j).measurable) hO
  have hF₂ (a : ℕ) : IsFiniteMeasure (K₂ a) := by
    unfold K₂
    cases Encodable.decode (α := F) a with
    | none => exact inferInstanceAs (IsFiniteMeasure (0 : Measure (U × U)))
    | some p => exact inferInstanceAs (IsFiniteMeasure ((κ p.1.1).prod (fair ℕ) |>.map _))
  have hF₁ (a : ℕ) : IsFiniteMeasure (K₁ a) := by
    unfold K₁
    cases Encodable.decode (α := L) a with
    | none => exact inferInstanceAs (IsFiniteMeasure (0 : Measure U))
    | some p => exact inferInstanceAs (IsFiniteMeasure ((κ p.1).prod (fair ℕ) |>.map _))
  have h₂ (a : ℕ) : (K₂ a).fst ≪ ρ.prod (fair ℕ) ∧ (K₂ a).snd ≪ ρ.prod (fair ℕ) := by
    unfold K₂
    cases Encodable.decode (α := F) a with
    | none =>
      change (0 : Measure (U × U)).fst ≪ _ ∧ (0 : Measure (U × U)).snd ≪ _
      simp only [Measure.fst_zero,Measure.snd_zero]
      exact ⟨fun S _ => by simp,
        fun S _ => by simp⟩
    | some p => exact hAC.1 p.1.1 p.1.2
  have h₁ (a : ℕ) : K₁ a ≪ ρ.prod (fair ℕ) := by
    unfold K₁
    cases Encodable.decode (α := L) a with
    | none => exact fun S _ => by simp
    | some p => exact hAC.2 p.1
  obtain ⟨J,hJ,hP,hL⟩ := transfer_preserving_visible_inequivalences η ρ hY mc
    (read := read) mReadX (p := Read) mRead mE hE mℓ Req mReq hReq
    K₂ K₁ h₂ h₁ (fun _ => false) (fun _ => true) (fun _ => false) E₂ E₁ y mY
    (fun _ => ∅) (fun _ => MeasurableSet.empty) (by simp)
  refine ⟨J,hJ,?_,?_⟩
  · intro i j e
    let a := Encodable.encode (α := F) (⟨i,j⟩,e)
    have hc : Encodable.decode (α := F) a = some (⟨i,j⟩,e) := Encodable.encodek _
    have hp := hP a
    have hh : K₂ a = typedPairLaw n κ O i j := by simp [K₂,hc]
    have he : E₂ a = e := by simp [E₂,hc]
    rw [hh,he] at hp
    have meas : Measurable (fun w : P × Stream =>
        ((O i j.castSucc w.1,w.2),(O i j.succ w.1,w.2))) :=
      (measurable_typedInput n O (fun i j => (mO i j).measurable) i j.castSucc).prodMk
      (measurable_typedInput n O (fun i j => (mO i j).measurable) i j.succ)
    have ha := ae_of_ae_map meas.aemeasurable hp
    filter_upwards [ha] with w hw
    have hd : (O i j.castSucc w.1,w.2) ≠ (O i j.succ w.1,w.2) := by
      intro H
      have HH : O i j.castSucc w.1 = O i j.succ w.1 := congrArg Prod.fst H
      exact disjoint_left.1 (dO i j) (mem_range_self _) ⟨w.1,HH.symm⟩
    exact (hw hd).1
  · intro i e
    let a := Encodable.encode (α := L) (i,e)
    have hc : Encodable.decode (α := L) a = some (i,e) := Encodable.encodek _
    have hp := hL a
    have hh : K₁ a = typedLastInputLaw n κ O i := by simp [K₁,hc]
    have hy : y a = End i := by simp [y,hc]
    have he : E₁ a = e := by simp [E₁,hc]
    rw [hh,hy,he] at hp
    have mf := measurable_typedInput n O (fun i j => (mO i j).measurable) i (Fin.last (n i))
    have ha := ae_of_ae_map mf.aemeasurable hp
    filter_upwards [ha] with w hw
    simpa only [typedInput,Read,Bool.false_eq_true,↓reduceIte,eEnd] using hw


end InvariantsUniversality.Transport.Transfer


open MeasureTheory Set Filter
open scoped ENNReal
namespace InvariantsUniversality.Transport.Transfer


theorem borel_exact_on_inverse_domains {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq X] [MeasurableEq Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} {g : Y → X}
    (mf : MeasurePreserving f μ ν) (mg : Measurable g)
    (hL : ∀ᵐ x ∂μ, g (f x) = x) (hR : ∀ᵐ y ∂ν, f (g y) = y) :
    ∃ A : Set X, ∃ B : Set Y, MeasurableSet A ∧ MeasurableSet B ∧ μ Aᶜ = 0 ∧ ν Bᶜ = 0 ∧
      ∃ e : A ≃ᵐ B, (∀ x : A, (e x).1 = f x.1) ∧ (∀ y : B, (e.symm y).1 = g y.1) ∧
        MeasurePreserving e (μ.comap Subtype.val) (ν.comap Subtype.val) := by
  let A : Set X := {x | g (f x) = x}
  let B : Set Y := {y | f (g y) = y}
  have ha : MeasurableSet A := measurableSet_eq_fun (mg.comp mf.measurable) measurable_id
  have hb : MeasurableSet B := measurableSet_eq_fun (mf.measurable.comp mg) measurable_id
  have hna : μ Aᶜ = 0 := by exact ae_iff.1 hL
  have hnb : ν Bᶜ = 0 := by exact ae_iff.1 hR
  let ff (x : A) : B := ⟨f x.1,congrArg f x.2⟩
  let gg (y : B) : A := ⟨g y.1,congrArg g y.2⟩
  let e : A ≃ᵐ B := ⟨⟨ff,gg,fun x => Subtype.ext x.2,fun y => Subtype.ext y.2⟩,
    (mf.measurable.comp measurable_subtype_coe).subtype_mk,
    (mg.comp measurable_subtype_coe).subtype_mk⟩
  refine ⟨A,B,ha,hb,hna,hnb,e,fun _ => rfl,fun _ => rfl,⟨e.measurable,?_⟩⟩
  let Acoe : A → X := Subtype.val
  let Bcoe : B → Y := Subtype.val
  have As : (μ.comap Acoe).map Acoe = μ := by
    rw [map_comap_subtype_coe ha]
    exact Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ x ∂μ, x ∈ A from hL)
  have Bs : (ν.comap Bcoe).map Bcoe = ν := by
    rw [map_comap_subtype_coe hb]
    exact Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ y ∂ν, y ∈ B from hR)
  apply (MeasurableEmbedding.subtype_coe hb).map_injective
  change ((μ.comap Acoe).map e).map Bcoe = (ν.comap Bcoe).map Bcoe
  rw [Measure.map_map measurable_subtype_coe e.measurable,
    show Bcoe ∘ e = f ∘ Acoe from rfl,← Measure.map_map mf.measurable measurable_subtype_coe,
    As,Bs,mf.map_eq]


theorem occurrence_image_exact {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    {f : W → X} (hf : MeasurableEmbedding f) (μ : Measure X) :
    MeasurePreserving f (μ.comap f) (μ.restrict (Set.range f)) :=
  ⟨hf.measurable,hf.map_comap μ⟩


end InvariantsUniversality.Transport.Transfer


open scoped Function

namespace InvariantsUniversality.Transport.Transfer

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]


noncomputable def partialGraphLaw (μ : Measure X) (A : Set X) (T : X → Y) :
    Measure (X × Y) := (μ.restrict A).map (fun x => (x,T x))

instance partialGraphLaw_isFinite (μ : Measure X) [IsFiniteMeasure μ] (A : Set X) (T : X → Y) :
    IsFiniteMeasure (partialGraphLaw μ A T) := by
  unfold partialGraphLaw
  infer_instance

lemma partialGraphLaw_mass (μ : Measure X) (A : Set X) {T : X → Y} (mT : Measurable T) :
    partialGraphLaw μ A T univ = μ A := by
  have h : Measurable (fun x : X => (x,T x)) := measurable_id.prodMk mT
  rw [partialGraphLaw,Measure.map_apply h MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply MeasurableSet.univ,univ_inter]

lemma partialGraphLaw_target (μ : Measure X) (A : Set X) {T : X → Y} (mT : Measurable T) :
    (partialGraphLaw μ A T).snd = (μ.restrict A).map T := by
  change ((μ.restrict A).map (fun x => (x,T x))).map Prod.snd = _
  have h : Measurable (fun x : X => (x,T x)) := measurable_id.prodMk mT
  rw [Measure.map_map measurable_snd h]
  rfl

lemma partialGraphLaw_source (μ : Measure X) (A : Set X) {T : X → Y} (mT : Measurable T) :
    (partialGraphLaw μ A T).fst = μ.restrict A := by
  change ((μ.restrict A).map (fun x => (x,T x))).map Prod.fst = _
  have h : Measurable (fun x : X => (x,T x)) := measurable_id.prodMk mT
  rw [Measure.map_map measurable_fst h]
  exact Measure.map_id

lemma partialGraphLaw_congr (μ : Measure X) {A : Set X} (mA : MeasurableSet A)
    {T V : X → Y} (h : ∀ x ∈ A, T x = V x) :
    partialGraphLaw μ A T = partialGraphLaw μ A V :=
  Measure.map_congr ((ae_restrict_mem mA).mono fun x hx => congrArg (Prod.mk x) (h x hx))

lemma partialGraphLaw_union (μ : Measure X) {A B : Set X} (h : Disjoint A B)
    (mB : MeasurableSet B) {T : X → Y} (mT : Measurable T) :
    partialGraphLaw μ (A ∪ B) T = partialGraphLaw μ A T + partialGraphLaw μ B T := by
  have hm : Measurable (fun x : X => (x,T x)) := measurable_id.prodMk mT
  rw [partialGraphLaw,partialGraphLaw,partialGraphLaw,Measure.restrict_union h mB,Measure.map_add _ _ hm]

lemma partialGraphLaw_iUnion {I : Type*} [Countable I] (μ : Measure X) (S : I → Set X)
    (mS : ∀ i, MeasurableSet (S i)) (dS : Pairwise (Disjoint on S))
    {T : X → Y} (mT : Measurable T) :
    partialGraphLaw μ (⋃ i, S i) T = Measure.sum (fun i => partialGraphLaw μ (S i) T) := by
  apply Measure.ext
  intro E mE
  let f : X → X × Y := fun x => (x,T x)
  have mf : Measurable f := measurable_id.prodMk mT
  change ((μ.restrict (⋃ i, S i)).map f) E = (Measure.sum fun i => (μ.restrict (S i)).map f) E
  rw [Measure.map_apply mf mE,Measure.sum_apply _ mE,Measure.restrict_iUnion_apply dS mS (mf mE)]
  exact tsum_congr fun i => (Measure.map_apply mf mE).symm


theorem measurable_occurrence_patch {I : Type*} [Countable I]
    {P : I → Type*} [∀ i, MeasurableSpace (P i)]
    (μ : Measure X) {A : Set X} (mA : MeasurableSet A) {T : X → Y} (mT : Measurable T)
    (z : ∀ i, P i → X) (mz : ∀ i, MeasurableEmbedding (z i))
    (dis : Pairwise (fun i j => Disjoint (Set.range (z i)) (Set.range (z j))))
    (v : ∀ i, P i → Y) (mv : ∀ i, Measurable (v i))
    (π : ∀ i, Measure (P i))
    (hπ : ∀ i, (π i).map (z i) = μ.restrict (Set.range (z i))) :
    let U := ⋃ i, Set.range (z i)
    ∃ V : X → Y, Measurable V ∧
      (∀ i w, V (z i w) = v i w) ∧
      (∀ x ∉ U, V x = T x) ∧
      partialGraphLaw μ (A ∪ U) V = partialGraphLaw μ (A \ U) T +
        Measure.sum (fun i => (π i).map (fun w => (z i w,v i w))) ∧
      partialGraphLaw μ A T = partialGraphLaw μ (A \ U) T +
        Measure.sum (fun i => partialGraphLaw μ (A ∩ Set.range (z i)) T) := by
  classical
  let S (i : I) := Set.range (z i)
  let U := ⋃ i, S i
  have mS (i) : MeasurableSet (S i) := (mz i).measurableSet_range
  have mU : MeasurableSet U := MeasurableSet.iUnion mS
  let V (x : X) := if h : ∃ i, x ∈ S i then
      v h.choose ((mz h.choose).equivRange.symm ⟨x,h.choose_spec⟩) else T x
  have hv (i) (w : P i) : V (z i w) = v i w := by
    let h : ∃ i', z i w ∈ S i' := ⟨i,mem_range_self _⟩
    have he : h.choose = i := by
      by_contra H
      exact disjoint_left.1 (dis H) h.choose_spec (mem_range_self _)
    change (if h : ∃ i', z i w ∈ S i' then
      v h.choose ((mz h.choose).equivRange.symm ⟨z i w,h.choose_spec⟩) else T (z i w)) = _
    rw [dite_eq_left h]
    have Eq (j : I) (hj : j = i) (m : z i w ∈ S j) :
        v j ((mz j).equivRange.symm ⟨z i w,m⟩) = v i w := by
      subst j
      rw [MeasurableEmbedding.equivRange_symm_apply_mk]
    exact Eq h.choose he h.choose_spec
  have hVo (x) (hx : x ∉ U) : V x = T x :=
    dite_eq_right (fun ⟨i,hi⟩ => hx (mem_iUnion.2 ⟨i,hi⟩))
  have mV : Measurable V := by
    intro D mD
    have H : V ⁻¹' D = (Uᶜ ∩ T ⁻¹' D) ∪ ⋃ i, z i '' (v i ⁻¹' D) := by
      ext x
      constructor
      · intro hx
        by_cases h : x ∈ U
        · obtain ⟨i,w,rfl⟩ := mem_iUnion.1 h
          change V (z i w) ∈ D at hx
          rw [hv] at hx
          exact Or.inr (mem_iUnion.2 ⟨i,w,hx,rfl⟩)
        · change V x ∈ D at hx
          rw [hVo x h] at hx
          exact Or.inl ⟨h,hx⟩
      · rintro (⟨h,hx⟩ | hx)
        · change V x ∈ D
          rwa [hVo x h]
        · obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.1 hx
          change V (z i w) ∈ D
          rwa [hv]
    rw [H]
    exact (mU.compl.inter (mT mD)).union (MeasurableSet.iUnion fun i =>
      (mz i).measurableSet_image.2 (mv i mD))
  have hkeep : partialGraphLaw μ (A \ U) V = partialGraphLaw μ (A \ U) T :=
    partialGraphLaw_congr μ (mA.diff mU) fun x hx => hVo x hx.2
  have hQ (i : I) : partialGraphLaw μ (S i) V = (π i).map (fun w => (z i w,v i w)) := by
    unfold partialGraphLaw
    have h : Measurable (fun x : X => (x,V x)) := measurable_id.prodMk mV
    rw [show μ.restrict (S i) = (π i).map (z i) from (hπ i).symm,
      Measure.map_map h (mz i).measurable]
    congr 1
    funext w
    exact congrArg (Prod.mk (z i w)) (hv i w)
  refine ⟨V,mV,hv,hVo,?_,?_⟩
  · change partialGraphLaw μ (A ∪ U) V = _
    rw [← sdiff_union_self,partialGraphLaw_union μ disjoint_sdiff_left mU mV,
      hkeep,partialGraphLaw_iUnion μ S mS dis mV]
    congr 1
    exact congrArg Measure.sum (funext hQ)
  · have H : (A \ U) ∪ (A ∩ U) = A := sdiff_union_inter A U
    calc
      partialGraphLaw μ A T = partialGraphLaw μ ((A \ U) ∪ (A ∩ U)) T :=
        congrArg (fun E => partialGraphLaw μ E T) H.symm
      _ = partialGraphLaw μ (A \ U) T + partialGraphLaw μ (A ∩ U) T :=
        partialGraphLaw_union μ (disjoint_sdiff_left.mono Subset.rfl inter_subset_right) (mA.inter mU) mT
      _ = _ := by
        congr 1
        rw [show A ∩ U = ⋃ i, A ∩ S i from inter_iUnion A S]
        exact partialGraphLaw_iUnion μ (fun i => A ∩ S i) (fun i => mA.inter (mS i))
          (fun _ _ h => (dis h).mono inter_subset_right inter_subset_right) mT


end InvariantsUniversality.Transport.Transfer


namespace InvariantsUniversality.Transport.Transfer
open scoped BigOperators

variable {I X Y : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSpace Y]
variable {P : I → Type*} [∀ i, MeasurableSpace (P i)]
variable (n : I → ℕ)
variable (κ : ∀ i, Measure (P i)) [∀ i, IsFiniteMeasure (κ i)]
variable (z : ∀ i, Fin (n i + 1) → P i → X)
variable (T : X → Y) (Yend : ∀ i, P i → Y)


def typedNext (i : I) (j : Fin (n i + 1)) : P i → Y :=
  Fin.lastCases (Yend i) (fun k => T ∘ z i k.succ) j

omit [Fintype I] in
lemma measurable_typedNext (mz : ∀ i j, Measurable (z i j)) (mT : Measurable T)
    (mY : ∀ i, Measurable (Yend i)) (i : I) (j : Fin (n i + 1)) :
    Measurable (typedNext n z T Yend i j) := by
  refine Fin.lastCases ?_ (fun h => ?_) j
  · simpa only [typedNext,Fin.lastCases_last] using mY i
  · simpa only [typedNext,Fin.lastCases_castSucc] using mT.comp (mz i h.succ)

noncomputable def typedForward : Measure (X × Y) :=
  ∑ i, ∑ j : Fin (n i+1), (κ i).map (fun w => (z i j w,typedNext n z T Yend i j w))

noncomputable def typedBackward : Measure (X × Y) :=
  ∑ i, ∑ j : Fin (n i), (κ i).map (fun w => (z i j.succ w,T (z i j.succ w)))

noncomputable def typedTerminal : Measure Y := ∑ i, (κ i).map (Yend i)

lemma finite_measure_sum {J Z : Type*} [Fintype J] [MeasurableSpace Z]
    (m : J → Measure Z) [∀ j, IsFiniteMeasure (m j)] : IsFiniteMeasure (∑ j, m j) := by
  classical
  exact ⟨by rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
            exact ENNReal.sum_lt_top.2 (fun j _ => measure_lt_top _ _)⟩

lemma map_fin_sum {J Z W : Type*} [Fintype J] [MeasurableSpace Z] [MeasurableSpace W]
    (m : J → Measure Z) {f : Z → W} (mf : Measurable f) :
    (∑ i, m i).map f = ∑ i, (m i).map f := by
  rw [← Measure.sum_fintype,Measure.map_sum mf.aemeasurable,Measure.sum_fintype]

lemma measureReal_fin_sum {J Z : Type*} [Fintype J] [MeasurableSpace Z]
    (m : J → Measure Z) [∀ i, IsFiniteMeasure (m i)] {E : Set Z} (mE : MeasurableSet E) :
    (∑ i, m i).real E = ∑ i, (m i).real E := by
  simp only [measureReal_def]
  rw [← Measure.sum_fintype,Measure.sum_apply _ mE,tsum_fintype]
  exact ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)

lemma measureReal_map_univ {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (m : Measure Z) {f : Z → W} (mf : Measurable f) :
    (m.map f).real univ = m.real univ := by
  rw [measureReal_def,measureReal_def,Measure.map_apply mf MeasurableSet.univ,preimage_univ]

omit [∀ i, IsFiniteMeasure (κ i)] in
lemma typed_transport_target_balance
    (mz : ∀ i j, Measurable (z i j)) (mT : Measurable T)
    (mY : ∀ i, Measurable (Yend i)) :
    (typedForward n κ z T Yend).snd = (typedBackward n κ z T).snd + typedTerminal κ Yend := by
  change (typedForward n κ z T Yend).map Prod.snd =
    (typedBackward n κ z T).map Prod.snd + typedTerminal κ Yend
  unfold typedForward typedBackward typedTerminal
  rw [map_fin_sum _ measurable_snd,map_fin_sum _ measurable_snd]
  simp_rw [map_fin_sum _ measurable_snd]
  have hf (i j) : Measurable (fun w => (z i j w,typedNext n z T Yend i j w)) :=
    (mz i j).prodMk (measurable_typedNext n z T Yend mz mT mY i j)
  have hb (i) (j : Fin (n i)) : Measurable (fun w => (z i j.succ w,T (z i j.succ w))) :=
    (mz i j.succ).prodMk (mT.comp (mz i j.succ))
  simp_rw [Measure.map_map measurable_snd (hf _ _),Measure.map_map measurable_snd (hb _ _)]
  change (∑ i, ∑ j : Fin (n i+1), (κ i).map (typedNext n z T Yend i j)) =
    (∑ i, ∑ j : Fin (n i), (κ i).map (fun w => T (z i j.succ w))) + ∑ i, (κ i).map (Yend i)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Fin.sum_univ_castSucc]
  simp only [typedNext,Fin.lastCases_castSucc,Fin.lastCases_last,Function.comp_def]

lemma typed_transport_masses
    (mz : ∀ i j, Measurable (z i j)) (mT : Measurable T)
    (mY : ∀ i, Measurable (Yend i)) :
    (typedForward n κ z T Yend).real univ = ∑ i, ((n i : ℝ)+1) * (κ i).real univ := by
  let h (i : I) : IsFiniteMeasure
      (∑ j : Fin (n i+1), (κ i).map (fun w => (z i j w,typedNext n z T Yend i j w))) :=
    finite_measure_sum _
  unfold typedForward
  rw [measureReal_fin_sum _ MeasurableSet.univ]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [measureReal_fin_sum _ MeasurableSet.univ]
  have hf (j : Fin (n i+1)) :
      Measurable (fun w => (z i j w,typedNext n z T Yend i j w)) :=
    (mz i j).prodMk (measurable_typedNext n z T Yend mz mT mY i j)
  simp_rw [measureReal_map_univ (κ i) (hf _)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

lemma typed_backward_mass (mz : ∀ i j, Measurable (z i j)) (mT : Measurable T) :
    (typedBackward n κ z T).real univ = ∑ i, (n i : ℝ) * (κ i).real univ := by
  let h (i : I) : IsFiniteMeasure
      (∑ j : Fin (n i), (κ i).map (fun w => (z i j.succ w,T (z i j.succ w)))) :=
    finite_measure_sum _
  unfold typedBackward
  rw [measureReal_fin_sum _ MeasurableSet.univ]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [measureReal_fin_sum _ MeasurableSet.univ]
  have hf (j : Fin (n i)) : Measurable (fun w => (z i j.succ w,T (z i j.succ w))) :=
    (mz i j.succ).prodMk (mT.comp (mz i j.succ))
  simp_rw [measureReal_map_univ (κ i) (hf _)]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma typed_transport_mass_gain
    (mz : ∀ i j, Measurable (z i j)) (mT : Measurable T)
    (mY : ∀ i, Measurable (Yend i)) :
    (typedForward n κ z T Yend).real univ =
      (typedBackward n κ z T).real univ + ∑ i, (κ i).real univ := by
  rw [typed_transport_masses n κ z T Yend mz mT mY,typed_backward_mass n κ z T mz mT,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma typed_transport_cost (mz : ∀ i j, Measurable (z i j)) (mT : Measurable T)
    (mY : ∀ i, Measurable (Yend i)) {k : ℕ} (hn : ∀ i, n i ≤ k) :
    (typedForward n κ z T Yend).real univ + (typedBackward n κ z T).real univ ≤
      (2*(k : ℝ)+1) * ∑ i, (κ i).real univ := by
  rw [typed_transport_masses n κ z T Yend mz mT mY,typed_backward_mass n κ z T mz mT,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hni : (n i : ℝ) ≤ k := by exact_mod_cast hn i
  have hnon : 0 ≤ (κ i).real univ := ENNReal.toReal_nonneg
  nlinarith


end InvariantsUniversality.Transport.Transfer


namespace InvariantsUniversality.Transport.Transfer
open scoped BigOperators

variable {I X Y : Type*} [Fintype I] [MeasurableSpace X] [MeasurableSpace Y]
variable {P : I → Type*} [∀ i, MeasurableSpace (P i)]


theorem realize_typed_alternating_paths (n : I → ℕ) (κ : ∀ i, Measure (P i))
    [∀ i, IsFiniteMeasure (κ i)]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y)
    {A : Set X} (mA : MeasurableSet A) {T : X → Y} (mT : Measurable T)
    (z : ∀ i, Fin (n i + 1) → P i → X) (mz : ∀ i j, MeasurableEmbedding (z i j))
    (d : Pairwise (fun q r : Σ i, Fin (n i+1) =>
      Disjoint (Set.range (z q.1 q.2)) (Set.range (z r.1 r.2))))
    (mb : ∀ i j, (κ i).map (z i j) = μ.restrict (Set.range (z i j)))
    (hstart : ∀ i, Disjoint (Set.range (z i 0)) A)
    (hmatched : ∀ i (j : Fin (n i)), Set.range (z i j.succ) ⊆ A)
    (Yend : ∀ i, P i → Y) (mY : ∀ i, Measurable (Yend i))
    (R : Set (X × Y)) (oldOK : ∀ x ∈ A, (x,T x) ∈ R)
    (newOK : ∀ i j w, (z i j w,typedNext n z T Yend i j w) ∈ R)
    (hcap : (partialGraphLaw μ A T).snd + typedTerminal κ Yend ≤ ν)
    (k : ℕ) (hn : ∀ i, n i ≤ k) :
    ∃ (A' : Set X) (V : X → Y), MeasurableSet A' ∧ Measurable V ∧ A ⊆ A' ∧
      (∀ i j w, V (z i j w) = typedNext n z T Yend i j w) ∧
      (∀ x ∈ A', (x,V x) ∈ R) ∧
      (partialGraphLaw μ A' V).snd = (partialGraphLaw μ A T).snd + typedTerminal κ Yend ∧
      (partialGraphLaw μ A' V).snd ≤ ν ∧
      (partialGraphLaw μ A' V).real univ = (partialGraphLaw μ A T).real univ +
        ∑ i, (κ i).real univ ∧
      ((partialGraphLaw μ A' V).toSignedMeasure -
        (partialGraphLaw μ A T).toSignedMeasure).totalVariation.real univ ≤
          (2*(k : ℝ)+1) * ((partialGraphLaw μ A' V).real univ -
            (partialGraphLaw μ A T).real univ) := by
  classical
  let J := Σ i, Fin (n i+1)
  let Z (j : J) := z j.1 j.2
  let V₀ (j : J) := typedNext n z T Yend j.1 j.2
  let U := ⋃ j : J, Set.range (Z j)
  have mU : MeasurableSet U := MeasurableSet.iUnion fun j => (mz j.1 j.2).measurableSet_range
  let A' := A ∪ U
  obtain ⟨V,mV,hV,hkeep,hF,hB⟩ := measurable_occurrence_patch (P := fun j : J => P j.1)
    μ mA mT Z (fun j => mz j.1 j.2) d V₀
    (fun j => measurable_typedNext n z T Yend (fun i t => (mz i t).measurable) mT mY j.1 j.2)
    (fun j => κ j.1) (fun j => mb j.1 j.2)
  let Q := partialGraphLaw μ (A \ U) T
  let F := typedForward n κ z T Yend
  let B := typedBackward n κ z T
  let p := partialGraphLaw μ A T
  let q := partialGraphLaw μ A' V
  have qF : q = Q + F := by
    change q = Q + Measure.sum (fun j : J => (κ j.1).map (fun w => (Z j w,V₀ j w))) at hF
    rwa [Measure.sum_fintype,Fintype.sum_sigma] at hF
  have pB : p = Q + B := by
    change p = Q + Measure.sum (fun j : J => partialGraphLaw μ (A ∩ Set.range (Z j)) T) at hB
    rw [hB,Measure.sum_fintype,Fintype.sum_sigma]
    congr 1
    change (∑ i, ∑ j : Fin (n i+1), partialGraphLaw μ (A ∩ Set.range (z i j)) T) = B
    unfold B typedBackward
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Fin.sum_univ_succ,inter_comm A (Set.range (z i 0)),disjoint_iff_inter_eq_empty.1 (hstart i)]
    have zG : partialGraphLaw μ (∅ : Set X) T = 0 := by
      rw [partialGraphLaw,Measure.restrict_empty,Measure.map_zero]
    rw [zG,zero_add]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [inter_eq_right.2 (hmatched i j)]
    change (μ.restrict (Set.range (z i j.succ))).map (fun x => (x,T x)) = _
    have mt : Measurable (fun x : X => (x,T x)) := measurable_id.prodMk mT
    rw [← mb i j.succ,Measure.map_map mt (mz i j.succ).measurable]
    rfl
  have ht : q.snd = p.snd + typedTerminal κ Yend := by
    change q.map Prod.snd = p.map Prod.snd + _
    rw [qF,pB,Measure.map_add _ _ measurable_snd,Measure.map_add _ _ measurable_snd,add_assoc]
    congr 1
    exact typed_transport_target_balance n κ z T Yend (fun i j => (mz i j).measurable) mT mY
  have fi : IsFiniteMeasure F := by
    unfold F typedForward
    let ff (i : I) : IsFiniteMeasure (∑ j : Fin (n i+1),
        (κ i).map (fun w => (z i j w,typedNext n z T Yend i j w))) := finite_measure_sum _
    exact finite_measure_sum _
  have bi : IsFiniteMeasure B := by
    unfold B typedBackward
    let hh (i : I) : IsFiniteMeasure (∑ j : Fin (n i),
        (κ i).map (fun w => (z i j.succ w,T (z i j.succ w)))) := finite_measure_sum _
    exact finite_measure_sum _
  have mass : q.real univ = p.real univ + ∑ i, (κ i).real univ := by
    rw [qF,pB,measureReal_add_apply,measureReal_add_apply,add_assoc]
    congr 1
    exact typed_transport_mass_gain n κ z T Yend (fun i j => (mz i j).measurable) mT mY
  have tv : (q.toSignedMeasure-p.toSignedMeasure).totalVariation ≤ F + B := by
    rw [Measure.toSignedMeasure_congr qF,Measure.toSignedMeasure_congr pB,
      Measure.toSignedMeasure_add,Measure.toSignedMeasure_add,
      show Q.toSignedMeasure + F.toSignedMeasure - (Q.toSignedMeasure + B.toSignedMeasure) =
        F.toSignedMeasure-B.toSignedMeasure by abel,
      SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
      Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
      Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
    exact add_le_add Measure.sub_le Measure.sub_le
  have hv : (q.toSignedMeasure - p.toSignedMeasure).totalVariation.real univ ≤
      (2*(k : ℝ)+1) * (q.real univ - p.real univ) := by
    rw [mass,add_sub_cancel_left]
    refine (ENNReal.toReal_mono (measure_ne_top (F+B) univ) (tv univ)).trans ?_
    rw [← measureReal_def,measureReal_add_apply]
    exact typed_transport_cost n κ z T Yend (fun i j => (mz i j).measurable) mT mY hn
  refine ⟨A',V,mA.union mU,mV,subset_union_left,fun i j w => hV ⟨i,j⟩ w,?_,
    ht,ht.trans_le hcap,mass,hv⟩
  intro x hx
  by_cases hu : x ∈ U
  · obtain ⟨⟨i,j⟩,w,rfl⟩ := mem_iUnion.1 hu
    change (z i j w,V (z i j w)) ∈ R
    rw [hV ⟨i,j⟩ w]
    exact newOK i j w
  · have ha : x ∈ A := hx.resolve_right hu
    rw [hkeep x hu]
    exact oldOK x ha


end InvariantsUniversality.Transport.Transfer


namespace InvariantsUniversality.Transport.Transfer

variable {P W X : Type*}
    [MeasurableSpace P] [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableEq X]


theorem transport_good_occurrence_piece
    {η : Measure P} {μ : Measure W} {ν : Measure X}
    {u : P → W} (eu : MeasurableEmbedding u)
    (hη : η.map u = μ.restrict (Set.range u))
    {f : W → X} {g : X → W} (mf : MeasurePreserving f μ ν) (mg : Measurable g)
    (inv : ∀ᵐ w ∂μ, g (f w) = w)
    {D : Set P} (mD : MeasurableSet D)
    (hD : ∀ p ∈ D, g (f (u p)) = u p) :
    let z : D → X := f ∘ u ∘ Subtype.val
    MeasurableEmbedding z ∧
      (η.comap Subtype.val).map z = ν.restrict (Set.range z) := by
  classical
  let ua : D → W := u ∘ Subtype.val
  let z : D → X := f ∘ ua
  let E := Set.range ua
  have mu : MeasurableEmbedding ua := eu.comp (MeasurableEmbedding.subtype_coe mD)
  have good (a : D) : g (f (ua a)) = ua a := hD a.1 a.2
  have ez (S : Set D) : z '' S = {y | f (g y) = y} ∩ g ⁻¹' (ua '' S) := by
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      refine ⟨?_,?_⟩
      · change f (g (f (ua a))) = f (ua a)
        rw [good]
      · change g (f (ua a)) ∈ ua '' S
        rw [good]
        exact mem_image_of_mem _ ha
    · rintro ⟨hy,⟨a,ha,he⟩⟩
      refine ⟨a,ha,?_⟩
      change f (ua a) = y
      change f (g y) = y at hy
      rw [he,hy]
  have mz : MeasurableEmbedding z := by
    refine ⟨?_,mf.measurable.comp mu.measurable,?_⟩
    · intro a b h
      apply mu.injective
      have he := congrArg g h
      change g (f (ua a)) = g (f (ua b)) at he
      rwa [good,good] at he
    · intro S mS
      rw [ez]
      exact (measurableSet_eq_fun (mf.measurable.comp mg) measurable_id).inter
        ((mu.measurableSet_image.2 mS).preimage mg)
  have muLaw : (η.comap Subtype.val).map ua = μ.restrict E := by
    have he : E = u '' D := by
      ext w
      constructor
      · rintro ⟨p,rfl⟩
        exact ⟨p.1,p.2,rfl⟩
      · rintro ⟨p,hp,rfl⟩
        exact ⟨⟨p,hp⟩,rfl⟩
    change (η.comap Subtype.val).map (u ∘ Subtype.val) = _
    have mE : MeasurableSet E := mu.measurableSet_range
    have hpre : u ⁻¹' E = D := by rw [he,eu.injective.preimage_image]
    have hm : E ⊆ Set.range u := by rw [he]; exact image_subset_range _ _
    rw [← Measure.map_map eu.measurable measurable_subtype_coe,map_comap_subtype_coe mD,
      ← hpre, ← Measure.restrict_map eu.measurable mE,hη,
      Measure.restrict_restrict mE,inter_eq_left.2 hm]
  have hR : f ⁻¹' (Set.range z) =ᵐ[μ] E := by
    filter_upwards [inv] with w hw
    apply propext
    change f w ∈ Set.range z ↔ w ∈ E
    constructor
    · rintro ⟨a,hh⟩
      have H := congrArg g hh
      change g (f (ua a)) = g (f w) at H
      rw [good,hw] at H
      exact ⟨a,H⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a,rfl⟩
  refine ⟨mz,?_⟩
  change (η.comap Subtype.val).map (f ∘ ua) = _
  rw [← Measure.map_map mf.measurable mu.measurable,muLaw,
    ← Measure.restrict_congr_set hR,← Measure.restrict_map mf.measurable mz.measurableSet_range,
    mf.map_eq]


end InvariantsUniversality.Transport.Transfer


namespace InvariantsUniversality.Transport.Transfer
open scoped BigOperators Function


theorem place_typed_paths_via_transfer {I P W X : Type*} [Fintype I]
    [MeasurableSpace P] [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableEq W] [MeasurableEq X]
    (n : I → ℕ) (κ : I → Measure P) [∀ i, IsFiniteMeasure (κ i)]
    (ρ : Measure W) [IsFiniteMeasure ρ] (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure X)
    (O : ∀ i, Fin (n i+1) → P → W) (mO : ∀ i j, MeasurableEmbedding (O i j))
    (dO : Pairwise (fun a b : Σ i, Fin (n i + 1) =>
      Disjoint (Set.range (O a.1 a.2)) (Set.range (O b.1 b.2))))
    (hO : ∀ i j, (κ i).map (O i j) = ρ.restrict (Set.range (O i j)))
    {f : W × Stream → X} {g : X → W × Stream}
    (mf : MeasurePreserving f (ρ.prod (fair ℕ)) μ) (mg : Measurable g)
    (inv : ∀ᵐ w ∂ρ.prod (fair ℕ), g (f w) = w)
    {A : Set X} (mA : MeasurableSet A) {T : X → X} (mT : Measurable T)
    (Yend : I → P → X) (mY : ∀ i, Measurable (Yend i))
    (R : Set (X × X)) (oldOK : ∀ x ∈ A, (x,T x) ∈ R)
    (hcap : (partialGraphLaw μ A T).snd + typedTerminal κ Yend ≤ ν)
    (Good : I → Set (P × Stream)) (mGood : ∀ i, MeasurableSet (Good i))
    (pGood : ∀ i, ∀ᵐ p ∂(κ i).prod (fair ℕ), p ∈ Good i)
    (hStart : ∀ i p, p ∈ Good i → f (O i 0 p.1,p.2) ∉ A)
    (hMatched : ∀ i (j : Fin (n i)) p, p ∈ Good i → f (O i j.succ p.1,p.2) ∈ A)
    (hStep : ∀ i (j : Fin (n i)) p, p ∈ Good i →
      (f (O i j.castSucc p.1,p.2),T (f (O i j.succ p.1,p.2))) ∈ R)
    (hEnd : ∀ i p, p ∈ Good i → (f (O i (Fin.last (n i)) p.1,p.2),Yend i p.1) ∈ R)
    {k : ℕ} (hn : ∀ i, n i ≤ k) :
    ∃ (A' : Set X) (V : X → X), MeasurableSet A' ∧ Measurable V ∧ A ⊆ A' ∧
      (∀ x ∈ A', (x,V x) ∈ R) ∧
      (partialGraphLaw μ A' V).snd = (partialGraphLaw μ A T).snd + typedTerminal κ Yend ∧
      (partialGraphLaw μ A' V).snd ≤ ν ∧
      (partialGraphLaw μ A' V).real univ = (partialGraphLaw μ A T).real univ +
        ∑ i, (κ i).real univ ∧
      ((partialGraphLaw μ A' V).toSignedMeasure -
        (partialGraphLaw μ A T).toSignedMeasure).totalVariation.real univ ≤
          (2*(k : ℝ)+1) * ((partialGraphLaw μ A' V).real univ -
            (partialGraphLaw μ A T).real univ) := by
  classical
  let C := Stream
  let σ := ρ.prod (fair ℕ)
  let η (i : I) := (κ i).prod (fair ℕ)
  let u (i : I) (j : Fin (n i+1)) : P × C → W × C := Prod.map (O i j) id
  have eu (i j) : MeasurableEmbedding (u i j) := (mO i j).prodMap MeasurableEmbedding.id
  have hRange (i j) : Set.range (u i j) = (Set.range (O i j)) ×ˢ (univ : Set C) := by
    ext w
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨mem_range_self _,mem_univ _⟩
    · rintro ⟨⟨p,hp⟩,_⟩
      exact ⟨(p,w.2),Prod.ext hp rfl⟩
  have hU (i j) : (η i).map (u i j) = σ.restrict (Set.range (u i j)) := by
    change ((κ i).prod (fair ℕ)).map (Prod.map (O i j) (id : C → C)) = _
    rw [← Measure.map_prod_map _ _ (mO i j).measurable measurable_id,Measure.map_id,
      hO,hRange]
    exact Measure.restrict_prod_eq_prod_univ (μ := ρ) (ν := fair ℕ) _
  let D (i : I) : Set (P × Stream) := Good i ∩ {p | ∀ j : Fin (n i+1), g (f (u i j p)) = u i j p}
  have mInv (i j) : MeasurableSet {p : P × Stream | g (f (u i j p)) = u i j p} := by
    let a (p : P × Stream) := g (f (u i j p))
    let b := u i j
    have ma : Measurable a := (mg.comp mf.measurable).comp (eu i j).measurable
    have mb : Measurable b := (eu i j).measurable
    have he : {p : P × Stream | a p = b p} =
        {p | (a p).1 = (b p).1} ∩ ⋂ l : ℕ, {p | (a p).2 l = (b p).2 l} := by
      ext p
      simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,Prod.ext_iff,funext_iff]
    change MeasurableSet {p | a p = b p}
    rw [he]
    exact (measurableSet_eq_fun (measurable_fst.comp ma) (measurable_fst.comp mb)).inter
      (MeasurableSet.iInter fun l => measurableSet_eq_fun
        ((measurable_pi_apply l).comp (measurable_snd.comp ma))
        ((measurable_pi_apply l).comp (measurable_snd.comp mb)))
  have mD (i) : MeasurableSet (D i) := by
    apply (mGood i).inter
    have he : {p : P × Stream | ∀ j : Fin (n i+1), g (f (u i j p)) = u i j p} =
        ⋂ j : Fin (n i+1), {p | g (f (u i j p)) = u i j p} := by
      ext p
      rw [mem_iInter]
      exact Iff.rfl
    rw [he]
    exact MeasurableSet.iInter (mInv i)
  have aD (i) : ∀ᵐ p ∂η i, p ∈ D i := by
    have H (j : Fin (n i+1)) : ∀ᵐ p ∂η i, g (f (u i j p)) = u i j p := by
      have he : (η i).map (u i j) ≤ σ := (hU i j).trans_le Measure.restrict_le_self
      exact ae_of_ae_map (eu i j).measurable.aemeasurable
        (inv.filter_mono (Measure.AbsolutelyContinuous.ae_le (Measure.absolutelyContinuous_of_le he)))
    filter_upwards [pGood i,ae_all_iff.2 H] with p hp h
    exact ⟨hp,h⟩
  let K (i : I) : Measure (D i) := (η i).comap Subtype.val
  have K_map (i) : (K i).map Subtype.val = η i := by
    rw [show K i = (η i).comap Subtype.val from rfl,map_comap_subtype_coe (mD i)]
    exact Measure.restrict_eq_self_of_ae_mem (aD i)
  let KFin (i : I) : IsFiniteMeasure (K i) := ⟨by
    have H := congrArg (fun m : Measure (P × C) => m univ) (K_map i)
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ] at H
    rw [H]
    exact measure_lt_top _ _⟩
  let z (i : I) (j : Fin (n i+1)) (p : D i) := f (u i j p.1)
  have zLaw (i j) : MeasurableEmbedding (z i j) ∧
      (K i).map (z i j) = μ.restrict (Set.range (z i j)) :=
    transport_good_occurrence_piece (eu i j) (hU i j) mf mg inv (mD i)
      (fun _ hp => hp.2 j)
  have zd : Pairwise (fun a b : Σ i, Fin (n i+1) =>
      Disjoint (Set.range (z a.1 a.2)) (Set.range (z b.1 b.2))) := by
    intro a b hab
    refine disjoint_left.2 ?_
    rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
    have hh := congrArg g hq
    change g (f (u b.1 b.2 q.1)) = g (f (u a.1 a.2 p.1)) at hh
    rw [q.2.2 b.2,p.2.2 a.2] at hh
    exact disjoint_left.1 (dO hab) (mem_range_self p.1.1)
      ⟨q.1.1,congrArg Prod.fst hh⟩
  have zStart (i) : Disjoint (Set.range (z i 0)) A := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p,rfl⟩ ha
    exact hStart _ _ p.2.1 ha
  have zMatched (i) (j : Fin (n i)) : Set.range (z i j.succ) ⊆ A := by
    rintro _ ⟨p,rfl⟩
    exact hMatched _ _ _ p.2.1
  let Y (i : I) (p : D i) := Yend i p.1.1
  have mYY (i) : Measurable (Y i) := (mY i).comp (measurable_fst.comp measurable_subtype_coe)
  have KY (i) : (K i).map (Y i) = (κ i).map (Yend i) := by
    change (K i).map ((Yend i ∘ Prod.fst) ∘ Subtype.val) = _
    rw [← Measure.map_map ((mY i).comp measurable_fst) measurable_subtype_coe,K_map,
      ← Measure.map_map (mY i) measurable_fst]
    change (((κ i).prod (fair ℕ)).map Prod.fst).map (Yend i) = _
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hKY : typedTerminal K Y = typedTerminal κ Yend :=
    Finset.sum_congr rfl (fun i _ => KY i)
  have KMass (i) : (K i).real univ = (κ i).real univ := by
    rw [← measureReal_map_univ (K i) (mYY i),KY,measureReal_map_univ _ (mY i)]
  have rK (i j p) : (z i j p,typedNext n z T Y i j p) ∈ R := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [typedNext,Fin.lastCases_last]
      exact hEnd _ _ p.2.1
    · simp only [typedNext,Fin.lastCases_castSucc]
      exact hStep _ _ _ p.2.1
  obtain ⟨A',V,mA',mV,hA',_,hV,hβ,hcap',hκ',hcost⟩ :=
    realize_typed_alternating_paths n K μ ν mA mT z (fun i j => (zLaw i j).1) zd
      (fun i j => (zLaw i j).2) zStart zMatched Y mYY R oldOK rK (hKY.symm ▸ hcap) k hn
  rw [hKY] at hβ
  simp_rw [KMass] at hκ'
  exact ⟨A',V,mA',mV,hA',hV,hβ,hcap',hκ',hcost⟩


end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped BigOperators ENNReal Function

namespace InvariantsUniversality.Transport.Transfer


theorem place_ae_typed_paths_via_transfer {I P W X : Type*} [Fintype I]
    [MeasurableSpace P] [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableEq W] [MeasurableEq X]
    (n : I → ℕ) (κ : I → Measure P) [∀ i, IsFiniteMeasure (κ i)]
    (ρ : Measure W) [IsFiniteMeasure ρ] (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure X)
    (O : ∀ i, Fin (n i+1) → P → W) (mO : ∀ i j, MeasurableEmbedding (O i j))
    (dO : Pairwise (fun a b : Σ i, Fin (n i + 1) =>
      Disjoint (Set.range (O a.1 a.2)) (Set.range (O b.1 b.2))))
    (hO : ∀ i j, (κ i).map (O i j) = ρ.restrict (Set.range (O i j)))
    {f : W × Stream → X} {g : X → W × Stream}
    (mf : MeasurePreserving f (ρ.prod (fair ℕ)) μ) (mg : Measurable g)
    (inv : ∀ᵐ w ∂ρ.prod (fair ℕ), g (f w) = w)
    {A : Set X} (mA : MeasurableSet A) {T : X → X} (mT : Measurable T)
    (Yend : I → P → X) (mY : ∀ i, Measurable (Yend i))
    (R : Set (X × X)) (oldOK : ∀ x ∈ A, (x,T x) ∈ R)
    (hcap : (partialGraphLaw μ A T).snd + typedTerminal κ Yend ≤ ν)
    (hStart : ∀ i, ∀ᵐ p ∂(κ i).prod (fair ℕ), f (O i 0 p.1,p.2) ∉ A)
    (hMatched : ∀ i (j : Fin (n i)), ∀ᵐ p ∂(κ i).prod (fair ℕ), f (O i j.succ p.1,p.2) ∈ A)
    (hStep : ∀ i (j : Fin (n i)), ∀ᵐ p ∂(κ i).prod (fair ℕ),
      (f (O i j.castSucc p.1,p.2),T (f (O i j.succ p.1,p.2))) ∈ R)
    (hEnd : ∀ i, ∀ᵐ p ∂(κ i).prod (fair ℕ),
      (f (O i (Fin.last (n i)) p.1,p.2),Yend i p.1) ∈ R)
    {k : ℕ} (hn : ∀ i, n i ≤ k) :
    ∃ (A' : Set X) (V : X → X), MeasurableSet A' ∧ Measurable V ∧ A ⊆ A' ∧
      (∀ x ∈ A', (x,V x) ∈ R) ∧
      (partialGraphLaw μ A' V).snd = (partialGraphLaw μ A T).snd + typedTerminal κ Yend ∧
      (partialGraphLaw μ A' V).snd ≤ ν ∧
      (partialGraphLaw μ A' V).real univ = (partialGraphLaw μ A T).real univ +
        ∑ i, (κ i).real univ ∧
      ((partialGraphLaw μ A' V).toSignedMeasure -
        (partialGraphLaw μ A T).toSignedMeasure).totalVariation.real univ ≤
          (2*(k : ℝ)+1) * ((partialGraphLaw μ A' V).real univ -
            (partialGraphLaw μ A T).real univ) := by
  let C (i : I) (p : P × Stream) :=
    f (O i 0 p.1,p.2) ∉ A ∧
      (∀ j : Fin (n i), f (O i j.succ p.1,p.2) ∈ A) ∧
      (∀ j : Fin (n i), (f (O i j.castSucc p.1,p.2),T (f (O i j.succ p.1,p.2))) ∈ R) ∧
      (f (O i (Fin.last (n i)) p.1,p.2),Yend i p.1) ∈ R
  have hc (i : I) : ∀ᵐ p ∂(κ i).prod (fair ℕ), C i p := by
    filter_upwards [hStart i, ae_all_iff.2 (hMatched i), ae_all_iff.2 (hStep i), hEnd i] with
      p h₁ h₂ h₃ h₄
    exact ⟨h₁,h₂,h₃,h₄⟩
  let Bad (i : I) := {p : P × Stream | ¬ C i p}
  let Good (i : I) := (toMeasurable ((κ i).prod (fair ℕ)) (Bad i))ᶜ
  have mGood (i : I) : MeasurableSet (Good i) := (measurableSet_toMeasurable _ _).compl
  have pGood (i : I) : ∀ᵐ p ∂(κ i).prod (fair ℕ), p ∈ Good i := by
    apply ae_iff.2
    change ((κ i).prod (fair ℕ)) {p | ¬ p ∉ toMeasurable _ (Bad i)} = 0
    simpa [Bad] using ae_iff.1 (hc i)
  have hC (i : I) (p : P × Stream) (h : p ∈ Good i) : C i p := by
    by_contra hh
    exact h (subset_toMeasurable _ _ hh)
  exact place_typed_paths_via_transfer n κ ρ μ ν O mO dO hO mf mg inv mA mT Yend mY R
    oldOK hcap Good mGood pGood
    (fun i p h => (hC i p h).1)
    (fun i j p h => (hC i p h).2.1 j)
    (fun i j p h => (hC i p h).2.2.1 j)
    (fun i p h => (hC i p h).2.2.2) hn


end InvariantsUniversality.Transport.Transfer


open MeasureTheory Set Filter

namespace InvariantsUniversality.Transport.Transfer


theorem ae_for_each_typed_occurrence {I P W : Type*}
    [MeasurableSpace P] [MeasurableSpace W]
    (n : I → ℕ) (κ : I → Measure P) (ρ : Measure W) [IsFiniteMeasure ρ]
    (O : ∀ i, Fin (n i+1) → P → W)
    (mO : ∀ i j, Measurable (O i j)) (hO : ∀ i j, (κ i).map (O i j) ≤ ρ)
    {Good : W × Stream → Prop} (hg : ∀ᵐ w ∂ρ.prod (fair ℕ), Good w) :
    ∀ i j, ∀ᵐ p ∂(κ i).prod (fair ℕ), Good (typedInput n O i j p) := by
  intro i j
  have hm : ((κ i).prod (fair ℕ)).map (typedInput n O i j) =
      ((κ i).map (O i j)).prod (fair ℕ) := by
    have hh := Measure.map_prod_map (κ i) (fair ℕ) (mO i j)
      (measurable_id : Measurable (id : Stream → Stream))
    rw [Measure.map_id] at hh
    exact hh.symm
  have hAC : ((κ i).prod (fair ℕ)).map (typedInput n O i j) ≪ ρ.prod (fair ℕ) :=
    hm ▸ (Measure.absolutelyContinuous_of_le (hO i j)).prod Measure.AbsolutelyContinuous.rfl
  exact ae_of_ae_map (measurable_typedInput n O mO i j).aemeasurable (hg.filter_mono hAC.ae_le)


end InvariantsUniversality.Transport.Transfer



open Set Filter MeasureTheory
open scoped BigOperators

namespace InvariantsUniversality.Transport.Transfer

private theorem occurrence_tape_pull_ae {P : Type*} [MeasurableSpace P] (κ : Measure P)
    {good : P → Prop} (h : ∀ᵐ p ∂κ, good p) :
    ∀ᵐ q ∂κ.prod (fair ℕ), good q.1 := by
  have hh : (κ.prod (fair ℕ)).map Prod.fst = κ := by
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  exact ae_of_ae_map measurable_fst.aemeasurable (hh.symm ▸ h)


theorem certified_diffuse_typed_path_graph_repair {I K P W B X : Type*}
    [Fintype I] [Finite K] [Nonempty K]
    [MeasurableSpace P] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    [MeasurableEq W]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] [MeasurableEq X] [Nonempty X]
    (n : I → ℕ) (κ : I → Measure P) [∀ i, IsFiniteMeasure (κ i)]
    (ρ : Measure W) [IsFiniteMeasure ρ] (η : Measure B) [IsFiniteMeasure η]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure X)
    (O : ∀ i, Fin (n i+1) → P → W) (mO : ∀ i j, MeasurableEmbedding (O i j))
    (dO : Pairwise (fun a b : Σ i, Fin (n i + 1) =>
      Disjoint (Set.range (O a.1 a.2)) (Set.range (O b.1 b.2))))
    (hO : ∀ i j, (κ i).map (O i j) = ρ.restrict (Set.range (O i j)))
    (J₀ : TransferIso (η.prod (fair ℕ)) μ)
    {Y : W → B × Stream} (hY : MeasurePreserving Y ρ (η.prod (fair ℕ)))
    {A : Set X} (mA : MeasurableSet A) {T : X → X} (mT : Measurable T)
    (Yend : I → P → X) (mYend : ∀ i, Measurable (Yend i))
    (R : Set (X × X)) (oldOK : ∀ x ∈ A, (x,T x) ∈ R)
    (hcap : (partialGraphLaw μ A T).snd + typedTerminal κ Yend ≤ ν)
    (E : K → Set (X × X)) (mE : ∀ e, MeasurableSet (E e))
    (hE : ∀ e, Equivalence (fun x y => (x,y) ∈ E e))
    {c : B × Stream → ℕ} (mc : Measurable c)
    (hDomain : ∀ u v, c u = c v → (J₀.toFun u ∈ A ↔ J₀.toFun v ∈ A))
    {ℓ : W → ℕ} (mℓ : Measurable ℓ)
    (Req : ℕ → Set (B × Stream)) (mReq : ∀ i, MeasurableSet (Req i))
    (hReq : ∀ᵐ w ∂ρ, Y w ∈ Req (ℓ w))
    (hStart : ∀ i, ∀ᵐ p ∂κ i, J₀.toFun (Y (O i 0 p)) ∉ A)
    (hMatched : ∀ i (j : Fin (n i)), ∀ᵐ p ∂κ i, J₀.toFun (Y (O i j.succ p)) ∈ A)
    (hSafe : ∀ i (j : Fin (n i)), ∀ᵐ p ∂κ i,
      let w := O i j.castSucc p
      let w' := O i j.succ p
      ∀ u v : B × Stream, u.1 = (Y w).1 → v.1 = (Y w').1 →
        c u = c (Y w) → c v = c (Y w') →
        u ∈ Req (ℓ w) → v ∈ Req (ℓ w') →
        (∀ e, (J₀.toFun (Y w),T (J₀.toFun (Y w'))) ∉ E e →
          (J₀.toFun u,T (J₀.toFun v)) ∉ E e) →
        (J₀.toFun u,T (J₀.toFun v)) ∈ R)
    (hSafeEnd : ∀ i, ∀ᵐ p ∂κ i,
      let w := O i (Fin.last (n i)) p
      ∀ u : B × Stream, u.1 = (Y w).1 → c u = c (Y w) → u ∈ Req (ℓ w) →
        (∀ e, (J₀.toFun (Y w),Yend i p) ∉ E e →
          (J₀.toFun u,Yend i p) ∉ E e) →
        (J₀.toFun u,Yend i p) ∈ R)
    {k : ℕ} (hn : ∀ i, n i ≤ k) :
    ∃ (A' : Set X) (V : X → X), MeasurableSet A' ∧ Measurable V ∧ A ⊆ A' ∧
      (∀ x ∈ A', (x,V x) ∈ R) ∧
      (partialGraphLaw μ A' V).snd = (partialGraphLaw μ A T).snd + typedTerminal κ Yend ∧
      (partialGraphLaw μ A' V).snd ≤ ν ∧
      (partialGraphLaw μ A' V).real univ = (partialGraphLaw μ A T).real univ +
        ∑ i, (κ i).real univ ∧
      ((partialGraphLaw μ A' V).toSignedMeasure -
        (partialGraphLaw μ A T).toSignedMeasure).totalVariation.real univ ≤
          (2*(k : ℝ)+1) * ((partialGraphLaw μ A' V).real univ -
            (partialGraphLaw μ A T).real univ) := by
  have hdom (i j) : (κ i).map (O i j) ≤ ρ := by rw [hO]; exact Measure.restrict_le_self
  have dAdj (i : I) (j : Fin (n i)) :
      Disjoint (Set.range (O i j.castSucc)) (Set.range (O i j.succ)) :=
    by
      have hne : (⟨i,j.castSucc⟩ : Σ i, Fin (n i+1)) ≠ ⟨i,j.succ⟩ := by
        intro he
        have hh := congrArg (fun q : Σ i, Fin (n i+1) => q.2.val) he
        change j.val = j.val+1 at hh
        omega
      exact @dO ⟨i,j.castSucc⟩ ⟨i,j.succ⟩ hne
  obtain ⟨J,hJ,hPair,hLast⟩ := finite_path_chart_transfer_physical_outputs n κ ρ η O mO dAdj
    hdom hY J₀.preserving.measurable mT E mE hE Yend mYend mc mℓ Req mReq hReq
  let F := J.trans J₀
  have hReg (i j) : ∀ᵐ p ∂(κ i).prod (fair ℕ),
      (J.toFun (O i j p.1,p.2)).1 = (Y (O i j p.1)).1 ∧
        c (J.toFun (O i j p.1,p.2)) = c (Y (O i j p.1)) ∧
        J.toFun (O i j p.1,p.2) ∈ Req (ℓ (O i j p.1)) :=
    ae_for_each_typed_occurrence n κ ρ O (fun i j => (mO i j).measurable) hdom hJ i j
  apply place_ae_typed_paths_via_transfer n κ ρ μ ν O mO dO hO
    F.preserving F.invPreserving.measurable F.leftInv mA mT Yend mYend R oldOK hcap _ _ _ _ hn
  · intro i
    filter_upwards [occurrence_tape_pull_ae (κ i) (hStart i), hReg i 0] with p hp h
    exact fun hp' => hp ((hDomain _ _ h.2.1).1 hp')
  · intro i j
    filter_upwards [occurrence_tape_pull_ae (κ i) (hMatched i j),hReg i j.succ] with p hp h
    exact (hDomain _ _ h.2.1).2 hp
  · intro i j
    filter_upwards [occurrence_tape_pull_ae (κ i) (hSafe i j),hReg i j.castSucc,hReg i j.succ,
      ae_all_iff.2 (hPair i j)] with p h hl hr hp
    exact h _ _ hl.1 hr.1 hl.2.1 hr.2.1 hl.2.2 hr.2.2 hp
  · intro i
    filter_upwards [occurrence_tape_pull_ae (κ i) (hSafeEnd i),hReg i (Fin.last (n i)),
      ae_all_iff.2 (hLast i)] with p h hl hp
    exact h _ hl.1 hl.2.1 hl.2.2 hp


end InvariantsUniversality.Transport.Transfer



open Set Filter MeasureTheory
open scoped Topology

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SharpRepair


theorem analytic_finite_law_borel_selection {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsFiniteMeasure μ] {E : Set (X × Y)} (hE : AnalyticSet E) :
    ∃ f : X → Y, Measurable f ∧ ∀ᵐ x ∂μ, (∃ y, (x,y) ∈ E) → (x,f x) ∈ E := by
  classical
  rw [AnalyticSet] at hE
  rcases hE with rfl | ⟨g,hg,rfl⟩
  · exact ⟨fun _ => Classical.choice ‹Nonempty Y›,measurable_const,ae_of_all _ (by simp)⟩
  let cylinder (n : ℕ) (p : Fin n → ℕ) := {u : ℕ → ℕ | ∀ i : Fin n, u i = p i}
  let C (n : ℕ) (p : Fin n → ℕ) := (Prod.fst ∘ g) '' cylinder n p
  have ha (n : ℕ) (p : Fin n → ℕ) : AnalyticSet (C n p) := by
    have hC : IsClosed (cylinder n p) := by
      rw [show cylinder n p = ⋂ i : Fin n, {u : ℕ → ℕ | u i = p i} by ext u; simp [cylinder]]
      exact isClosed_iInter fun i => isClosed_eq (continuous_apply (i : ℕ)) continuous_const
    exact hC.measurableSet.analyticSet.image_of_continuous (continuous_fst.comp hg)
  have hb (n : ℕ) (p : Fin n → ℕ) :
      ∃ B, MeasurableSet B ∧ ∀ᵐ x ∂μ, x ∈ B ↔ x ∈ C n p := by
    obtain ⟨B,D,mB,_,hBC,hCD,hn⟩ := analytic_borel_core μ (ha n p)
    refine ⟨B,mB,ae_iff.2 (measure_mono_null ?_ hn)⟩
    intro x hx
    classical
    by_cases h : x ∈ B
    · exact (hx ⟨fun _ => hBC h,fun _ => h⟩).elim
    · have hxC : x ∈ C n p := by
        by_contra hC
        exact hx ⟨fun h' => (h h').elim,fun h' => (hC h').elim⟩
      exact ⟨hCD hxC,h⟩
  choose B mB hB using hb
  have hFull : ∀ᵐ x ∂μ, ∀ n p, x ∈ B n p ↔ x ∈ C n p :=
    ae_all_iff.2 fun n => ae_all_iff.2 (hB n)
  let R (n : ℕ) (p : Fin n → ℕ) (x : X) (i : ℕ) :=
    x ∈ B (n+1) (Fin.snoc p i) ∨
      (i = 0 ∧ x ∉ ⋃ j : ℕ, B (n+1) (Fin.snoc p j))
  have hR (n : ℕ) (p : Fin n → ℕ) (x : X) : ∃ i, R n p x i := by
    by_cases h : x ∈ ⋃ j : ℕ, B (n+1) (Fin.snoc p j)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨i,Or.inl hi⟩
    · exact ⟨0,Or.inr ⟨rfl,h⟩⟩
  let next (n : ℕ) (q : X × (Fin n → ℕ)) := Nat.find (hR n q.2 q.1)
  have mNext (n : ℕ) : Measurable (next n) := by
    apply measurable_find
    intro j
    have hset : {q : X × (Fin n → ℕ) | R n q.2 q.1 j} =
        ⋃ p : Fin n → ℕ, {x : X | R n p x j} ×ˢ {p} := by
      ext q
      constructor
      · intro h
        exact mem_iUnion.2 ⟨q.2,h,rfl⟩
      · rintro h
        obtain ⟨p,hx,hp⟩ := mem_iUnion.1 h
        have hp' : q.2 = p := hp
        change R n q.2 q.1 j
        rwa [hp']
    rw [hset]
    apply MeasurableSet.iUnion
    intro p
    refine MeasurableSet.prod ?_ (measurableSet_singleton p)
    by_cases h : j = 0
    · rw [show {x : X | R n p x j} = B (n+1) (Fin.snoc p j) ∪
          (⋃ i : ℕ, B (n+1) (Fin.snoc p i))ᶜ by ext x; simp [R,h]]
      exact (mB (n+1) (Fin.snoc p j)).union
        (MeasurableSet.iUnion fun i : ℕ => mB (n+1) (Fin.snoc p i)).compl
    · rw [show {x : X | R n p x j} = B (n+1) (Fin.snoc p j) by ext x; simp [R,h]]
      exact mB (n+1) (Fin.snoc p j)
  let P : ∀ n : ℕ, X → Fin n → ℕ := fun n =>
    Nat.rec (motive := fun n => X → Fin n → ℕ) (fun _ _ => 0)
      (fun n f x => Fin.snoc (f x) (next n (x,f x))) n
  have mP (n : ℕ) : Measurable (P n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      apply measurable_pi_iff.2
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · change Measurable (fun x => Fin.snoc (α := fun _ => ℕ) (P n x) (next n (x,P n x)) (Fin.last n))
        simp only [Fin.snoc_last]
        exact (mNext n).comp (measurable_id.prodMk ih)
      · change Measurable (fun x => Fin.snoc (α := fun _ => ℕ) (P n x) (next n (x,P n x)) i.castSucc)
        simp only [Fin.snoc_castSucc]
        exact measurable_pi_iff.1 ih i
  let f (x : X) (n : ℕ) := P (n+1) x (Fin.last n)
  have mf : Measurable f := measurable_pi_iff.2 fun n => measurable_pi_iff.1 (mP (n+1)) _
  have heq (x : X) (n : ℕ) : ∀ i : Fin n, P n x i = f x i := by
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      intro i
      refine Fin.lastCases rfl (fun j => ?_) i
      change Fin.snoc (α := fun _ => ℕ) (P n x) (next n (x,P n x)) j.castSucc = f x j.castSucc
      simpa only [Fin.snoc_castSucc,Fin.val_castSucc] using ih j
  refine ⟨fun x => (g (f x)).2, (continuous_snd.comp hg).measurable.comp mf,?_⟩
  filter_upwards [hFull] with x hGood hx
  obtain ⟨y,u,hu⟩ := hx
  have hP (n : ℕ) : x ∈ C n (P n x) := by
    induction n with
    | zero =>
      exact ⟨u,fun i => Fin.elim0 i,congrArg Prod.fst hu⟩
    | succ n ih =>
      obtain ⟨a,ha,hxₐ⟩ := ih
      have hm : x ∈ ⋃ j : ℕ, B (n+1) (Fin.snoc (α := fun _ => ℕ) (P n x) j) := by
        refine mem_iUnion.2 ⟨a n,(hGood _ _).2 ⟨a,?_,hxₐ⟩⟩
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.val_last,Fin.snoc_last]
        · simpa only [Fin.val_castSucc,Fin.snoc_castSucc] using ha j
      have hs : R n (P n x) x (next n (x,P n x)) := Nat.find_spec (hR n (P n x) x)
      change x ∈ C (n+1) (Fin.snoc (α := fun _ => ℕ) (P n x) (next n (x,P n x)))
      exact (hGood _ _).1 (hs.elim id (fun hj => (hj.2 hm).elim))
  have hExists (n : ℕ) : ∃ a : ℕ → ℕ, a ∈ cylinder n (P n x) ∧ (g a).1 = x := hP n
  choose a ha hxₐ using hExists
  have hLim : Tendsto a atTop (𝓝 (f x)) := by
    apply tendsto_pi_nhds.2
    intro j
    apply Tendsto.congr' _ (tendsto_const_nhds : Tendsto (fun _ : ℕ => f x j) atTop (𝓝 (f x j)))
    filter_upwards [eventually_gt_atTop j] with n hn
    exact ((ha n ⟨j,hn⟩).trans (heq x n ⟨j,hn⟩)).symm
  have hg₁ := (continuous_fst.comp hg).tendsto (f x)
  have ha₀ : Tendsto (fun n => (g (a n)).1) atTop (𝓝 x) := by
    simpa only [hxₐ] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
  exact ⟨f x,Prod.ext (tendsto_nhds_unique (hg₁.comp hLim) ha₀) rfl⟩



theorem borel_finite_law_selection {X Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (μ : Measure X) [IsFiniteMeasure μ] {E : Set (X × Y)} (hE : MeasurableSet E) :
    ∃ f : X → Y, Measurable f ∧ ∀ᵐ x ∂μ, (∃ y, (x,y) ∈ E) → (x,f x) ∈ E := by
  let := upgradeStandardBorel X
  let := upgradeStandardBorel Y
  exact analytic_finite_law_borel_selection μ hE.analyticSet


theorem borel_transporter_under_finite_law {P G X : Type*}
    [MeasurableSpace P] [StandardBorelSpace P]
    [MeasurableSpace G] [StandardBorelSpace G] [Nonempty G]
    [MeasurableSpace X] [MeasurableEq X]
    (μ : Measure P) [IsFiniteMeasure μ]
    {x y : P → X} (mx : Measurable x) (my : Measurable y)
    {act : G × X → X} (mact : Measurable act)
    {V : Set (P × G)} (mV : MeasurableSet V) :
    ∃ g : P → G, Measurable g ∧
      ∀ᵐ a ∂μ, (∃ h, (a,h) ∈ V ∧ act (h,x a) = y a) →
        (a,g a) ∈ V ∧ act (g a,x a) = y a := by
  let S : Set (P × G) := {w | w ∈ V ∧ act (w.2,x w.1) = y w.1}
  have mS : MeasurableSet S := mV.inter (measurableSet_eq_fun
    (mact.comp (measurable_snd.prodMk (mx.comp measurable_fst))) (my.comp measurable_fst))
  exact borel_finite_law_selection μ mS


end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped Topology

namespace InvariantsUniversality.Transport.Transfer


theorem basic_two_endpoint_window {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {B : Set (Set G)} (hB : TopologicalSpace.IsTopologicalBasis B)
    {V : Set G} (hV : IsOpen V) {g : G} (hg : g ∈ V) (a b : G) :
    ∃ O ∈ B, ∃ H ∈ B, ∃ A ∈ B, ∃ D ∈ B,
      g ∈ H ∧ a ∈ A ∧ b ∈ D ∧
      (∀ x ∈ O, ∀ y ∈ H, ∀ z ∈ O, x * y * z⁻¹ ∈ V) ∧
      (∀ x ∈ A, ∀ y ∈ A, x * y⁻¹ ∈ O) ∧
      (∀ x ∈ D, ∀ y ∈ D, x * y⁻¹ ∈ O) := by
  let f (p : G × (G × G)) := p.1 * p.2.1 * p.2.2⁻¹
  have mf : Continuous f :=
    (continuous_fst.mul (continuous_fst.comp continuous_snd)).mul
      (continuous_snd.comp continuous_snd).inv
  have hv : V ∈ 𝓝 (f (1,g,1)) := hV.mem_nhds (by simpa [f] using hg)
  obtain ⟨O₁,hO₁,U,hU,hf⟩ := mem_nhds_prod_iff.1 (mf.continuousAt.preimage_mem_nhds hv)
  obtain ⟨H₀,hH₀,O₂,hO₂,hU'⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨O,hOb,hO,hsO⟩ := hB.mem_nhds_iff.1 (inter_mem hO₁ hO₂)
  obtain ⟨H,hHb,hH,hsH⟩ := hB.mem_nhds_iff.1 hH₀
  have hk : ∀ x : G, ∃ N ∈ B, x ∈ N ∧ ∀ u ∈ N, ∀ v ∈ N, u * v⁻¹ ∈ O := by
    intro x
    let f' (z : G × G) := z.1 * z.2⁻¹
    have mf' : Continuous f' := continuous_fst.mul continuous_snd.inv
    have hn : O ∈ 𝓝 (f' (x,x)) := (hB.isOpen hOb).mem_nhds (by simpa [f'] using hO)
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.1 (mf'.continuousAt.preimage_mem_nhds hn)
    obtain ⟨N,hN,hN',hs⟩ := hB.mem_nhds_iff.1 (inter_mem hU hV)
    exact ⟨N,hN,hN',fun u hu v hv => hUV (show (u,v) ∈ U ×ˢ V from ⟨(hs hu).1,(hs hv).2⟩)⟩
  obtain ⟨A,hAb,hA,hAA⟩ := hk a
  obtain ⟨D,hDb,hD,hDD⟩ := hk b
  exact ⟨O,hOb,H,hHb,A,hAb,D,hDb,hH,hA,hD,
    fun x hx y hy z hz => hf (show (x,y,z) ∈ O₁ ×ˢ U from ⟨(hsO hx).1,hU' (show (y,z) ∈ H₀ ×ˢ O₂ from ⟨hsH hy,(hsO hz).2⟩)⟩),hAA,hDD⟩


theorem transfer_two_endpoint_displacement {G X : Type*} [Group G] [MulAction G X]
    {V O H A D : Set G} {g a a' b b' : G} {z w : X}
    (hSafe : ∀ x ∈ O, ∀ y ∈ H, ∀ z ∈ O, x * y * z⁻¹ ∈ V)
    (hA : ∀ x ∈ A, ∀ y ∈ A, x * y⁻¹ ∈ O)
    (hD : ∀ x ∈ D, ∀ y ∈ D, x * y⁻¹ ∈ O)
    (hg : g ∈ H) (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ D) (hb' : b' ∈ D)
    (hOld : g • (a • z) = b • w) :
    ∃ h ∈ V, h • (a' • z) = b' • w := by
  refine ⟨(b' * b⁻¹) * g * (a' * a⁻¹)⁻¹,hSafe _ (hD _ hb' _ hb) _ hg _ (hA _ ha' _ ha),?_⟩
  simp only [mul_smul, mul_inv_rev, inv_inv, inv_smul_smul]
  rw [hOld,inv_smul_smul]



theorem choose_borel_two_endpoint_windows {G P : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableSpace P]
    (V : ℕ → Set G) (hV : ∀ n, IsOpen (V n))
    {oldA oldB oldG : P → G} (mA : Measurable oldA) (mB : Measurable oldB)
    (mG : Measurable oldG) {label : P → ℕ} (mLabel : Measurable label) :
    ∃ U H A D : ℕ → Set G, (∀ k, IsOpen (U k) ∧ IsOpen (H k) ∧ IsOpen (A k) ∧ IsOpen (D k)) ∧
      ∃ req : P → ℕ, Measurable req ∧ ∀ p, oldG p ∈ V (label p) →
      oldG p ∈ H (req p) ∧ oldA p ∈ A (req p) ∧ oldB p ∈ D (req p) ∧
      (∀ x ∈ U (req p), ∀ y ∈ H (req p), ∀ z ∈ U (req p), x * y * z⁻¹ ∈ V (label p)) ∧
      (∀ x ∈ A (req p), ∀ y ∈ A (req p), x * y⁻¹ ∈ U (req p)) ∧
      (∀ x ∈ D (req p), ∀ y ∈ D (req p), x * y⁻¹ ∈ U (req p)) := by
  classical
  obtain ⟨B,hBc,_,hB⟩ := TopologicalSpace.exists_countable_basis G
  have hBn : B.Nonempty := by
    obtain ⟨T,hT,_,_⟩ := hB.mem_nhds_iff.1
      (Filter.univ_mem : (univ : Set G) ∈ 𝓝 (1 : G))
    exact ⟨T,hT⟩
  obtain ⟨B₀,hB₀⟩ := hBc.exists_eq_range hBn
  have hOp (i : ℕ) : IsOpen (B₀ i) := hB.isOpen (hB₀.symm ▸ mem_range_self i)
  let T := ℕ × ℕ × ℕ × ℕ
  obtain ⟨index,hIndex⟩ := (Set.to_countable (univ : Set T)).exists_eq_range univ_nonempty
  let U (k : ℕ) := B₀ (index k).1
  let H (k : ℕ) := B₀ (index k).2.1
  let A (k : ℕ) := B₀ (index k).2.2.1
  let D (k : ℕ) := B₀ (index k).2.2.2
  let Good (n k : ℕ) : Prop :=
    (∀ x ∈ U k, ∀ y ∈ H k, ∀ z ∈ U k, x * y * z⁻¹ ∈ V n) ∧
    (∀ x ∈ A k, ∀ y ∈ A k, x * y⁻¹ ∈ U k) ∧
    (∀ x ∈ D k, ∀ y ∈ D k, x * y⁻¹ ∈ U k)
  let S (k : ℕ) : Set P := {p | oldG p ∈ H k ∧ oldA p ∈ A k ∧ oldB p ∈ D k ∧ Good (label p) k}
  have mS (k : ℕ) : MeasurableSet (S k) := by
    let C : Set ℕ := {n | Good n k}
    have hC : MeasurableSet C := .of_discrete
    exact ((hOp _).measurableSet.preimage mG).inter
      (((hOp _).measurableSet.preimage mA).inter
        (((hOp _).measurableSet.preimage mB).inter (hC.preimage mLabel)))
  have hCover (p : P) (hp : oldG p ∈ V (label p)) : p ∈ ⋃ k, S k := by
    obtain ⟨U',hU,H',hH,A',hA,D',hD,h₁,h₂,h₃,hs⟩ :=
      basic_two_endpoint_window hB (hV (label p)) hp (oldA p) (oldB p)
    rw [hB₀] at hU hH hA hD
    obtain ⟨i,rfl⟩ := hU
    obtain ⟨j,rfl⟩ := hH
    obtain ⟨k,rfl⟩ := hA
    obtain ⟨l,rfl⟩ := hD
    have hi : (i,j,k,l) ∈ Set.range index := hIndex ▸ Set.mem_univ _
    obtain ⟨q,hq⟩ := hi
    refine mem_iUnion.2 ⟨q,?_⟩
    simpa only [S,mem_ofPred_eq,Good,U,H,A,D,hq] using (show
      oldG p ∈ B₀ j ∧ oldA p ∈ B₀ k ∧ oldB p ∈ B₀ l ∧
      (∀ x ∈ B₀ i, ∀ y ∈ B₀ j, ∀ z ∈ B₀ i, x * y * z⁻¹ ∈ V (label p)) ∧
      (∀ x ∈ B₀ k, ∀ y ∈ B₀ k, x * y⁻¹ ∈ B₀ i) ∧
      (∀ x ∈ B₀ l, ∀ y ∈ B₀ l, x * y⁻¹ ∈ B₀ i) from ⟨h₁,h₂,h₃,hs⟩)
  let R (p : P) (k : ℕ) := p ∈ S k ∨ (k = 0 ∧ p ∉ ⋃ k, S k)
  have hR (p : P) : ∃ k, R p k := by
    by_cases h : p ∈ ⋃ k, S k
    · obtain ⟨k,hk⟩ := mem_iUnion.1 h
      exact ⟨k,Or.inl hk⟩
    · exact ⟨0,Or.inr ⟨rfl,h⟩⟩
  refine ⟨U,H,A,D,fun _ => ⟨hOp _,hOp _,hOp _,hOp _⟩,fun p => Nat.find (hR p),?_,?_⟩
  · apply measurable_find
    intro k
    by_cases h : k = 0
    · rw [show {p : P | R p k} = S k ∪ (⋃ k, S k)ᶜ by ext p; simp [R,h]]
      exact (mS k).union (MeasurableSet.iUnion mS).compl
    · rw [show {p : P | R p k} = S k by ext p; simp [R,h]]
      exact mS k
  · intro p hp
    exact (Nat.find_spec (hR p)).elim id (fun h => (h.2 (hCover p hp)).elim)


end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory

namespace InvariantsUniversality.Transport.Transfer


def calibratedOrbitEdge {G X K : Type*} [SMul G X]
    (color : X → ℕ) (V : ℕ → ℕ → Set G) (E : K → Set (X × X))
    (Family : ℕ → ℕ → Set (Set K)) : Set (X × X) :=
  {p | (∃ g ∈ V (color p.1) (color p.2), g • p.1 = p.2) ∧
    {e | p ∉ E e} ∈ Family (color p.1) (color p.2)}

theorem calibratedOrbitEdge_analytic {G X K : Type*} [SMul G X]
    [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [StandardBorelSpace G]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [Finite K]
    {color : X → ℕ} (mc : Measurable color) {V : ℕ → ℕ → Set G}
    (hV : ∀ i j, IsOpen (V i j))
    {E : K → Set (X × X)} (mE : ∀ e, MeasurableSet (E e))
    (Family : ℕ → ℕ → Set (Set K)) (mAct : Measurable (fun p : G × X => p.1 • p.2)) :
    AnalyticSet (calibratedOrbitEdge color V E Family) := by
  classical
  let P (i j : ℕ) : Set (X × X) := {p | color p.1 = i ∧ color p.2 = j}
  have mP (i j : ℕ) : MeasurableSet (P i j) :=
    ((measurableSet_singleton i).preimage (mc.comp measurable_fst)).inter
      ((measurableSet_singleton j).preimage (mc.comp measurable_snd))
  let Q (I : Set K) : Set (X × X) := {p | ∀ e, e ∈ I ↔ p ∉ E e}
  have mQ (I : Set K) : MeasurableSet (Q I) := by
    rw [show Q I = ⋂ e : K, {p : X × X | e ∈ I ↔ p ∉ E e} by ext p; simp [Q]]
    apply MeasurableSet.iInter
    intro e
    by_cases h : e ∈ I
    · rw [show {p : X × X | e ∈ I ↔ p ∉ E e} = (E e)ᶜ by ext p; simp [h]]
      exact (mE e).compl
    · rw [show {p : X × X | e ∈ I ↔ p ∉ E e} = E e by ext p; simp [h]]
      exact mE e
  let S : Set ((X × X) × G) := ⋃ i, ⋃ j, ⋃ I : Set K,
    ((if I ∈ Family i j then P i j ∩ Q I else ∅) ×ˢ V i j)
  have mS : MeasurableSet S := by
    apply MeasurableSet.iUnion
    intro i
    apply MeasurableSet.iUnion
    intro j
    apply MeasurableSet.iUnion
    intro I
    have mI : MeasurableSet (if I ∈ Family i j then P i j ∩ Q I else ∅) := by
      split <;> first | exact (mP i j).inter (mQ I) | exact MeasurableSet.empty
    exact mI.prod (hV i j).measurableSet
  let A : Set ((X × X) × G) := {p | p.2 • p.1.1 = p.1.2}
  have mA : MeasurableSet A :=
    measurableSet_eq_fun (mAct.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
      (measurable_snd.comp measurable_fst)
  have hIm : AnalyticSet (Prod.fst '' (S ∩ A)) :=
    (mS.inter mA).analyticSet_image measurable_fst
  convert hIm using 1
  ext p
  change ((∃ g ∈ V (color p.1) (color p.2), g • p.1 = p.2) ∧
    {e | p ∉ E e} ∈ Family (color p.1) (color p.2)) ↔ _
  constructor
  · rintro ⟨⟨g,hg,hact⟩,hf⟩
    refine ⟨(p,g),⟨?_,hact⟩,rfl⟩
    refine mem_iUnion.2 ⟨color p.1,mem_iUnion.2 ⟨color p.2,
      mem_iUnion.2 ⟨{e | p ∉ E e},?_⟩⟩⟩
    rw [ite_eq_left hf]
    exact ⟨⟨⟨rfl,rfl⟩,fun _ => Iff.rfl⟩,hg⟩
  · rintro ⟨⟨q,g⟩,⟨hs,ha⟩,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.1 hs
    obtain ⟨j,hj⟩ := mem_iUnion.1 hi
    obtain ⟨I,hI⟩ := mem_iUnion.1 hj
    obtain ⟨hc,hg⟩ := hI
    by_cases hF : I ∈ Family i j
    · rw [ite_eq_left hF] at hc
      rcases hc with ⟨⟨h₁,h₂⟩,hI⟩
      rw [h₁,h₂]
      have eI : {e | q ∉ E e} = I := by ext e; exact (hI e).symm
      rw [eI]
      exact ⟨⟨g,hg,ha⟩,hF⟩
    · rw [ite_eq_right hF] at hc
      exact hc.elim

theorem calibratedOrbitEdge_stable {G X K : Type*} [SMul G X]
    (color : X → ℕ) (V : ℕ → ℕ → Set G) (E : K → Set (X × X))
    (Family : ℕ → ℕ → Set (Set K))
    (up : ∀ i j, IsUpperSet (Family i j))
    {x y x' y' : X} (hold : (x,y) ∈ calibratedOrbitEdge color V E Family)
    (hx : color x' = color x) (hy : color y' = color y)
    (hDisp : ∃ g ∈ V (color x) (color y), g • x' = y')
    (hDis : ∀ e, (x,y) ∉ E e → (x',y') ∉ E e) :
    (x',y') ∈ calibratedOrbitEdge color V E Family := by
  change (∃ g ∈ V (color x') (color y'), g • x' = y') ∧
    {e | (x',y') ∉ E e} ∈ Family (color x') (color y')
  rw [hx,hy]
  exact ⟨hDisp,up _ _ (fun _ => hDis _) hold.2⟩


end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped Topology

namespace InvariantsUniversality.Transport.Transfer


theorem calibrated_old_edges_have_borel_windows {G P X K : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace P] [StandardBorelSpace P]
    [MeasurableSpace X] [MeasurableEq X] [MulAction G X]
    (μ : Measure P) [IsFiniteMeasure μ]
    (mAct : Measurable (fun q : G × X => q.1 • q.2))
    {color : X → ℕ} (mc : Measurable color)
    (V : ℕ → ℕ → Set G) (oV : ∀ i j, IsOpen (V i j))
    (E : K → Set (X × X)) (Family : ℕ → ℕ → Set (Set K))
    (hUp : ∀ i j, IsUpperSet (Family i j))
    {x y : P → X} (mx : Measurable x) (my : Measurable y)
    (z w : P → X)
    {a b : P → G} (ma : Measurable a) (mb : Measurable b)
    (hOld : ∀ᵐ p ∂μ, (x p,y p) ∈ calibratedOrbitEdge color V E Family)
    (hCoord : ∀ᵐ p ∂μ, x p = a p • z p ∧ y p = b p • w p) :
    ∃ A D : ℕ → Set G, (∀ n, IsOpen (A n) ∧ IsOpen (D n)) ∧
      ∃ req : P → ℕ, Measurable req ∧
      ∀ᵐ p ∂μ, a p ∈ A (req p) ∧ b p ∈ D (req p) ∧
        ∀ a' ∈ A (req p), ∀ b' ∈ D (req p),
          color (a' • z p) = color (x p) →
          color (b' • w p) = color (y p) →
          (∀ e, (x p,y p) ∉ E e → (a' • z p,b' • w p) ∉ E e) →
          (a' • z p,b' • w p) ∈ calibratedOrbitEdge color V E Family := by
  let code (p : P) := Nat.pair (color (x p)) (color (y p))
  let O (i : ℕ) := V (Nat.unpair i).1 (Nat.unpair i).2
  have nO : ∀ i, IsOpen (O i) := fun _ => oV _ _
  have mN : Measurable code := (measurable_of_countable (fun q : ℕ × ℕ => Nat.pair q.1 q.2)).comp
    ((mc.comp mx).prodMk (mc.comp my))
  let S : Set (P × G) := {p | p.2 ∈ O (code p.1)}
  have mS : MeasurableSet S := by
    rw [show S = ⋃ i : ℕ, (code ⁻¹' {i}) ×ˢ O i by
      ext p
      rw [mem_iUnion]
      constructor
      · intro hp
        exact ⟨code p.1,rfl,hp⟩
      · rintro ⟨i,hi,hs⟩
        have hi' : code p.1 = i := hi
        change p.2 ∈ O (code p.1)
        rwa [hi']]
    exact MeasurableSet.iUnion fun i =>
      ((measurableSet_singleton i).preimage mN).prod (nO i).measurableSet
  obtain ⟨g,mg,hG⟩ := borel_transporter_under_finite_law μ mx my mAct mS
  have hGA : ∀ᵐ p ∂μ, g p ∈ O (code p) ∧ g p • x p = y p := by
    filter_upwards [hG,hOld] with p hg hp
    obtain ⟨g',hV,hg'⟩ := hp.1
    apply hg
    refine ⟨g',?_,hg'⟩
    change g' ∈ O (code p)
    simpa only [O,code,Nat.unpair_pair] using hV
  obtain ⟨U,H,A,D,hOpen,req,mReq,hGood⟩ :=
    choose_borel_two_endpoint_windows O nO ma mb mg mN
  refine ⟨A,D,fun n => ⟨(hOpen n).2.2.1,(hOpen n).2.2.2⟩,req,mReq,?_⟩
  filter_upwards [hGA,hCoord,hOld] with p hg hh hOld
  obtain ⟨hH,hA,hD,hSafe,hAL,hDL⟩ := hGood p hg.1
  refine ⟨hA,hD,fun a' ha' b' hb' hc₁ hc₂ hi => ?_⟩
  have hT : g p • (a p • z p) = b p • w p := by rw [← hh.1,← hh.2,hg.2]
  have hNew := transfer_two_endpoint_displacement hSafe hAL hDL hH hA ha' hD hb' hT
  exact calibratedOrbitEdge_stable color V E Family hUp hOld hc₁ hc₂
    (by simpa only [O,code,Nat.unpair_pair] using hNew) hi


end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory

namespace InvariantsUniversality.Transport.Transfer


theorem borel_chart_source_target_coordinates {G P X : Type*}
    [Group G] [MulAction G X]
    [MeasurableSpace G] [StandardBorelSpace G]
    [MeasurableSpace P] [StandardBorelSpace P]
    [MeasurableSpace X] [MeasurableEq X]
    (mAct : Measurable (fun w : G × X => w.1 • w.2))
    (ξ : Measure P) [IsFiniteMeasure ξ]
    {ref read : P → X} (mRef : Measurable ref) (mRead : Measurable read)
    {A : Set X} {T : X → X} (mT : Measurable T)
    (hRef : ∀ᵐ p ∂ξ, ∃ g : G, g • ref p = read p)
    (hOld : ∀ x ∈ A, ∃ g : G, g • x = T x) :
    ∃ a b : P → G, Measurable a ∧ Measurable b ∧
      ∀ᵐ p ∂ξ, read p = a p • ref p ∧ (read p ∈ A → T (read p) = b p • ref p) := by
  obtain ⟨a,ma,ha⟩ := borel_transporter_under_finite_law ξ mRef mRead mAct
    (V := univ) MeasurableSet.univ
  obtain ⟨b,mb,hb⟩ := borel_transporter_under_finite_law ξ mRef (mT.comp mRead) mAct
    (V := univ) MeasurableSet.univ
  refine ⟨a,b,ma,mb,?_⟩
  filter_upwards [ha,hb,hRef] with p ha hb hp
  obtain ⟨g,hg⟩ := hp
  have h : a p • ref p = read p := (ha ⟨g,mem_univ _,hg⟩).2
  refine ⟨h.symm,fun hp => (hb ?_).2.symm⟩
  obtain ⟨k,hk⟩ := hOld _ hp
  exact ⟨k*a p,mem_univ _,by simp only [mul_smul,h,hk,Function.comp_apply]⟩


end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped BigOperators

namespace InvariantsUniversality.Transport.Transfer


theorem compile_disjoint_occurrence_requests {T P W X : Type*} [Fintype T]
    [MeasurableSpace P] [MeasurableSpace W] [MeasurableSpace X]
    (ρ : Measure W) (κ : T → Measure P)
    (place : T → P → W) (mPlace : ∀ t, MeasurableEmbedding (place t))
    (dPlace : Pairwise (fun t u => Disjoint (Set.range (place t)) (Set.range (place u))))
    (hPlace : ∀ t, (κ t).map (place t) = ρ.restrict (Set.range (place t)))
    {Y : W → X} (mY : Measurable Y)
    (L R : ℕ → Set X) (mL : ∀ n, MeasurableSet (L n)) (mR : ∀ n, MeasurableSet (R n))
    {ℓ r : T → P → ℕ} (mℓ : ∀ t, Measurable (ℓ t)) (mr : ∀ t, Measurable (r t))
    (hOld : ∀ t, ∀ᵐ p ∂κ t, Y (place t p) ∈ L (ℓ t p) ∧ Y (place t p) ∈ R (r t p)) :
    ∃ code : W → ℕ, ∃ Request : ℕ → Set X, Measurable code ∧
      (∀ n, MeasurableSet (Request n)) ∧ (∀ᵐ w ∂ρ, Y w ∈ Request (code w)) ∧
      ∀ t p, Request (code (place t p)) = L (ℓ t p) ∩ R (r t p) := by
  classical
  let S (t : T) := Set.range (place t)
  let N (t : T) (p : P) := Nat.pair (ℓ t p) (r t p) + 1
  let C (t : T) : W → ℕ := Function.extend (place t) (N t) (fun _ => 0)
  let code (w : W) := ∑ t : T, C t w
  let Request : ℕ → Set X
    | 0 => univ
    | k+1 => L (Nat.unpair k).1 ∩ R (Nat.unpair k).2
  have mN (t : T) : Measurable (N t) := by
    have mPair : Measurable (fun v : ℕ × ℕ => Nat.pair v.1 v.2 + 1) :=
      measurable_of_countable _
    exact mPair.comp ((mℓ t).prodMk (mr t))
  have mCode : Measurable code := Finset.measurable_sum _ fun t _ =>
    (mPlace t).measurable_extend (mN t) measurable_const
  have mReq (a : ℕ) : MeasurableSet (Request a) := by
    cases a with
    | zero => exact MeasurableSet.univ
    | succ k => exact (mL _).inter (mR _)
  have hCzero (t : T) (w : W) (hw : w ∉ S t) : C t w = 0 :=
    Function.extend_apply' (N t) (fun _ => 0) w hw
  have hCode (t : T) (p : P) : code (place t p) = N t p := by
    unfold code
    rw [Finset.sum_eq_single t]
    · exact (mPlace t).injective.extend_apply _ _ p
    · intro b _ hbt
      apply hCzero
      exact fun hb => disjoint_left.1 (dPlace hbt) hb (mem_range_self p)
    · simp
  have hRequest (t : T) (p : P) : Request (code (place t p)) = L (ℓ t p) ∩ R (r t p) := by
    rw [hCode]
    simp only [N,Request,Nat.unpair_pair]
  have mEval : MeasurableSet {w | Y w ∈ Request (code w)} := by
    rw [show {w | Y w ∈ Request (code w)} =
      ⋃ j : ℕ, (code ⁻¹' {j}) ∩ Y ⁻¹' Request j by
        ext w
        constructor
        · intro hw
          exact mem_iUnion.2 ⟨code w,rfl,hw⟩
        · intro hw
          obtain ⟨j,h1,h2⟩ := mem_iUnion.1 hw
          have h1' : code w = j := h1
          change Y w ∈ Request (code w)
          rwa [h1']]
    exact MeasurableSet.iUnion fun j =>
      ((measurableSet_singleton j).preimage mCode).inter ((mReq j).preimage mY)
  have hR (t : T) : ∀ᵐ w ∂ρ, w ∈ S t → Y w ∈ Request (code w) := by
    apply (ae_restrict_iff' (mPlace t).measurableSet_range).1
    rw [← hPlace]
    apply (ae_map_iff (mPlace t).measurable.aemeasurable mEval).2
    exact (hOld t).mono fun p hp => by rwa [hRequest]
  refine ⟨code,Request,mCode,mReq,?_,hRequest⟩
  filter_upwards [ae_all_iff.2 hR] with w hw
  by_cases h : ∃ t, w ∈ S t
  · obtain ⟨t,ht⟩ := h
    exact hw t ht
  · have hh : code w = 0 := Finset.sum_eq_zero fun t _ => hCzero t w (fun ht => h ⟨t,ht⟩)
    rw [hh]
    exact mem_univ _


end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped BigOperators ENNReal

namespace InvariantsUniversality.Transport.Transfer

def nextPathSlot {n : ℕ} (i : Fin (n+1)) : Option (Fin (n+1)) :=
  if h : i.val < n then some ⟨i.val+1,Nat.succ_lt_succ h⟩ else none

def priorPathSlot {n : ℕ} (i : Fin (n+1)) : Option (Fin (n+1)) :=
  if 0 < i.val then some ⟨i.val-1,(Nat.sub_le _ _).trans_lt i.isLt⟩ else none

theorem nextPathSlot_castSucc {n : ℕ} (i : Fin n) :
    nextPathSlot i.castSucc = some i.succ := by simp [nextPathSlot,i.isLt,Fin.succ]

theorem nextPathSlot_last (n : ℕ) : nextPathSlot (Fin.last n) = none := by simp [nextPathSlot]

theorem priorPathSlot_succ {n : ℕ} (i : Fin n) :
    priorPathSlot i.succ = some i.castSucc := by
  have hpos : 0 < i.succ.val := Nat.succ_pos _
  rw [priorPathSlot,ite_eq_left hpos]
  exact congrArg some (Fin.ext (by change i.val+1-1 = i.val; omega))

theorem next_of_priorPathSlot {n : ℕ} {i j : Fin (n+1)} (h : priorPathSlot i = some j) :
    nextPathSlot j = some i := by
  unfold priorPathSlot at h
  split at h
  · rename_i hp
    have he : j.val = i.val-1 := congrArg Fin.val (Option.some.inj h).symm
    have hj : j.val < n := by omega
    unfold nextPathSlot
    rw [dite_eq_left hj]
    congr 1
    exact Fin.ext (by change j.val+1 = i.val; omega)
  · contradiction

theorem priorPathSlot_pos {n : ℕ} {i j : Fin (n+1)} (h : priorPathSlot i = some j) :
    0 < i.val := by
  by_contra hh
  rw [priorPathSlot,ite_eq_right hh] at h
  contradiction

noncomputable def sourceRepairColor {X : Type*} (A : Set X)
    (color : X → ℕ) (T : X → X) (x : X) : ℕ := by
  classical
  exact Nat.pair (if x ∈ A then 1 else 0) (Nat.pair (color x) (color (T x)))

theorem measurable_sourceRepairColor {X : Type*} [MeasurableSpace X]
    {A : Set X} (mA : MeasurableSet A) {color : X → ℕ} (mc : Measurable color)
    {T : X → X} (mT : Measurable T) : Measurable (sourceRepairColor A color T) := by
  classical
  have mf : Measurable (fun x : X => if x ∈ A then (1 : ℕ) else 0) :=
    Measurable.ite mA measurable_const measurable_const
  have mp : Measurable (fun q : ℕ × ℕ => Nat.pair q.1 q.2) := measurable_of_countable _
  exact mp.comp (mf.prodMk (mp.comp (mc.prodMk (mc.comp mT))))

theorem sourceRepairColor_retains {X : Type*} {A : Set X} {color : X → ℕ}
    {T : X → X} {x y : X} (h : sourceRepairColor A color T x = sourceRepairColor A color T y) :
    (x ∈ A ↔ y ∈ A) ∧ color x = color y ∧ color (T x) = color (T y) := by
  classical
  have hh := congrArg Nat.unpair h
  simp only [sourceRepairColor,Nat.unpair_pair] at hh
  have hp := congrArg Prod.fst hh
  have hq := congrArg Nat.unpair (congrArg Prod.snd hh)
  simp only [Nat.unpair_pair] at hq
  refine ⟨?_,congrArg Prod.fst hq,congrArg Prod.snd hq⟩
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp_all


theorem calibrated_diffuse_chart_path_repair {G I K P W B X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [Fintype I] [Finite K] [Nonempty K]
    [MeasurableSpace P] [StandardBorelSpace P]
    [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W] [MeasurableEq W]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    [MeasurableSpace X] [MeasurableSpace.CountablyGenerated X] [MeasurableEq X] [Nonempty X]
    [MulAction G X] (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (n : I → ℕ) (κ : I → Measure P) [∀ i, IsFiniteMeasure (κ i)]
    (ρ : Measure W) [IsFiniteMeasure ρ] (η : Measure B) [IsFiniteMeasure η]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure X)
    (O : ∀ i, Fin (n i+1) → P → W) (mO : ∀ i j, MeasurableEmbedding (O i j))
    (dO : Pairwise (fun a b : Σ i, Fin (n i + 1) =>
      Disjoint (Set.range (O a.1 a.2)) (Set.range (O b.1 b.2))))
    (hO : ∀ i j, (κ i).map (O i j) = ρ.restrict (Set.range (O i j)))
    (J₀ : TransferIso (η.prod (fair ℕ)) μ) {ref : B → X} (mRef : Measurable ref)
    (hRef : ∀ z, ∃ g : G, g • ref z.1 = J₀.toFun z)
    {Y : W → B × Stream} (hY : MeasurePreserving Y ρ (η.prod (fair ℕ)))
    {A : Set X} (mA : MeasurableSet A) {T : X → X} (mT : Measurable T)
    (Yend : I → P → X) (mYend : ∀ i, Measurable (Yend i))
    (hcap : (partialGraphLaw μ A T).snd + typedTerminal κ Yend ≤ ν)
    {color : X → ℕ} (mc : Measurable color)
    (V : ℕ → ℕ → Set G) (oV : ∀ i j, IsOpen (V i j))
    (E : K → Set (X × X)) (mE : ∀ e, MeasurableSet (E e))
    (hE : ∀ e, Equivalence (fun x y => (x,y) ∈ E e))
    (Family : ℕ → ℕ → Set (Set K)) (hUp : ∀ i j, IsUpperSet (Family i j))
    (oldOK : ∀ x ∈ A, (x,T x) ∈ calibratedOrbitEdge color V E Family)
    (hStart : ∀ i, ∀ᵐ p ∂κ i, J₀.toFun (Y (O i 0 p)) ∉ A)
    (hMatched : ∀ i (j : Fin (n i+1)), 0 < j.val →
      ∀ᵐ p ∂κ i, J₀.toFun (Y (O i j p)) ∈ A)
    (hOld : ∀ i (j : Fin (n i+1)), ∀ᵐ p ∂κ i,
      (J₀.toFun (Y (O i j p)), (nextPathSlot j).elim (Yend i p)
        (fun s => T (J₀.toFun (Y (O i s p))))) ∈ calibratedOrbitEdge color V E Family)
    {k : ℕ} (hn : ∀ i, n i ≤ k) :
    ∃ (A' : Set X) (V' : X → X), MeasurableSet A' ∧ Measurable V' ∧ A ⊆ A' ∧
      (∀ x ∈ A', (x,V' x) ∈ calibratedOrbitEdge color V E Family) ∧
      (partialGraphLaw μ A' V').snd = (partialGraphLaw μ A T).snd + typedTerminal κ Yend ∧
      (partialGraphLaw μ A' V').snd ≤ ν ∧
      (partialGraphLaw μ A' V').real univ = (partialGraphLaw μ A T).real univ +
        ∑ i, (κ i).real univ ∧
      ((partialGraphLaw μ A' V').toSignedMeasure -
        (partialGraphLaw μ A T).toSignedMeasure).totalVariation.real univ ≤
          (2*(k : ℝ)+1) * ((partialGraphLaw μ A' V').real univ -
            (partialGraphLaw μ A T).real univ) := by
  classical
  let Slot := Σ i : I, Fin (n i+1)
  let slot (i : I) (j : Fin (n i+1)) : Slot := ⟨i,j⟩
  let Z := B × Stream
  let read := J₀.toFun
  let r (z : Z) := ref z.1
  have mR : Measurable r := mRef.comp measurable_fst
  obtain ⟨a,b,ma,mb,hCoord⟩ := borel_chart_source_target_coordinates mAct
    (η.prod (fair ℕ)) mR J₀.preserving.measurable mT (ae_of_all _ hRef)
    (fun x hx => ⟨(oldOK x hx).1.choose,(oldOK x hx).1.choose_spec.2⟩)
  let z (i : I) (j : Fin (n i+1)) (p : P) : Z := Y (O i j p)
  have mz (i j) : Measurable (z i j) := hY.measurable.comp (mO i j).measurable
  have hPos (i j) : ∀ᵐ p ∂κ i,
      read (z i j p) = a (z i j p) • r (z i j p) ∧
        (read (z i j p) ∈ A → T (read (z i j p)) = b (z i j p) • r (z i j p)) := by
    have hh : ∀ᵐ w ∂ρ, read (Y w) = a (Y w) • r (Y w) ∧
        (read (Y w) ∈ A → T (read (Y w)) = b (Y w) • r (Y w)) :=
      ae_transport_preserving hY hCoord
    have hle : (κ i).map (O i j) ≤ ρ := (hO i j).trans_le Measure.restrict_le_self
    exact ae_of_ae_map (mO i j).measurable.aemeasurable
      (hh.filter_mono (Measure.absolutelyContinuous_of_le hle).ae_le)
  let rightX (t : Slot) (p : P) :=
    (nextPathSlot t.2).elim (Yend t.1 p) (fun j => T (read (z t.1 j p)))
  let rightRef (t : Slot) (p : P) :=
    (nextPathSlot t.2).elim (Yend t.1 p) (fun j => r (z t.1 j p))
  let rightG (t : Slot) (p : P) :=
    (nextPathSlot t.2).elim 1 (fun j => b (z t.1 j p))
  have rightX_m (t : Slot) : Measurable (rightX t) := by
    unfold rightX
    cases nextPathSlot t.2 with
    | none => exact mYend t.1
    | some j => exact mT.comp (J₀.preserving.measurable.comp (mz t.1 j))
  have rightG_m (t : Slot) : Measurable (rightG t) := by
    unfold rightG
    cases nextPathSlot t.2 with
    | none => exact measurable_const
    | some j => exact mb.comp (mz t.1 j)
  have hBoth (t : Slot) : ∀ᵐ p ∂κ t.1,
      read (z t.1 t.2 p) = a (z t.1 t.2 p) • r (z t.1 t.2 p) ∧
      rightX t p = rightG t p • rightRef t p := by
    cases hNext : nextPathSlot t.2 with
    | none =>
      exact (hPos t.1 t.2).mono fun p hp => ⟨hp.1,by simp [rightX,rightG,rightRef,hNext]⟩
    | some j =>
      have hp : 0 < j.val := by
        unfold nextPathSlot at hNext
        split at hNext
        · have hh := congrArg Fin.val (Option.some.inj hNext)
          change t.2.val+1 = j.val at hh
          omega
        · contradiction
      filter_upwards [hPos t.1 t.2,hPos t.1 j,hMatched t.1 j hp] with p h₁ h₂ hm
      exact ⟨h₁.1,by simpa only [rightX,rightG,rightRef,hNext,Option.elim] using h₂.2 hm⟩
  have hWin (t : Slot) := calibrated_old_edges_have_borel_windows (κ t.1) mAct mc V oV E
    Family hUp (J₀.preserving.measurable.comp (mz t.1 t.2)) (rightX_m t)
    (fun p => r (z t.1 t.2 p)) (rightRef t) (ma.comp (mz t.1 t.2)) (rightG_m t)
    (hOld t.1 t.2) (hBoth t)
  choose L D hOpen idx mIdx hGood using hWin
  let Code := Slot × ℕ
  let cEnc : Encodable Code := Encodable.ofCountable Code
  let leftSet (n : ℕ) : Set Z :=
    (Encodable.decode (α := Code) n).elim univ fun c =>
      {u | a u ∈ L c.1 c.2 ∧ read u = a u • r u}
  let rightSet : ℕ → Set Z
    | 0 => univ
    | n+1 => (Encodable.decode (α := Code) n).elim univ fun c =>
      {u | b u ∈ D c.1 c.2 ∧ T (read u) = b u • r u}
  have mLeft (i : ℕ) : MeasurableSet (leftSet i) := by
    unfold leftSet
    cases Encodable.decode (α := Code) i with
    | none => exact MeasurableSet.univ
    | some q =>
      exact MeasurableSet.inter ((hOpen q.1 q.2).1.measurableSet.preimage ma)
        (measurableSet_eq_fun J₀.preserving.measurable (mAct.comp (ma.prodMk mR)))
  have mRight (i : ℕ) : MeasurableSet (rightSet i) := by
    cases i with
    | zero => exact MeasurableSet.univ
    | succ i =>
      change MeasurableSet ((Encodable.decode (α := Code) i).elim univ
        fun c => {u : Z | b u ∈ D c.1 c.2 ∧ T (read u) = b u • r u})
      cases Encodable.decode (α := Code) i with
      | none => exact MeasurableSet.univ
      | some q =>
        exact MeasurableSet.inter ((hOpen q.1 q.2).2.measurableSet.preimage mb)
          (measurableSet_eq_fun (mT.comp J₀.preserving.measurable) (mAct.comp (mb.prodMk mR)))
  let leftCode (t : Slot) (p : P) := Encodable.encode (α := Code) (t,idx t p)
  let rightCode (t : Slot) (p : P) := (priorPathSlot t.2).elim 0
    (fun j => Encodable.encode (α := Code) (slot t.1 j,idx (slot t.1 j) p) + 1)
  have mlc (t : Slot) : Measurable (leftCode t) :=
    (measurable_of_countable (fun j : ℕ => Encodable.encode (α := Code) (t,j))).comp (mIdx t)
  have mrc (t : Slot) : Measurable (rightCode t) := by
    unfold rightCode
    cases priorPathSlot t.2 with
    | none => exact measurable_const
    | some j =>
      have hm : Measurable (fun k : ℕ => Encodable.encode (α := Code) (slot t.1 j,k)+1) :=
        measurable_of_countable _
      exact hm.comp (mIdx (slot t.1 j))
  have hLeft (t : Slot) (p : P) : leftSet (leftCode t p) =
      {u | a u ∈ L t (idx t p) ∧ read u = a u • r u} := by
    simp only [leftSet,leftCode,Encodable.encodek,Option.elim]; rfl
  have hRight (t : Slot) (p : P) (j : Fin (n t.1+1)) (h : priorPathSlot t.2 = some j) :
      rightSet (rightCode t p) =
        {u | b u ∈ D (slot t.1 j) (idx (slot t.1 j) p) ∧ T (read u) = b u • r u} := by
    simp only [rightCode,h,Option.elim,rightSet,Encodable.encodek]; rfl
  have hOldReq (t : Slot) : ∀ᵐ p ∂κ t.1, z t.1 t.2 p ∈ leftSet (leftCode t p) ∧
      z t.1 t.2 p ∈ rightSet (rightCode t p) := by
    cases hPrev : priorPathSlot t.2 with
    | none =>
      filter_upwards [hGood t,hPos t.1 t.2] with p hl hc
      rw [hLeft]
      exact ⟨⟨hl.1,hc.1⟩,by simp [rightCode,rightSet,hPrev]⟩
    | some j =>
      have hNext : nextPathSlot j = some t.2 := next_of_priorPathSlot hPrev
      have hPositive : 0 < t.2.val := priorPathSlot_pos hPrev
      filter_upwards [hGood t,hGood (slot t.1 j),hPos t.1 t.2,hMatched t.1 t.2 hPositive] with
        p hl hr hc hM
      rw [hLeft,hRight t p j hPrev]
      exact ⟨⟨hl.1,hc.1⟩,
        ⟨by simpa only [rightG,slot,hNext,Option.elim] using hr.2.1,hc.2 hM⟩⟩
  obtain ⟨lab,Menu,mLab,mMenu,hMenu,hMenuEq⟩ := compile_disjoint_occurrence_requests ρ
    (fun t : Slot => κ t.1) (fun t => O t.1 t.2) (fun t => mO t.1 t.2) dO
    (fun t => hO t.1 t.2) hY.measurable leftSet rightSet mLeft mRight mlc mrc hOldReq
  let c := sourceRepairColor A color T ∘ read
  have cM : Measurable c := (measurable_sourceRepairColor mA mc mT).comp J₀.preserving.measurable
  refine certified_diffuse_typed_path_graph_repair n κ ρ η μ ν O mO dO hO J₀ hY
    mA mT Yend mYend _ oldOK hcap E mE hE cM
    (fun _ _ h => (sourceRepairColor_retains h).1)
    mLab Menu mMenu hMenu hStart (fun i j => hMatched i j.succ (Nat.succ_pos _)) ?_ ?_ hn
  · intro i j
    let t := slot i j.castSucc
    filter_upwards [hGood t] with p hp
    dsimp only
    intro u v hu hv hc₁ hc₂ hm₁ hm₂ hDis
    have hmL := hm₁
    have hmR := hm₂
    change u ∈ Menu (lab (O t.1 t.2 p)) at hmL
    rw [hMenuEq t p,hLeft] at hmL
    rw [hMenuEq (slot i j.succ) p,hRight (slot i j.succ) p j.castSucc (priorPathSlot_succ j)] at hmR
    have l := hmL.1
    have q := hmR.2
    have p₁ : J₀.toFun u = a u • r (z i j.castSucc p) := by
      have h := l.2
      change read u = a u • ref (z i j.castSucc p).1
      rwa [← hu]
    have p₂ : T (J₀.toFun v) = b v • r (z i j.succ p) := by
      have h := q.2
      change T (read v) = b v • ref (z i j.succ p).1
      rwa [← hv]
    have hNext : nextPathSlot t.2 = some j.succ := nextPathSlot_castSucc j
    have hX : rightX t p = T (read (z i j.succ p)) := by simp only [rightX,hNext,Option.elim]; rfl
    have hR : rightRef t p = r (z i j.succ p) := by simp only [rightRef,hNext,Option.elim]; rfl
    have hq := hp.2.2 (a u) l.1 (b v) q.1
    rw [hX,hR,← p₁,← p₂] at hq
    exact hq (sourceRepairColor_retains hc₁).2.1 (sourceRepairColor_retains hc₂).2.2 hDis
  · intro i
    let t := slot i (Fin.last (n i))
    filter_upwards [hGood t] with p hp
    dsimp only
    intro u hu hc hm hDis
    change u ∈ Menu (lab (O t.1 t.2 p)) at hm
    rw [hMenuEq t p,hLeft] at hm
    have hNext : nextPathSlot t.2 = none := nextPathSlot_last (n i)
    have hX : rightX t p = Yend i p := by simp only [rightX,hNext,Option.elim]; rfl
    have hR : rightRef t p = Yend i p := by simp only [rightRef,hNext,Option.elim]; rfl
    have hOne : (1 : G) ∈ D t (idx t p) := by
      simpa only [rightG,hNext,Option.elim] using hp.2.1
    have hq := hp.2.2 (a u) hm.1.1 1 hOne
    rw [hX,hR,one_smul] at hq
    have p₁ : J₀.toFun u = a u • r (z i (Fin.last (n i)) p) := by
      have h := hm.1.2
      change read u = a u • ref (z i (Fin.last (n i)) p).1
      rwa [← hu]
    rw [← p₁] at hq
    exact hq (sourceRepairColor_retains hc).2.1 rfl hDis

#print axioms calibrated_diffuse_chart_path_repair

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SharpRepair

abbrev PaddedPhysicalPath (X Y : Type*) := (ℕ → X) × (ℕ → Y)

def padPhysicalPath {X Y : Type*} (n : ℕ)
    (w : (Fin (n+1) → X) × (Fin (n+1) → Y)) : PaddedPhysicalPath X Y :=
  (fun i => if hi : i < n+1 then w.1 ⟨i,hi⟩ else w.1 0,
    fun i => if hi : i < n+1 then w.2 ⟨i,hi⟩ else w.2 0)

theorem measurable_padPhysicalPath {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (n : ℕ) : Measurable (padPhysicalPath (X:=X) (Y:=Y) n) := by
  apply Measurable.prodMk
  · apply measurable_pi_iff.2
    intro i
    change Measurable (fun w : (Fin (n+1) → X) × (Fin (n+1) → Y) =>
      if hi : i < n+1 then w.1 ⟨i,hi⟩ else w.1 0)
    by_cases h : i < n+1
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [dite_eq_right h]
      exact (measurable_pi_apply _).comp measurable_fst
  · apply measurable_pi_iff.2
    intro i
    change Measurable (fun w : (Fin (n+1) → X) × (Fin (n+1) → Y) =>
      if hi : i < n+1 then w.2 ⟨i,hi⟩ else w.2 0)
    by_cases h : i < n+1
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply _).comp measurable_snd
    · simp only [dite_eq_right h]
      exact (measurable_pi_apply _).comp measurable_snd

noncomputable def finitePaddedPathBank {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (C : PhysicalPathBank X Y) (k : ℕ) (i : Fin (k+1)) : Measure (PaddedPhysicalPath X Y) :=
  (C i).map (padPhysicalPath i)

private theorem finite_cut_sum {X : Type*} [MeasurableSpace X] {k : ℕ}
    (m : ℕ → Measure X) (h : ∀ n, k < n → m n = 0) :
    Measure.sum m = ∑ i : Fin (k+1), m i := by
  ext S mS
  rw [Measure.sum_apply _ mS,Measure.finsetSum_apply]
  rw [Fin.sum_univ_eq_sum_range (fun n => m n S) (k+1)]
  exact tsum_eq_sum (s := Finset.range (k+1)) (fun n hn => by
    rw [h n (Nat.lt_of_succ_le (Nat.le_of_not_gt (fun ht => hn (Finset.mem_range.2 ht))))]; simp)
  

theorem finite_padded_physical_path_budget {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (C : PhysicalPathBank X Y) (k : ℕ) (hCut : ∀ n, k < n → C n = 0) :
    (∑ i : Fin (k+1), ∑ j : Fin (i.val+1),
      (finitePaddedPathBank C k i).map (fun w => w.1 j.val)) = (pathForwardLaw C).fst ∧
    (∑ i : Fin (k+1),
      (finitePaddedPathBank C k i).map (fun w => w.2 i.val)) = pathEndLaw C ∧
    (∑ i : Fin (k+1), finitePaddedPathBank C k i univ) = pathStartLaw C univ := by
  let F (n : ℕ) : Measure (X × Y) := ∑ j : Fin (n+1), (C n).map (fun w => (w.1 j,w.2 j))
  let E (n : ℕ) : Measure Y := (C n).map (fun w => w.2 (Fin.last n))
  let S (n : ℕ) : Measure X := (C n).map (fun w => w.1 0)
  have hF := finite_cut_sum F (k:=k) (fun n hn => by simp [F,hCut n hn])
  have hE := finite_cut_sum E (k:=k) (fun n hn => by simp [E,hCut n hn])
  have hS := finite_cut_sum S (k:=k) (fun n hn => by simp [S,hCut n hn])
  constructor
  · change _ = (Measure.sum F).fst
    rw [hF]
    ext B mB
    rw [Measure.fst_apply mB,Measure.finsetSum_apply,Measure.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.finsetSum_apply,Measure.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro j _
    have h₁ : Measurable (fun w : PaddedPhysicalPath X Y => w.1 j.val) :=
      (measurable_pi_apply _).comp measurable_fst
    have h₂ : Measurable (fun w : (Fin (i.val+1) → X) × (Fin (i.val+1) → Y) => (w.1 j,w.2 j)) :=
      ((measurable_pi_apply _).comp measurable_fst).prodMk
        ((measurable_pi_apply _).comp measurable_snd)
    rw [finitePaddedPathBank,Measure.map_map h₁ (measurable_padPhysicalPath _),
      Measure.map_apply (h₁.comp (measurable_padPhysicalPath _)) mB,
      Measure.map_apply h₂ (mB.preimage measurable_fst)]
    congr 1
    ext w
    simp [Function.comp_def,padPhysicalPath,Nat.lt_succ_iff.mp j.isLt]
  constructor
  · change _ = Measure.sum E
    rw [hE]
    apply Finset.sum_congr rfl
    intro i _
    have hm : Measurable (fun w : PaddedPhysicalPath X Y => w.2 i.val) :=
      (measurable_pi_apply _).comp measurable_snd
    rw [finitePaddedPathBank,Measure.map_map hm (measurable_padPhysicalPath _)]
    congr 1
    funext w
    simp [padPhysicalPath,Fin.last]
  · have hh := congrArg (fun m : Measure X => m univ) hS
    change _ = (Measure.sum S) univ
    rw [hh,Measure.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro i _
    have hm : Measurable (fun w : (Fin (i.val+1) → X) × (Fin (i.val+1) → Y) => w.1 0) :=
      (measurable_pi_apply _).comp measurable_fst
    change ((C i).map (padPhysicalPath i)) univ = ((C i).map (fun w => w.1 0)) univ
    rw [Measure.map_apply (measurable_padPhysicalPath _) MeasurableSet.univ,
      Measure.map_apply hm MeasurableSet.univ,preimage_univ,preimage_univ]


theorem physical_backwards_are_old_graph {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    (C : PhysicalPathBank X Y) (μ : Measure X)
    {A : Set X} (mA : MeasurableSet A) {T : X → Y} (mT : Measurable T)
    (hBack : ∀ n (j : Fin n), (C n).map (fun w => (w.1 j.succ,w.2 j.castSucc)) ≤
      (μ.restrict A).map (fun x => (x,T x))) :
    ∀ n (j : Fin n), ∀ᵐ w ∂C n, w.1 j.succ ∈ A ∧ w.2 j.castSucc = T (w.1 j.succ) := by
  intro n j
  have hold : ∀ᵐ w ∂(μ.restrict A).map (fun x => (x,T x)), w.1 ∈ A ∧ w.2 = T w.1 := by
    have m : MeasurableSet {w : X × Y | w.1 ∈ A ∧ w.2 = T w.1} :=
      (mA.preimage measurable_fst).inter (measurableSet_eq_fun measurable_snd (mT.comp measurable_fst))
    exact (ae_map_iff (measurable_id.prodMk mT).aemeasurable m).2
      ((ae_restrict_mem mA).mono fun _ hx => ⟨hx,rfl⟩)
  have hm : Measurable (fun w : (Fin (n+1) → X) × (Fin (n+1) → Y) =>
      (w.1 j.succ,w.2 j.castSucc)) :=
    ((measurable_pi_apply j.succ).comp measurable_fst).prodMk
      ((measurable_pi_apply j.castSucc).comp measurable_snd)
  exact ae_of_ae_map hm.aemeasurable (hold.filter_mono
    (Measure.absolutelyContinuous_of_le (hBack n j)).ae_le)



theorem finite_padded_old_graph_budgets {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (C : PhysicalPathBank X Y) (k : ℕ) (hCut : ∀ n, k < n → C n = 0)
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y)
    {A : Set X} (mA : MeasurableSet A) {T : X → Y} (mT : Measurable T)
    (hS : pathStartLaw C ≤ μ - ((μ.restrict A).map (fun x => (x,T x))).fst)
    (hE : pathEndLaw C ≤ ν - ((μ.restrict A).map (fun x => (x,T x))).snd)
    (hB : pathBackwardLaw C ≤ (μ.restrict A).map (fun x => (x,T x)))
    (hT : ((μ.restrict A).map (fun x => (x,T x))).snd ≤ ν) :
    (∑ i : Fin (k+1), ∑ j : Fin (i.val+1),
      (finitePaddedPathBank C k i).map (fun w => w.1 j.val)) ≤ μ ∧
    ((μ.restrict A).map (fun x => (x,T x))).snd +
      (∑ i : Fin (k+1), (finitePaddedPathBank C k i).map (fun w => w.2 i.val)) ≤ ν ∧
    (∀ n, ∀ᵐ w ∂C n, w.1 0 ∉ A) := by
  let π := (μ.restrict A).map (fun x => (x,T x))
  have mπ : Measurable (fun x => (x,T x)) := measurable_id.prodMk mT
  have hπ₁ : π.fst = μ.restrict A := by
    change Measure.map Prod.fst (Measure.map (fun x => (x,T x)) (μ.restrict A)) = _
    rw [Measure.map_map measurable_fst mπ]
    exact Measure.map_id
  let hπFin : IsFiniteMeasure π := Measure.isFiniteMeasure_map (μ.restrict A) _
  let hfsFin : IsFiniteMeasure π.fst := Measure.isFiniteMeasure_map π Prod.fst
  let hssFin : IsFiniteMeasure π.snd := Measure.isFiniteMeasure_map π Prod.snd
  have hc := finite_padded_physical_path_budget C k hCut
  refine ⟨?_,?_,?_⟩
  · rw [hc.1,(pathBank_boundary C).1]
    calc
      _ ≤ (μ - π.fst) + π.fst := add_le_add hS (Measure.map_mono hB measurable_fst)
      _ = μ := Measure.sub_add_cancel_of_le (hπ₁ ▸ Measure.restrict_le_self)
  · change π.snd + _ ≤ _
    rw [hc.2.1]
    calc
      _ ≤ π.snd + (ν - π.snd) := add_le_add le_rfl hE
      _ = ν := (add_comm _ _).trans (Measure.sub_add_cancel_of_le hT)
  · intro n
    have he : μ - π.fst = μ.restrict Aᶜ := by
      rw [hπ₁]
      calc
        _ = (μ.restrict Aᶜ + μ.restrict A) - μ.restrict A :=
          congrArg (fun q => q - μ.restrict A) (Measure.restrict_compl_add_restrict (μ:=μ) mA).symm
        _ = _ := Measure.add_sub_cancel
    have hab : ((C n).map (fun w => w.1 0)) ≤ pathStartLaw C :=
      Measure.le_sum (fun i => (C i).map (fun w => w.1 0)) n
    have hdom := hab.trans (hS.trans_eq he)
    have hold := (ae_restrict_mem (μ:=μ) mA.compl).filter_mono
      (Measure.absolutelyContinuous_of_le hdom).ae_le
    have hm : Measurable (fun w : (Fin (n+1) → X) × (Fin (n+1) → Y) => w.1 0) :=
      (measurable_pi_apply _).comp measurable_fst
    exact ae_of_ae_map hm.aemeasurable hold


end InvariantsUniversality.Transport.Transfer


namespace InvariantsUniversality.Transport.Transfer

open scoped BigOperators
variable {X P I : Type*} [MeasurableSpace X] [MeasurableSpace P] [Fintype I]

abbrev TaggedOccurrences (P X : Type*) := (ℕ × P) ⊕ X


theorem finite_tagged_occurrence_completion (μ : Measure X) [IsFiniteMeasure μ]
    (m : I → Measure P) [∀ i, IsFiniteMeasure (m i)]
    (x : I → P → X) (mx : ∀ i, Measurable (x i)) (dummy : X)
    (h : (∑ i, (m i).map (x i)) ≤ μ) :
    ∃ ρ : Measure (TaggedOccurrences P X), ∃ Y : TaggedOccurrences P X → X,
      ∃ occ : I → P → TaggedOccurrences P X,
        IsFiniteMeasure ρ ∧ MeasurePreserving Y ρ μ ∧
        (∀ i, MeasurableEmbedding (occ i)) ∧
        Pairwise (fun i j => Disjoint (Set.range (occ i)) (Set.range (occ j))) ∧
        (∀ i w, Y (occ i w) = x i w) ∧
        (∀ i, (m i).map (occ i) = ρ.restrict (Set.range (occ i))) := by
  classical
  let W := TaggedOccurrences P X
  let code : I → ℕ := fun i => (Fintype.equivFin I i).val
  have ic : Function.Injective code := fun _ _ hEq => (Fintype.equivFin I).injective (Fin.ext hEq)
  let O (i : I) (w : P) : W := Sum.inl (code i,w)
  have inlEmb : MeasurableEmbedding (Sum.inl : ℕ × P → W) :=
    ⟨Sum.inl_injective,measurable_inl,fun _ h => h.inl_image⟩
  have mO (i) : MeasurableEmbedding (O i) :=
    inlEmb.comp (measurableEmbedding_prodMk_left (code i))
  let spare : X → W := Sum.inr
  have me : MeasurableEmbedding spare :=
    ⟨Sum.inr_injective,measurable_inr,fun _ h => h.inr_image⟩
  have dO : Pairwise (fun i j => Disjoint (Set.range (O i)) (Set.range (O j))) := by
    intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
    exact hij (ic (congrArg Prod.fst (Sum.inl.inj hv)).symm)
  have dE (i) : Disjoint (Set.range (O i)) (Set.range spare) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
    cases hv
  let F : Measure X := ∑ i, (m i).map (x i)
  let Z := μ - F
  let ρ : Measure W := (∑ i, (m i).map (O i)) + Z.map spare
  have hf : F ≤ μ := h
  have fZ : IsFiniteMeasure Z := isFiniteMeasure_of_le μ Measure.sub_le
  have fO : IsFiniteMeasure (∑ i, (m i).map (O i)) := finite_measure_sum _
  let R (j : ℕ) (p : P) := if H : ∃ i, code i = j then x H.choose p else dummy
  let Y : W → X := Sum.elim (fun w => R w.1 w.2) id
  have Y_O (i) (p) : Y (O i p) = x i p := by
    let H : ∃ j, code j = code i := ⟨i,rfl⟩
    have H' := ic H.choose_spec
    change (if H : ∃ j, code j = code i then x H.choose p else dummy) = _
    rw [dite_eq_left H,H']
  have mY : Measurable Y := by
    apply Measurable.sumElim _ measurable_id
    intro D mD
    have hD : (fun w : ℕ × P => R w.1 w.2) ⁻¹' D =
      ⋃ j : ℕ, ({j} : Set ℕ) ×ˢ (R j ⁻¹' D) := by
      ext p
      simp only [mem_preimage,mem_iUnion,mem_prod,mem_singleton_iff]
      exact ⟨fun a => ⟨p.1,rfl,a⟩,fun ⟨j,he,hq⟩ => he.symm ▸ hq⟩
    rw [hD]
    exact MeasurableSet.iUnion fun j => (measurableSet_singleton _).prod (by
      by_cases hj : ∃ i, code i = j
      · simp only [R,dite_eq_left hj]
        exact (mx hj.choose) mD
      · simp only [R,dite_eq_right hj]
        exact measurable_const mD)
  have hp : ρ.map Y = μ := by
    change ((∑ i, (m i).map (O i)) + Z.map spare).map Y = _
    rw [Measure.map_add _ _ mY,map_fin_sum _ mY,Measure.map_map mY me.measurable]
    have he (i) : ((m i).map (O i)).map Y = (m i).map (x i) := by
      rw [Measure.map_map mY (mO i).measurable]
      exact congrArg (fun f : P → X => (m i).map f) (funext (Y_O i))
    simp_rw [he]
    change F + Z.map id = μ
    rw [Measure.map_id,add_comm,Measure.sub_add_cancel_of_le hf]
  have hRestr (i : I) : (m i).map (O i) = ρ.restrict (Set.range (O i)) := by
    let C := Set.range (O i)
    apply Measure.ext
    intro D mD
    have dm : MeasurableSet (D ∩ C) := mD.inter (mO i).measurableSet_range
    rw [Measure.restrict_apply mD]
    change (m i).map (O i) D = ((∑ j, (m j).map (O j)) + Z.map spare) (D ∩ C)
    have he : (Z.map spare) (D ∩ C) = 0 := by
      rw [Measure.map_apply me.measurable dm]
      have H : spare ⁻¹' (D ∩ C) = ∅ := eq_empty_iff_forall_notMem.2 fun w hw =>
        disjoint_left.1 (dE i) hw.2 (mem_range_self w)
      rw [H,measure_empty]
    rw [Measure.add_apply,he,add_zero, ← Measure.sum_fintype,Measure.sum_apply _ dm,tsum_fintype]
    have hz (j : I) (hj : j ≠ i) : ((m j).map (O j)) (D ∩ C) = 0 := by
      rw [Measure.map_apply (mO j).measurable dm]
      have H : O j ⁻¹' (D ∩ C) = ∅ := eq_empty_iff_forall_notMem.2 fun w hw =>
        disjoint_left.1 (dO hj) (mem_range_self w) hw.2
      rw [H,measure_empty]
    rw [Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp)]
    rw [Measure.map_apply (mO i).measurable dm,Measure.map_apply (mO i).measurable mD]
    have H : O i ⁻¹' (D ∩ C) = O i ⁻¹' D := by
      ext w
      exact ⟨fun ha => ha.1,fun hb => ⟨hb,mem_range_self _⟩⟩
    rw [H]
  exact ⟨ρ,Y,O,inferInstance,⟨mY,hp⟩,mO,dO,Y_O,hRestr⟩


end InvariantsUniversality.Transport.Transfer


open MeasureTheory Set

namespace InvariantsUniversality.Transport.Transfer


theorem standardBorel_of_measurableEmbedding {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {e : X → Y}
    (he : MeasurableEmbedding e) : StandardBorelSpace X := by
  let J := he.equivRange
  let hSB : StandardBorelSpace (Set.range e) := he.measurableSet_range.standardBorel
  let := upgradeStandardBorel (Set.range e)
  let τ := TopologicalSpace.induced J inferInstance
  let : TopologicalSpace X := τ
  have ht : Topology.IsClosedEmbedding J := ⟨Topology.IsEmbedding.induced J.injective,by
    rw [Set.range_eq_univ.2 J.surjective]
    exact isClosed_univ⟩
  have hB : BorelSpace X := ⟨by
    rw [borel_comap (f := (J : X → Set.range e)),← BorelSpace.measurable_eq]
    exact J.measurableEmbedding.comap_eq.symm⟩
  exact ⟨⟨τ,hB,ht.polishSpace⟩⟩


theorem standardBorel_sum_of_nonempty {X Y : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] :
    StandardBorelSpace (X ⊕ Y) := by
  classical
  let x₀ : X := Classical.choice ‹Nonempty X›
  let y₀ : Y := Classical.choice ‹Nonempty Y›
  let e : X ⊕ Y → Bool × X × Y :=
    Sum.elim (fun x => (false,x,y₀)) (fun y => (true,x₀,y))
  have mE : Measurable e := (measurable_const.prodMk (measurable_id.prodMk measurable_const)).sumElim
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hI : Function.Injective e := by
    intro a b h
    cases a <;> cases b <;> simp [e] at h ⊢
    · exact h
    · exact h
  apply standardBorel_of_measurableEmbedding (e := e)
  refine ⟨hI,mE,?_⟩
  intro S mS
  have h : e '' S =
      ({false} : Set Bool) ×ˢ ((Sum.inl ⁻¹' S) ×ˢ {y₀}) ∪
      ({true} : Set Bool) ×ˢ ({x₀} ×ˢ (Sum.inr ⁻¹' S)) := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      cases q with
      | inl x => exact Or.inl ⟨rfl,hq,rfl⟩
      | inr y => exact Or.inr ⟨rfl,rfl,hq⟩
    · rcases p with ⟨b,x,y⟩
      rintro (⟨hb,hx,hy⟩ | ⟨hb,hx,hy⟩)
      · exact ⟨Sum.inl x,hx,Prod.ext hb.symm (Prod.ext rfl hy.symm)⟩
      · exact ⟨Sum.inr y,hy,Prod.ext hb.symm (Prod.ext hx.symm rfl)⟩
  rw [h]
  exact ((measurableSet_singleton _).prod ((mS.preimage measurable_inl).prod
    (measurableSet_singleton _))).union
      ((measurableSet_singleton _).prod ((measurableSet_singleton _).prod
        (mS.preimage measurable_inr)))


end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped BigOperators ENNReal

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SharpRepair

@[simp] theorem padPhysicalPath_at_left {X Y : Type*} (n : ℕ)
    (p : (Fin (n+1) → X) × (Fin (n+1) → Y)) (j : Fin (n+1)) :
    (padPhysicalPath n p).1 j.val = p.1 j := by
  change (if hi : j.val < n+1 then p.1 ⟨j.val,hi⟩ else p.1 0) = p.1 j
  rw [dite_eq_left j.isLt]

@[simp] theorem padPhysicalPath_at_right {X Y : Type*} (n : ℕ)
    (p : (Fin (n+1) → X) × (Fin (n+1) → Y)) (j : Fin (n+1)) :
    (padPhysicalPath n p).2 j.val = p.2 j := by
  change (if hi : j.val < n+1 then p.2 ⟨j.val,hi⟩ else p.2 0) = p.2 j
  rw [dite_eq_left j.isLt]

theorem nextPathSlot_some_exact {n : ℕ} {j j' : Fin (n+1)}
    (h : nextPathSlot j = some j') : ∃ q : Fin n, j = q.castSucc ∧ j' = q.succ := by
  unfold nextPathSlot at h
  split at h
  · rename_i hj
    let q : Fin n := ⟨j.val,hj⟩
    exact ⟨q,Fin.ext rfl,(Option.some.inj h).symm⟩
  · contradiction

theorem nextPathSlot_none_exact {n : ℕ} {j : Fin (n+1)}
    (h : nextPathSlot j = none) : j = Fin.last n := by
  unfold nextPathSlot at h
  split at h
  · contradiction
  · rename_i hlt
    exact Fin.ext (by change j.val = n; omega)


theorem calibrated_diffuse_realize_physical_cutoff {G B X K : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [Finite K] [Nonempty K]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    [MulAction G X] (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure X)
    (η : Measure B) [IsFiniteMeasure η] (J₀ : TransferIso (η.prod (fair ℕ)) μ)
    {ref : B → X} (mRef : Measurable ref) (hRef : ∀ z, ∃ g : G, g • ref z.1 = J₀.toFun z)
    {A : Set X} (mA : MeasurableSet A) {T : X → X} (mT : Measurable T)
    {color : X → ℕ} (mc : Measurable color) (V : ℕ → ℕ → Set G) (oV : ∀ i j, IsOpen (V i j))
    (E : K → Set (X × X)) (mE : ∀ e, MeasurableSet (E e))
    (hE : ∀ e, Equivalence (fun x y => (x,y) ∈ E e))
    (Family : ℕ → ℕ → Set (Set K)) (hUp : ∀ i j, IsUpperSet (Family i j))
    (oldOK : ∀ x ∈ A, (x,T x) ∈ calibratedOrbitEdge color V E Family)
    (hT : (partialGraphLaw μ A T).snd ≤ ν)
    (C : PhysicalPathBank X X) (k : ℕ) (hCut : ∀ n, k < n → C n = 0)
    (hS : pathStartLaw C ≤ μ - (partialGraphLaw μ A T).fst)
    (hL : pathEndLaw C ≤ ν - (partialGraphLaw μ A T).snd)
    (hBack : pathBackwardLaw C ≤ partialGraphLaw μ A T)
    (hBackEach : ∀ n (j : Fin n), (C n).map (fun w => (w.1 j.succ,w.2 j.castSucc)) ≤
      partialGraphLaw μ A T)
    (hForward : ∀ n (j : Fin (n+1)), ∀ᵐ w ∂C n,
      (w.1 j,w.2 j) ∈ calibratedOrbitEdge color V E Family) :
    ∃ (A' : Set X) (V' : X → X), MeasurableSet A' ∧ Measurable V' ∧ A ⊆ A' ∧
      (∀ x ∈ A', (x,V' x) ∈ calibratedOrbitEdge color V E Family) ∧
      (partialGraphLaw μ A' V').snd = (partialGraphLaw μ A T).snd + pathEndLaw C ∧
      (partialGraphLaw μ A' V').snd ≤ ν ∧
      (partialGraphLaw μ A' V').real univ = (partialGraphLaw μ A T).real univ +
        (pathStartLaw C).real univ ∧
      ((partialGraphLaw μ A' V').toSignedMeasure -
        (partialGraphLaw μ A T).toSignedMeasure).totalVariation.real univ ≤
          (2*(k : ℝ)+1) * ((partialGraphLaw μ A' V').real univ -
            (partialGraphLaw μ A T).real univ) := by
  classical
  let I := Fin (k+1)
  let P := PaddedPhysicalPath X X
  let n (i : I) := i.val
  let κ : I → Measure P := finitePaddedPathBank C k
  have finS : IsFiniteMeasure (pathStartLaw C) :=
    isFiniteMeasure_of_le μ (hS.trans Measure.sub_le)
  let finC (i : ℕ) : IsFiniteMeasure (C i) := pathBank_isFinite_of_start C finS i
  let finκ (i : I) : IsFiniteMeasure (κ i) := Measure.isFiniteMeasure_map (C i) _
  let Yend (i : I) (p : P) : X := p.2 i.val
  have mYend (i : I) : Measurable (Yend i) := (measurable_pi_apply _).comp measurable_snd
  have hBud := finite_padded_old_graph_budgets C k hCut μ ν mA mT hS hL hBack hT
  have hMass := finite_padded_physical_path_budget C k hCut
  let Slot := Σ i : I, Fin (n i+1)
  let sample (t : Slot) (p : P) : X := p.1 t.2.val
  have mSample (t : Slot) : Measurable (sample t) := (measurable_pi_apply _).comp measurable_fst
  have hSum : (∑ t : Slot, (κ t.1).map (sample t)) ≤ μ := by
    rw [Fintype.sum_sigma]
    exact hBud.1
  let dummy : X := Classical.choice ‹Nonempty X›
  obtain ⟨ρ,F,occ,finρ,mF,mO,dO,hOcc,hδ⟩ :=
    finite_tagged_occurrence_completion μ (fun t : Slot => κ t.1) sample mSample dummy hSum
  let W := TaggedOccurrences P X
  let hW : StandardBorelSpace W := standardBorel_sum_of_nonempty
  let Y : W → B × Stream := J₀.invFun ∘ F
  have mY : MeasurePreserving Y ρ (η.prod (fair ℕ)) := J₀.invPreserving.comp mF
  let Occ (i : I) (j : Fin (n i+1)) := occ ⟨i,j⟩
  have hRec (i : I) (j : Fin (n i+1)) :
      ∀ᵐ p ∂κ i, J₀.toFun (Y (Occ i j p)) = p.1 j.val := by
    have hId := ae_transport_preserving mF J₀.rightInv
    have hDom : (κ i).map (Occ i j) ≤ ρ := (hδ ⟨i,j⟩).trans_le Measure.restrict_le_self
    apply (ae_of_ae_map (mO ⟨i,j⟩).measurable.aemeasurable
      (hId.filter_mono (Measure.absolutelyContinuous_of_le hDom).ae_le)).mono
    intro p hp
    exact hp.trans (hOcc ⟨i,j⟩ p)
  have hPad (i : I) : MeasurableEmbedding (padPhysicalPath (X:=X) (Y:=X) i) := by
    apply (measurable_padPhysicalPath i).measurableEmbedding
    intro u v huv
    apply Prod.ext
    · funext j
      have heq := congrArg (fun w : P => w.1 j.val) huv
      simpa only [padPhysicalPath,dite_eq_left j.isLt] using heq
    · funext j
      have heq := congrArg (fun w : P => w.2 j.val) huv
      simpa only [padPhysicalPath,dite_eq_left j.isLt] using heq
  have hStart (i : I) : ∀ᵐ p ∂κ i, p.1 0 ∉ A := by
    apply (hPad i).ae_map_iff.2
    exact (hBud.2.2 i).mono fun p hp => by
      simpa [padPhysicalPath] using hp
  have hOldBack := physical_backwards_are_old_graph C μ mA mT hBackEach
  have hBwd (i : I) (j : Fin (n i)) : ∀ᵐ p ∂κ i,
      p.1 j.succ.val ∈ A ∧ p.2 j.castSucc.val = T (p.1 j.succ.val) := by
    apply (hPad i).ae_map_iff.2
    exact (hOldBack i j).mono fun p hp => by
      simpa only [padPhysicalPath_at_left,padPhysicalPath_at_right] using hp
  have hFwd (i : I) (j : Fin (n i+1)) : ∀ᵐ p ∂κ i,
      (p.1 j.val,p.2 j.val) ∈ calibratedOrbitEdge color V E Family := by
    apply (hPad i).ae_map_iff.2
    exact (hForward i j).mono fun p hp => by
      simpa only [padPhysicalPath_at_left,padPhysicalPath_at_right] using hp
  have hOldChart (i : I) (j : Fin (n i+1)) : ∀ᵐ p ∂κ i,
      (J₀.toFun (Y (Occ i j p)), (nextPathSlot j).elim (Yend i p)
        (fun s => T (J₀.toFun (Y (Occ i s p))))) ∈ calibratedOrbitEdge color V E Family := by
    cases hNext : nextPathSlot j with
    | none =>
      have hj := nextPathSlot_none_exact hNext
      filter_upwards [hRec i j,hFwd i j] with p hp hf
      rw [hp]
      simpa only [Yend,Option.elim,hj,Fin.val_last] using hf
    | some j' =>
      obtain ⟨q,rfl,rfl⟩ := nextPathSlot_some_exact hNext
      filter_upwards [hRec i q.castSucc,hRec i q.succ,hBwd i q,hFwd i q.castSucc] with p h₀ h₁ hb hf
      rw [h₀]
      simpa only [Option.elim,h₁,← hb.2] using hf
  have hAStart (i : I) : ∀ᵐ p ∂κ i, J₀.toFun (Y (Occ i 0 p)) ∉ A := by
    filter_upwards [hRec i 0,hStart i] with p hp hs
    simpa only [hp,Fin.val_zero] using hs
  have hAMatched (i : I) (j : Fin (n i+1)) (hj : 0 < j.val) :
      ∀ᵐ p ∂κ i, J₀.toFun (Y (Occ i j p)) ∈ A := by
    let q : Fin (n i) := ⟨j.val-1,by have h := j.isLt; omega⟩
    have e : q.succ = j := by apply Fin.ext; change j.val-1+1 = j.val; omega
    rw [← e]
    filter_upwards [hRec i q.succ,hBwd i q] with p hp hb
    rw [hp]
    exact hb.1
  have hTerm : typedTerminal κ Yend = pathEndLaw C := hMass.2.1
  have hCap : (partialGraphLaw μ A T).snd + typedTerminal κ Yend ≤ ν := by
    rw [hTerm]
    simpa only [partialGraphLaw,hMass.2.1] using hBud.2.1
  obtain ⟨A',U,mA',mU,hSub,hLegal,hTarget,hν,hGain,hVar⟩ :=
    calibrated_diffuse_chart_path_repair mAct n κ ρ η μ ν Occ (fun i j => mO ⟨i,j⟩) dO
      (fun i j => hδ ⟨i,j⟩) J₀ mRef hRef mY mA mT Yend mYend hCap mc V oV E mE hE Family hUp
      oldOK hAStart hAMatched hOldChart (fun i => Nat.lt_succ_iff.mp i.isLt)
  refine ⟨A',U,mA',mU,hSub,hLegal,hTarget.trans (congrArg (fun q => (partialGraphLaw μ A T).snd + q) hTerm),hν,?_,hVar⟩
  have hM : (∑ i, (κ i).real univ) = (pathStartLaw C).real univ := by
    change (∑ i, ((κ i) univ).toReal) = (pathStartLaw C univ).toReal
    rw [← ENNReal.toReal_sum (fun i _ => measure_ne_top (κ i) _),hMass.2.2]
  rw [hGain,hM]

#print axioms calibrated_diffuse_realize_physical_cutoff

end InvariantsUniversality.Transport.Transfer
open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise

namespace InvariantsUniversality.Transport.Transfer
open scoped Function

/-- The additive mass collision used in the positive local-pair proof.
The maps are the actual action translations, not arbitrary abstract copies. -/
theorem positive_pair_of_relocation {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] (μ : Measure X)
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {B O : Set X} (hB : MeasurableSet B) (hO : μ (O \ B) < μ B)
    {U V : Set G} (hVU : V ⊆ U) (hVV : ∀ a ∈ V, ∀ b ∈ V, a⁻¹ * b ∈ U)
    (w : ℕ → G) (hw : ∀ n, w n ∈ V)
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n))
    (hcover : (⋃ n, A n) = B) (himg : ∀ n, (fun x => w n • x) '' A n ⊆ O)
    (hdisj : ∀ n, Disjoint (A n) ((fun x => w n • x) '' A n)) :
    ∃ k ∈ U, ∃ C : Set X, MeasurableSet C ∧ 0 < μ C ∧ C ⊆ B ∧
      (fun x => k • x) '' C ⊆ B ∧ Disjoint C ((fun x => k • x) '' C) := by
  classical
  let P := disjointed A
  have pm (n) : MeasurableSet (P n) := MeasurableSet.disjointed hA n
  have pa (n) : P n ⊆ A n := disjointed_le A n
  have pB (n) : P n ⊆ B :=
    (pa n).trans <| hcover ▸ subset_iUnion A n
  have pD : Pairwise (Disjoint on P) := disjoint_disjointed A
  have hmass : μ B = ∑' n, μ (P n) := by
    rw [← hcover,← iUnion_disjointed (f := A)]
    exact measure_iUnion pD pm
  let I : ℕ → Set X := fun n => (fun x => w n • x) '' P n
  have ii (n) : I n = (fun x => (w n)⁻¹ • x) ⁻¹' P n := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change (w n)⁻¹ • (w n • y) ∈ P n
      simpa only [inv_smul_smul] using hy
    · intro hx
      exact ⟨_,hx,smul_inv_smul (w n) x⟩
  have im (n) : MeasurableSet (I n) := by
    rw [ii]; exact (pm n).preimage (hμ _).measurable
  have iMass (n) : μ (I n) = μ (P n) := by
    rw [ii, (hμ _).measure_preimage (pm n).nullMeasurableSet]
  by_cases hpos : ∃ n, 0 < μ (I n ∩ B)
  · obtain ⟨n,hn⟩ := hpos
    let C := (fun x => w n • x) ⁻¹' (I n ∩ B)
    have Csub : C ⊆ P n := by
      intro x hx
      have h' : w n • x ∈ I n := hx.1
      rw [ii] at h'
      change (w n)⁻¹ • (w n • x) ∈ P n at h'
      simpa only [inv_smul_smul] using h'
    have Cimg : (fun x => w n • x) '' C ⊆ I n ∩ B := by
      rintro _ ⟨y,hy,rfl⟩
      exact hy
    refine ⟨w n,hVU (hw n),C, (im n |>.inter hB).preimage (hμ _).measurable,?_,
      Csub.trans (pB n), Cimg.trans inter_subset_right, ?_⟩
    · change 0 < μ ((fun x => w n • x) ⁻¹' (I n ∩ B))
      rwa [(hμ _).measure_preimage ((im n).inter hB).nullMeasurableSet]
    · exact (hdisj n).mono (Csub.trans (pa n))
        ((Cimg.trans inter_subset_left).trans (image_mono (pa n)))
  · let Q : ℕ → Set X := fun n => I n \ B
    have qm (n) : MeasurableSet (Q n) := (im n).diff hB
    have Qsub (n) : Q n ⊆ O \ B := fun _ hx =>
      ⟨himg n (image_mono (pa n) hx.1),hx.2⟩
    have qMass (n) : μ (Q n) = μ (P n) := by
      have hn : μ (I n ∩ B) = 0 := nonpos_iff_eq_zero.1 (le_of_not_gt (fun h => hpos ⟨n,h⟩))
      have hsum := measure_inter_add_sdiff (μ := μ) (s := I n) hB
      rwa [hn,zero_add,iMass] at hsum
    have hx : ∃ i j : ℕ, i ≠ j ∧ 0 < μ (Q i ∩ Q j) := by
      by_contra! h
      have hd : Pairwise (AEDisjoint μ on Q) := fun i j hij =>
        nonpos_iff_eq_zero.1 (h i j hij)
      have hi : μ (⋃ n, Q n) = μ B := by
        rw [measure_iUnion₀ hd (fun n => (qm n).nullMeasurableSet),hmass]
        exact tsum_congr qMass
      exact (not_le_of_gt hO) (hi ▸ measure_mono (iUnion_subset Qsub))
    obtain ⟨i,j,hij,hx⟩ := hx
    let C := (fun x => w i • x) ⁻¹' (Q i ∩ Q j)
    let k := (w j)⁻¹ * w i
    have Cs : C ⊆ P i := by
      intro x hx'
      have h' : w i • x ∈ I i := hx'.1.1
      rw [ii] at h'
      change (w i)⁻¹ • (w i • x) ∈ P i at h'
      simpa only [inv_smul_smul] using h'
    have Cis : (fun x => k • x) '' C ⊆ P j := by
      rintro _ ⟨x,hx',rfl⟩
      have h' : w i • x ∈ I j := hx'.2.1
      rw [ii] at h'
      change (w j)⁻¹ • (w i • x) ∈ P j at h'
      simpa only [k,mul_smul] using h'
    refine ⟨k,hVV _ (hw j) _ (hw i),C, ((qm i).inter (qm j)).preimage (hμ _).measurable,?_,
      Cs.trans (pB i),Cis.trans (pB j),(pD hij).mono Cs Cis⟩
    change 0 < μ ((fun x => w i • x) ⁻¹' (Q i ∩ Q j))
    rwa [(hμ _).measure_preimage ((qm i).inter (qm j)).nullMeasurableSet]

#print axioms positive_pair_of_relocation

end InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.Transfer

/-- The finite invariant measure supplies the literal positive local pair
hypothesis of the spatial chart lemma in a continuous realization. -/
theorem finite_invariant_positive_local_pair {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace.SeparableSpace G]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace.CountablyGenerated X] [MeasurableSpace.SeparatesPoints X]
    [MulAction G X] [ContinuousSMul G X]
    (μ : Measure X) [IsFiniteMeasure μ] [Measure.OuterRegular μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {B : Set X} (mB : MeasurableSet B) (pB : 0 < μ B)
    (hN : ∀ x ∈ B, ¬ IsOpen (MulAction.stabilizer G x : Set G))
    {U : Set G} (oU : IsOpen U) (eU : (1 : G) ∈ U) :
    ∃ k ∈ U, ∃ C : Set X, MeasurableSet C ∧ 0 < μ C ∧ C ⊆ B ∧
      (fun x => k • x) '' C ⊆ B ∧ Disjoint C ((fun x => k • x) '' C) := by
  classical
  obtain ⟨O,hBO,oO,_,hO⟩ := mB.exists_isOpen_sdiff_lt (measure_ne_top μ B) (ne_of_gt pB)
  obtain ⟨W,oW,eW,sW⟩ := exists_open_nhds_one_split (oU.mem_nhds eU)
  let V : Set G := W ∩ (fun g : G => g⁻¹) ⁻¹' W
  have oV : IsOpen V := oW.inter (oW.preimage continuous_inv)
  have eV : (1 : G) ∈ V := by simpa [V] using eW
  have hVU : V ⊆ U := by
    intro g hg
    simpa only [one_mul] using sW 1 eW g hg.1
  have hVV (a : G) (ha : a ∈ V) (b : G) (hb : b ∈ V) : a⁻¹ * b ∈ U :=
    sW _ ha.2 _ hb.1
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq G
  let t (n : ℕ) : G := if d n ∈ V then d n else 1
  have ht (n) : t n ∈ V := by
    change (if d n ∈ V then d n else 1) ∈ V
    split_ifs with h
    · exact h
    · exact eV
  let I := ℕ × ℕ × Bool
  let ix : ℕ → I := fun n => (Encodable.decode n).getD (0,0,false)
  have hi : Function.Surjective ix := Encodable.surjective_decode_getD I (0,0,false)
  let w (n : ℕ) : G := t (ix n).1
  let code := MeasurableSpace.mapNatBool X
  have mc (j : ℕ) : Measurable (fun x => code x j) :=
    (measurable_pi_apply j).comp (MeasurableSpace.measurable_mapNatBool X)
  have ic : Function.Injective code := MeasurableSpace.injective_mapNatBool X
  let A (n : ℕ) : Set X := {x | x ∈ B ∧ w n • x ∈ O ∧
    code x (ix n).2.1 = (ix n).2.2 ∧ code (w n • x) (ix n).2.1 ≠ (ix n).2.2}
  have mA (n) : MeasurableSet (A n) :=
    mB.inter ((oO.measurableSet.preimage (hμ _).measurable).inter
      (((mc _) (measurableSet_singleton _)).inter
        ((((mc _).comp (hμ (w n)).measurable) (measurableSet_singleton _)).compl)))
  have hmover (x : X) (hx : x ∈ B) : ∃ n, t n • x ∈ O ∧ t n • x ≠ x := by
    let h : G → X := fun g => g • x
    have ch : Continuous h := continuous_id.smul continuous_const
    let D := V ∩ h ⁻¹' O
    have oD : IsOpen D := oV.inter (oO.preimage ch)
    have eD : (1 : G) ∈ D := ⟨eV,by simpa only [mem_preimage,h,one_smul] using hBO hx⟩
    have nex : (D ∩ h ⁻¹' ({x}ᶜ : Set X)).Nonempty := by
      by_contra H
      have hs : D ⊆ (MulAction.stabilizer G x : Set G) := by
        intro g hg
        change g ∈ MulAction.stabilizer G x
        apply MulAction.mem_stabilizer_iff.mpr
        by_contra hh
        exact H ⟨g,hg,by simpa only [mem_preimage,mem_compl_iff,mem_singleton_iff,h] using hh⟩
      exact hN x hx ((MulAction.stabilizer G x).isOpen_of_mem_nhds
        (mem_of_superset (oD.mem_nhds eD) hs))
    have oS : IsOpen (D ∩ h ⁻¹' ({x}ᶜ : Set X)) :=
      oD.inter ((isClosed_singleton (x := x)).isOpen_compl.preimage ch)
    obtain ⟨_,⟨hm,⟨n,rfl⟩⟩⟩ := hd.inter_open_nonempty _ oS nex
    have hv : d n ∈ V := hm.1.1
    have H : t n = d n := ite_eq_left hv
    exact ⟨n,H ▸ hm.1.2,H ▸ hm.2⟩
  have hc : (⋃ n, A n) = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.1 hx
      exact hn.1
    · intro hx
      obtain ⟨n,hO',hne⟩ := hmover x hx
      have hn : code (t n • x) ≠ code x := fun he => hne (ic he)
      have hb : ∃ j, code (t n • x) j ≠ code x j := by
        by_contra! H
        exact hn (funext H)
      obtain ⟨j,hj⟩ := hb
      obtain ⟨a,ha⟩ := hi (n,j,code x j)
      apply mem_iUnion.2
      refine ⟨a, hx, ?_, ?_, ?_⟩ <;> simp [w,ha,hO',hj]
  have himg (n) : (fun x => w n • x) '' A n ⊆ O := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx.2.1
  have hdj (n) : Disjoint (A n) ((fun x => w n • x) '' A n) := by
    refine disjoint_left.2 ?_
    rintro _ hx ⟨z,hz,rfl⟩
    exact hz.2.2.2 hx.2.2.1
  exact positive_pair_of_relocation μ hμ mB hO hVU hVV w (fun n => ht _) A mA hc himg hdj

#print axioms finite_invariant_positive_local_pair

end InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.Transfer
open scoped Function

/-- When the local-pair hypothesis holds on every positive subset of the
base, a countable disjoint collection of actual pairs exhausts the base
in measure. The compactness of each selected pair is optional data. -/
theorem disjoint_pairs_exhaust_base {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {B : Set X} (mB : MeasurableSet B) (U : Set G) (Q : Set X → Prop)
    (hPair : ∀ D : Set X, MeasurableSet D → D ⊆ B → 0 < μ D →
      ∃ k ∈ U, ∃ C : Set X, Q C ∧ MeasurableSet C ∧ 0 < μ C ∧ C ⊆ D ∧
        (fun x => k • x) '' C ⊆ D ∧ Disjoint C ((fun x => k • x) '' C)) :
    ∃ R : Set (G × Set X), R.Countable ∧
      (∀ q ∈ R, q.1 ∈ U ∧ Q q.2 ∧ MeasurableSet q.2 ∧ 0 < μ q.2 ∧ q.2 ⊆ B ∧
        (fun x => q.1 • x) '' q.2 ⊆ B ∧ Disjoint q.2 ((fun x => q.1 • x) '' q.2)) ∧
      R.PairwiseDisjoint (fun q => q.2 ∪ (fun x => q.1 • x) '' q.2) ∧
      μ (B \ (⋃ q ∈ R, q.2 ∪ (fun x => q.1 • x) '' q.2)) = 0 := by
  classical
  let M (q : G × Set X) := (fun x => q.1 • x) '' q.2
  let D (q : G × Set X) := q.2 ∪ M q
  let good : Set (G × Set X) := {q | q.1 ∈ U ∧ Q q.2 ∧ MeasurableSet q.2 ∧
    0 < μ q.2 ∧ q.2 ⊆ B ∧ M q ⊆ B ∧ Disjoint q.2 (M q)}
  have hM (q : G × Set X) : M q = (fun x => q.1⁻¹ • x) ⁻¹' q.2 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change q.1⁻¹ • (q.1 • y) ∈ q.2
      simpa only [inv_smul_smul] using hy
    · intro hx
      exact ⟨_,hx,smul_inv_smul q.1 x⟩
  have hD (q) (hq : q ∈ good) : MeasurableSet (D q) := by
    have hc : MeasurableSet q.2 := hq.2.2.1
    change MeasurableSet (q.2 ∪ M q)
    rw [hM]
    exact hc.union (hc.preimage (hμ _).measurable)
  let F : Set (Set (G × Set X)) := {R | R ⊆ good ∧ R.PairwiseDisjoint D}
  obtain ⟨R,hR⟩ : ∃ R, Maximal (fun R => R ∈ F) R := by
    refine zorn_subset F fun W hW hchain => ?_
    refine ⟨⋃₀ W,⟨?_,(pairwiseDisjoint_sUnion hchain.directedOn).2
      (fun A hA => (hW hA).2)⟩,fun S hS => subset_sUnion_of_mem hS⟩
    exact sUnion_subset_iff.2 fun S hS => (hW hS).1
  have hrg : R ⊆ good := hR.prop.1
  have hrd : R.PairwiseDisjoint D := hR.prop.2
  have hc : R.Countable := by
    apply countable_coe_iff.mp
    let A (i : R) := D (i : G × Set X)
    have hm (i : R) : MeasurableSet (A i) := hD _ (hrg i.2)
    have hd : Pairwise (Disjoint on A) := fun i j hij =>
      hrd i.2 j.2 (fun h => hij (Subtype.ext h))
    have hn : Set.Countable {i : R | 0 < μ (A i)} :=
      Measure.countable_meas_pos_of_disjoint_iUnion hm hd
    have hu : {i : R | 0 < μ (A i)} = univ := by
      ext i
      exact iff_of_true (lt_of_lt_of_le (hrg i.2).2.2.2.1 (measure_mono subset_union_left))
        (mem_univ i)
    rw [hu] at hn
    exact countable_univ_iff.mp hn
  refine ⟨R,hc,hrg,hrd,?_⟩
  let T := ⋃ q ∈ R, D q
  change μ (B \ T) = 0
  by_contra h
  have mt : MeasurableSet T := MeasurableSet.biUnion hc (fun q hq => hD _ (hrg hq))
  obtain ⟨k,hk,C,hQC,hC,hp,hBC,hBm,hdisj⟩ :=
    hPair (B \ T) (mB.diff mt) sdiff_subset (bot_lt_iff_ne_bot.mpr h)
  let a : G × Set X := (k,C)
  have ha : a ∈ good :=
    ⟨hk,hQC,hC,hp,hBC.trans sdiff_subset,hBm.trans sdiff_subset,hdisj⟩
  have hs : D a ⊆ B \ T := union_subset hBC hBm
  have H (q : G × Set X) (hq : q ∈ R) : Disjoint (D a) (D q) :=
    disjoint_left.2 fun x hx hy => (hs hx).2 (mem_iUnion.2 ⟨q,mem_iUnion.2 ⟨hq,hy⟩⟩)
  have r : a ∈ R := hR.mem_of_prop_insert
    ⟨insert_subset_iff.2 ⟨ha,hrg⟩,hrd.insert (fun q hq _ => H q hq)⟩
  have hz : D a = ∅ := disjoint_self.1 (H _ r)
  exact (ne_of_gt hp) (measure_mono_null (show C ⊆ D a from subset_union_left) (by rw [hz,measure_empty]))

#print axioms disjoint_pairs_exhaust_base

end InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.Transfer
open scoped Function

/-- Retain finitely many compact pairs from the positive pair hypothesis.
They cover all but any prescribed positive amount of the actual base. -/
theorem finite_compact_pairs_cover_base {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [SFinite μ] [Measure.InnerRegularCompactLTTop μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {B : Set X} (mB : MeasurableSet B) (bfin : μ B ≠ ∞) (U : Set G)
    (hPair : ∀ D : Set X, MeasurableSet D → D ⊆ B → 0 < μ D →
      ∃ k ∈ U, ∃ C : Set X, MeasurableSet C ∧ 0 < μ C ∧ C ⊆ D ∧
        (fun x => k • x) '' C ⊆ D ∧ Disjoint C ((fun x => k • x) '' C))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ F : Finset (G × Set X),
      (∀ q ∈ F, q.1 ∈ U ∧ IsCompact q.2 ∧ 0 < μ q.2 ∧ q.2 ⊆ B ∧
        (fun x => q.1 • x) '' q.2 ⊆ B ∧ Disjoint q.2 ((fun x => q.1 • x) '' q.2)) ∧
      (↑F : Set (G × Set X)).PairwiseDisjoint (fun q => q.2 ∪ (fun x => q.1 • x) '' q.2) ∧
      μ (B \ (⋃ q ∈ F, q.2 ∪ (fun x => q.1 • x) '' q.2)) < ε := by
  classical
  have hcPair (D : Set X) (hD : MeasurableSet D) (hDB : D ⊆ B) (hDp : 0 < μ D) :
      ∃ k ∈ U, ∃ C : Set X, IsCompact C ∧ MeasurableSet C ∧ 0 < μ C ∧ C ⊆ D ∧
        (fun x => k • x) '' C ⊆ D ∧ Disjoint C ((fun x => k • x) '' C) := by
    obtain ⟨k,hk,C,hmC,pC,hCD,hCT,hdisj⟩ := hPair D hD hDB hDp
    have Cf : μ C ≠ ∞ := ne_top_of_le_ne_top bfin (measure_mono (hCD.trans hDB))
    obtain ⟨K,hKC,hK,hp⟩ := hmC.exists_lt_isCompact_of_ne_top Cf pC
    exact ⟨k,hk,K,hK,hK.isClosed.measurableSet,hp,hKC.trans hCD,
      (image_mono hKC).trans hCT,hdisj.mono hKC (image_mono hKC)⟩
  obtain ⟨R,hcount,hgood,hdisj,hfull⟩ :=
    disjoint_pairs_exhaust_base μ hμ mB U IsCompact hcPair
  let A (q : G × Set X) := q.2 ∪ (fun x => q.1 • x) '' q.2
  have mA (q) (hq : q ∈ R) : MeasurableSet (A q) := by
    have hm : MeasurableSet q.2 := (hgood q hq).2.2.1
    have hI : (fun x => q.1 • x) '' q.2 = (fun x => q.1⁻¹ • x) ⁻¹' q.2 := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        change q.1⁻¹ • (q.1 • y) ∈ q.2
        simpa only [inv_smul_smul] using hy
      · intro hx
        exact ⟨_,hx,smul_inv_smul q.1 x⟩
    change MeasurableSet (q.2 ∪ (fun x => q.1 • x) '' q.2)
    rw [hI]
    exact hm.union (hm.preimage (hμ _).measurable)
  have hAB (q) (hq : q ∈ R) : A q ⊆ B :=
    union_subset (hgood q hq).2.2.2.2.1 (hgood q hq).2.2.2.2.2.1
  have he : μ B = ∑' (q : R), μ (A q) := by
    have hV : (⋃ q ∈ R, A q) ⊆ B := iUnion_subset fun q => iUnion_subset (hAB q)
    have hmV : MeasurableSet (⋃ q ∈ R, A q) := MeasurableSet.biUnion hcount mA
    have h := measure_inter_add_sdiff (μ := μ) B hmV
    change μ (B \ ⋃ q ∈ R, A q) = 0 at hfull
    rw [hfull,add_zero,inter_eq_right.2 hV, measure_biUnion hcount hdisj mA] at h
    exact h.symm
  let Z (f : Finset R) := ⋃ q ∈ f, A (q : G × Set X)
  have hz (f) : MeasurableSet (Z f) := MeasurableSet.biUnion f.countable_toSet
    (fun q _ => mA _ q.2)
  have hb (f) : Z f ⊆ B := iUnion_subset fun q => iUnion_subset fun _ => hAB _ q.2
  have hs (f) : μ (Z f) = ∑ q ∈ f, μ (A (q : G × Set X)) :=
    measure_biUnion_finset (fun i _ j _ hn =>
      hdisj i.2 j.2 (fun h => hn (Subtype.ext h))) (fun q _ => mA _ q.2)
  have hf : ∃ f, μ (B \ Z f) < ε := by
    by_contra! h
    have H (f : Finset R) : (∑ q ∈ f, μ (A (q : G × Set X))) + ε ≤ μ B := by
      rw [← hs]
      have hm := measure_inter_add_sdiff (μ := μ) B (hz f)
      rw [inter_eq_right.2 (hb f)] at hm
      exact hm ▸ add_le_add_right (h f) _
    have HH : μ B + ε ≤ μ B := by
      calc
        μ B + ε = (⨆ f : Finset R, (∑ q ∈ f, μ (A (q : G × Set X))) + ε) := by
          rw [he, ENNReal.tsum_eq_iSup_sum, ENNReal.iSup_add]
        _ ≤ μ B := iSup_le H
    exact (not_le_of_gt (ENNReal.lt_add_right bfin (ne_of_gt hε))) HH
  obtain ⟨f,hf⟩ := hf
  let F : Finset (G × Set X) := f.map ⟨Subtype.val,Subtype.val_injective⟩
  have hF (q) (hq : q ∈ F) : q ∈ R := by
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.1 hq
    exact x.2
  refine ⟨F,fun q hq => ?_,fun i hi j hj hn => hdisj (hF i hi) (hF j hj) hn,?_⟩
  · obtain ⟨hU,hK,_,hp,hB₁,hB₂,hd⟩ := hgood q (hF q hq)
    exact ⟨hU,hK,hp,hB₁,hB₂,hd⟩
  · have hEq : (⋃ q ∈ F, A q) = Z f := by
      ext x
      simp only [mem_iUnion, F,Z,Finset.mem_map,Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨q,⟨⟨j,hj,rfl⟩,hx⟩⟩
        exact ⟨j,hj,hx⟩
      · rintro ⟨j,hj,hx⟩
        exact ⟨j,⟨⟨j,hj,rfl⟩,hx⟩⟩
    change μ (B \ ⋃ q ∈ F, A q) < ε
    rwa [hEq]

#print axioms finite_compact_pairs_cover_base

end InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.Transfer
open scoped Function

/-- The recursively reusable finite splitting step of the spatial
paired-column construction. The *same* multiplier moves a child's lower
base to its upper base and controls every old column. -/
theorem exists_controlled_compact_refinement {G X I : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [Finite I]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X]
    (μ : Measure X) [SFinite μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {B : Set X} (hB : MeasurableSet B) (hfin : μ B ≠ ∞)
    (hPair : ∀ D : Set X, MeasurableSet D → D ⊆ B → 0 < μ D →
      ∀ V : Set G, IsOpen V → (1 : G) ∈ V →
        ∃ k ∈ V, ∃ C : Set X, MeasurableSet C ∧ 0 < μ C ∧ C ⊆ D ∧
          (fun x => k • x) '' C ⊆ D ∧ Disjoint C ((fun x => k • x) '' C))
    (g : I → G) {r : ℝ} (hr : 0 < r) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ F : Finset (G × Set X),
      (∀ q ∈ F, (∀ i, dist (g i * q.1) (g i) < r) ∧
        IsCompact q.2 ∧ IsCompact ((fun x => q.1 • x) '' q.2) ∧
        0 < μ q.2 ∧ q.2 ⊆ B ∧ (fun x => q.1 • x) '' q.2 ⊆ B ∧
        Disjoint q.2 ((fun x => q.1 • x) '' q.2) ∧
        μ ((fun x => q.1 • x) '' q.2) = μ q.2) ∧
      (↑F : Set (G × Set X)).PairwiseDisjoint
        (fun q => q.2 ∪ (fun x => q.1 • x) '' q.2) ∧
      μ (B \ (⋃ q ∈ F, q.2 ∪ (fun x => q.1 • x) '' q.2)) < ε := by
  let V := ⋂ i : I, (fun k : G => g i * k) ⁻¹' Metric.ball (g i) r
  have oV : IsOpen V := isOpen_iInter_of_finite fun i =>
    Metric.isOpen_ball.preimage (continuous_const.mul continuous_id)
  have eV : (1 : G) ∈ V := mem_iInter.2 fun i => by
    change dist (g i * 1) (g i) < r
    rwa [mul_one,dist_self]
  obtain ⟨F,hF,hd,hε'⟩ :=
    finite_compact_pairs_cover_base μ hμ hB hfin V
      (fun D mD hDB pD => hPair D mD hDB pD V oV eV) hε
  refine ⟨F,fun q hq => ?_,hd,hε'⟩
  obtain ⟨hV,hK,hpos,hlo,hhi,hds⟩ := hF q hq
  have hI : (fun x => q.1 • x) '' q.2 = (fun x => q.1⁻¹ • x) ⁻¹' q.2 := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change q.1⁻¹ • (q.1 • y) ∈ q.2
      simpa only [inv_smul_smul] using hy
    · intro hx
      exact ⟨_,hx,smul_inv_smul q.1 x⟩
  refine ⟨fun i => mem_iInter.1 hV i, hK,hK.image (continuous_const_smul q.1),
    hpos,hlo,hhi,hds,?_⟩
  rw [hI,(hμ _).measure_preimage hK.isClosed.measurableSet.nullMeasurableSet]

/-- The same actual finite spatial step with no extra local-pair hypothesis
in the finite invariant Polish measure case. -/
theorem finite_polish_invariant_controlled_refinement {G X I : Type*}
    [Group G] [MetricSpace G] [TopologicalSpace.SeparableSpace G]
    [IsTopologicalGroup G] [Finite I]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {B : Set X} (hB : MeasurableSet B)
    (hN : ∀ x ∈ B, ¬ IsOpen (MulAction.stabilizer G x : Set G))
    (g : I → G) {r : ℝ} (hr : 0 < r) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ F : Finset (G × Set X),
      (∀ q ∈ F, (∀ i, dist (g i * q.1) (g i) < r) ∧
        IsCompact q.2 ∧ IsCompact ((fun x => q.1 • x) '' q.2) ∧
        0 < μ q.2 ∧ q.2 ⊆ B ∧ (fun x => q.1 • x) '' q.2 ⊆ B ∧
        Disjoint q.2 ((fun x => q.1 • x) '' q.2) ∧
        μ ((fun x => q.1 • x) '' q.2) = μ q.2) ∧
      (↑F : Set (G × Set X)).PairwiseDisjoint
        (fun q => q.2 ∪ (fun x => q.1 • x) '' q.2) ∧
      μ (B \ (⋃ q ∈ F, q.2 ∪ (fun x => q.1 • x) '' q.2)) < ε :=
  exists_controlled_compact_refinement μ hμ hB (measure_ne_top μ B)
    (fun _ mD hDB pD _ oV eV =>
      finite_invariant_positive_local_pair μ hμ mD pD (fun x hx => hN x (hDB hx)) oV eV)
    g hr hε

#print axioms exists_controlled_compact_refinement
#print axioms finite_polish_invariant_controlled_refinement

end InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.Transfer
open scoped Function

/-- Actual compact bases and one group multiplier for each old bit prefix. -/
structure SpatialColumnLevel (G X : Type*) [TopologicalSpace X] (K : Set X) (n : ℕ) where
  width : ℕ
  base : Fin width → Set X
  column : Fin width → (Fin n → Bool) → G
  compact : ∀ i, IsCompact (base i)
  inside : ∀ i, base i ⊆ K

/-- A true level refinement: same physical child base for every old
bit-prefix, with a single new multiplier for its upper branch. -/
structure SpatialColumnLink {G X : Type*} [Group G] [TopologicalSpace X]
    [MulAction G X] {K : Set X} {n : ℕ}
    (R : SpatialColumnLevel G X K n) (S : SpatialColumnLevel G X K (n + 1)) where
  parent : Fin S.width → Fin R.width
  step : Fin S.width → G
  lower_in : ∀ j, S.base j ⊆ R.base (parent j)
  upper_in : ∀ j, (fun x => step j • x) '' S.base j ⊆ R.base (parent j)
  lower_upper_disjoint : ∀ j, Disjoint (S.base j) ((fun x => step j • x) '' S.base j)
  siblings_disjoint : ∀ j k, j ≠ k → parent j = parent k →
    Disjoint (S.base j ∪ (fun x => step j • x) '' S.base j)
      (S.base k ∪ (fun x => step k • x) '' S.base k)
  multiplier : ∀ j (b : Fin (n + 1) → Bool),
    S.column j b = R.column (parent j) (b ∘ Fin.castSucc) *
      (if b (Fin.last n) then step j else 1)

theorem exists_spatial_column_link {G X : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X]
    (μ : Measure X) [SFinite μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {K : Set X} (hfin : μ K ≠ ∞)
    (hPair : ∀ D : Set X, MeasurableSet D → D ⊆ K → 0 < μ D →
      ∀ V : Set G, IsOpen V → (1 : G) ∈ V →
        ∃ k ∈ V, ∃ C : Set X, MeasurableSet C ∧ 0 < μ C ∧ C ⊆ D ∧
          (fun x => k • x) '' C ⊆ D ∧ Disjoint C ((fun x => k • x) '' C))
    {n : ℕ} (R : SpatialColumnLevel G X K n) {r : ℝ} (hr : 0 < r)
    (ε : Fin R.width → ℝ≥0∞) (hε : ∀ i, 0 < ε i) :
    ∃ S : SpatialColumnLevel G X K (n + 1), ∃ J : SpatialColumnLink R S,
      (∀ j, 0 < μ (S.base j) ∧
        μ ((fun x => J.step j • x) '' S.base j) = μ (S.base j)) ∧
      (∀ j b, dist (S.column j b) (R.column (J.parent j) (b ∘ Fin.castSucc)) ≤ r) ∧
      (∀ i, μ (R.base i \ (⋃ j : Fin S.width, ⋃ _ : J.parent j = i,
        S.base j ∪ (fun x => J.step j • x) '' S.base j)) < ε i) := by
  classical
  have hF (i : Fin R.width) :=
    exists_controlled_compact_refinement μ hμ (R.compact i).isClosed.measurableSet
      (ne_top_of_le_ne_top hfin (measure_mono (R.inside i)))
      (fun D mD hDC pD => hPair D mD (hDC.trans (R.inside i)) pD)
      (R.column i) hr (hε i)
  choose F hF hDis hCov using hF
  let T := Σ i : Fin R.width, ↑(F i)
  let f := Fintype.equivFin T
  let decode (j : Fin (Fintype.card T)) : T := f.symm j
  let p (j : Fin (Fintype.card T)) := (decode j).1
  let q (j : Fin (Fintype.card T)) : G × Set X := (decode j).2
  have hq (j : Fin (Fintype.card T)) : q j ∈ F (p j) := (decode j).2.2
  let S : SpatialColumnLevel G X K (n + 1) :=
    ⟨Fintype.card T, fun j => (q j).2,
      fun j b => R.column (p j) (b ∘ Fin.castSucc) * (if b (Fin.last n) then (q j).1 else 1),
      fun j => (hF _ _ (hq j)).2.1,
      fun j => (hF _ _ (hq j)).2.2.2.2.1.trans (R.inside _)⟩
  have hsib (j k : Fin S.width) (hne : j ≠ k) (hp : p j = p k) :
      Disjoint ((q j).2 ∪ (fun x => (q j).1 • x) '' (q j).2)
        ((q k).2 ∪ (fun x => (q k).1 • x) '' (q k).2) := by
    have hn : q j ≠ q k := by
      intro h
      apply hne
      apply f.symm.injective
      have eqT (u v : T) (h₁ : u.1 = v.1)
          (h₂ : (u.2 : G × Set X) = (v.2 : G × Set X)) : u = v := by
        rcases u with ⟨u,a⟩
        rcases v with ⟨v,b⟩
        obtain rfl : u = v := h₁
        exact congrArg (Sigma.mk u) (Subtype.ext h₂)
      exact eqT _ _ hp h
    have hqk : q k ∈ F (p j) := hp.symm ▸ hq k
    exact hDis _ (hq j) hqk hn
  let L : SpatialColumnLink R S :=
    ⟨p,fun j => (q j).1,fun j => (hF _ _ (hq j)).2.2.2.2.1,
      fun j => (hF _ _ (hq j)).2.2.2.2.2.1,
      fun j => (hF _ _ (hq j)).2.2.2.2.2.2.1,
      hsib,fun _ _ => rfl⟩
  refine ⟨S,L,fun j => ⟨(hF _ _ (hq j)).2.2.2.1,(hF _ _ (hq j)).2.2.2.2.2.2.2⟩,
    fun j b => ?_,fun i => ?_⟩
  · change dist (R.column (p j) (b ∘ Fin.castSucc) *
        (if b (Fin.last n) then (q j).1 else 1)) (R.column (p j) (b ∘ Fin.castSucc)) ≤ r
    cases hb : b (Fin.last n)
    · simpa only [Bool.false_eq_true,ite_false,mul_one,dist_self] using hr.le
    · simp only [ite_true]
      exact ((hF _ _ (hq j)).1 _).le
  · have H : (⋃ j : Fin S.width, ⋃ _ : L.parent j = i,
        S.base j ∪ (fun x => L.step j • x) '' S.base j) =
        (⋃ a ∈ F i, a.2 ∪ (fun x => a.1 • x) '' a.2) := by
      ext x
      change x ∈ (⋃ j : Fin S.width, ⋃ _ : p j = i,
        (q j).2 ∪ (fun x => (q j).1 • x) '' (q j).2) ↔ _
      simp only [mem_iUnion]
      constructor
      · rintro ⟨j,hj,hx⟩
        exact ⟨q j,hj ▸ hq j,hx⟩
      · rintro ⟨a,ha,hx⟩
        let t : T := ⟨i,⟨a,ha⟩⟩
        let j := f t
        have hdt : decode j = t := f.symm_apply_apply t
        refine ⟨j,?_,?_⟩
        · exact congrArg Sigma.fst hdt
        · have he : q j = a := congrArg (fun v : T => (v.2 : G × Set X)) hdt
          rwa [he]
    rw [H]
    exact hCov i

#print axioms exists_spatial_column_link

end InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.Transfer

/-- The finite-width spatial paired-column tree, including actual physical
sets and the exact coherent group products on every branch. -/
structure SpatialColumnTree (G X : Type*) [Group G] [TopologicalSpace X]
    [MulAction G X] (K : Set X) where
  level : ∀ n, SpatialColumnLevel G X K n
  link : ∀ n, SpatialColumnLink (level n) (level (n + 1))
  rootWidth : (level 0).width = 1
  rootBase : ∀ i, (level 0).base i = K
  rootMul : ∀ i b, (level 0).column i b = 1

/-- Assemble the actual spatial splitting recursively, for arbitrary
positive summable spatial scales and arbitrary positive loss budgets.
Here summability is used in the separate chart limit theorem; the finite
construction uses only positivity at each stage. -/
theorem exists_spatial_column_tree {G X : Type*}
    [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X]
    (μ : Measure X) [SFinite μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {K : Set X} (hK : IsCompact K) (hfin : μ K ≠ ∞)
    (hPair : ∀ D : Set X, MeasurableSet D → D ⊆ K → 0 < μ D →
      ∀ V : Set G, IsOpen V → (1 : G) ∈ V →
        ∃ k ∈ V, ∃ C : Set X, MeasurableSet C ∧ 0 < μ C ∧ C ⊆ D ∧
          (fun x => k • x) '' C ⊆ D ∧ Disjoint C ((fun x => k • x) '' C))
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (ε : ℕ → ℕ → ℕ → ℝ≥0∞) (hε : ∀ n w j, 0 < ε n w j) :
    ∃ T : SpatialColumnTree G X K,
      (∀ n j, 0 < μ ((T.level (n + 1)).base j) ∧
        μ ((fun x => (T.link n).step j • x) '' (T.level (n + 1)).base j) =
          μ ((T.level (n + 1)).base j)) ∧
      (∀ n j b, dist ((T.level (n + 1)).column j b)
        ((T.level n).column ((T.link n).parent j) (b ∘ Fin.castSucc)) ≤ r n) ∧
      (∀ n i, μ ((T.level n).base i \ (⋃ j : Fin (T.level (n + 1)).width,
          ⋃ _ : (T.link n).parent j = i,
          (T.level (n + 1)).base j ∪ (fun x => (T.link n).step j • x) ''
            (T.level (n + 1)).base j)) < ε n (T.level n).width i) := by
  classical
  have H (n : ℕ) (R : SpatialColumnLevel G X K n) :=
    exists_spatial_column_link μ hμ hfin hPair R (hr n) (fun j => ε n R.width j) (fun _ => hε _ _ _)
  choose next link hmass hstep hloss using H
  let R₀ : SpatialColumnLevel G X K 0 := ⟨1,fun _ => K,fun _ _ => 1,fun _ => hK,fun _ => Subset.rfl⟩
  let level (n : ℕ) : SpatialColumnLevel G X K n :=
    Nat.rec R₀ (fun n R => next n R) n
  let L (n : ℕ) : SpatialColumnLink (level n) (level (n + 1)) := link n (level n)
  refine ⟨⟨level,L,rfl,fun _ => rfl,fun _ _ => rfl⟩,fun n => hmass n (level n),
    fun n => hstep n (level n),fun n => hloss n (level n)⟩

#print axioms exists_spatial_column_tree

end InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.Transfer
open scoped Function

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] {K : Set X}
variable (T : SpatialColumnTree G X K)

abbrev SpatialColumnTree.Index (n : ℕ) := Fin (T.level n).width × (Fin n → Bool)

noncomputable instance (n : ℕ) : Fintype (T.Index n) :=
  inferInstanceAs (Fintype (Fin (T.level n).width × (Fin n → Bool)))

def SpatialColumnTree.previous (n : ℕ) (q : T.Index (n + 1)) : T.Index n :=
  ((T.link n).parent q.1,q.2 ∘ Fin.castSucc)

def SpatialColumnTree.columnSet (n : ℕ) (q : T.Index n) : Set X :=
  (fun x => (T.level n).column q.1 q.2 • x) '' (T.level n).base q.1

theorem SpatialColumnTree.zero_column (n : ℕ) (i : Fin (T.level n).width) :
    (T.level n).column i (fun _ => false) = 1 := by
  induction n with
  | zero => exact T.rootMul _ _
  | succ n ih =>
    rw [(T.link n).multiplier]
    simpa only [Bool.false_eq_true,ite_false,mul_one,Function.comp_def] using ih ((T.link n).parent i)

def SpatialColumnTree.half (n : ℕ) (q : T.Index (n+1)) : Set X :=
  if q.2 (Fin.last n) then
    (fun x => (T.link n).step q.1 • x) '' (T.level (n+1)).base q.1
  else (T.level (n+1)).base q.1

theorem SpatialColumnTree.half_in (n : ℕ) (q : T.Index (n+1)) :
    T.half n q ⊆ (T.level n).base (T.previous n q).1 := by
  unfold SpatialColumnTree.half SpatialColumnTree.previous
  split_ifs
  · exact (T.link n).upper_in _
  · exact (T.link n).lower_in _

lemma SpatialColumnTree.column_image_half (n : ℕ) (q : T.Index (n+1)) :
    T.columnSet (n+1) q =
      (fun x => (T.level n).column (T.previous n q).1 (T.previous n q).2 • x) '' T.half n q := by
  unfold SpatialColumnTree.columnSet SpatialColumnTree.previous SpatialColumnTree.half
  rw [(T.link n).multiplier]
  split_ifs
  · rw [image_image]
    simp only [mul_smul]
  · rw [mul_one]

theorem SpatialColumnTree.column_nested (n : ℕ) (q : T.Index (n+1)) :
    T.columnSet (n+1) q ⊆ T.columnSet n (T.previous n q) := by
  rw [T.column_image_half]
  exact image_mono (T.half_in n q)

theorem SpatialColumnTree.column_compact {G' : Type*} [Group G']
    [TopologicalSpace G'] [MulAction G' X] [ContinuousSMul G' X]
    (S : SpatialColumnTree G' X K) (n : ℕ) (q : S.Index n) :
    IsCompact (S.columnSet n q) :=
  ((S.level n).compact q.1).image (continuous_const_smul _)

theorem SpatialColumnTree.column_disjoint (n : ℕ) :
    Pairwise (Disjoint on T.columnSet n) := by
  induction n with
  | zero =>
    intro a b hab
    exfalso
    apply hab
    apply Prod.ext
    · apply Fin.ext
      have ha : a.1.val < 1 := a.1.isLt.trans_eq T.rootWidth
      have hb : b.1.val < 1 := b.1.isLt.trans_eq T.rootWidth
      omega
    · ext j
      exact Fin.elim0 j
  | succ n hn =>
    intro a b hab
    change Disjoint (T.columnSet (n+1) a) (T.columnSet (n+1) b)
    by_cases hp : T.previous n a = T.previous n b
    · rw [T.column_image_half,T.column_image_half,hp]
      suffices H : Disjoint (T.half n a) (T.half n b) by
        refine disjoint_left.2 ?_
        rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
        have Hxy : y = x := MulAction.injective _ he
        exact disjoint_left.1 H hx (Hxy ▸ hy)
      by_cases hi : a.1 = b.1
      · have hd : a.2 (Fin.last n) ≠ b.2 (Fin.last n) := by
          intro h
          apply hab
          refine Prod.ext hi ?_
          funext i
          refine Fin.lastCases h (fun j => ?_) i
          exact congrFun (congrArg Prod.snd hp) j
        have hdisj := (T.link n).lower_upper_disjoint a.1
        unfold SpatialColumnTree.half
        cases ha : a.2 (Fin.last n) <;> cases hb : b.2 (Fin.last n)
        · exact (hd (ha.trans hb.symm)).elim
        · simpa [ha,hb,← hi] using hdisj
        · simpa [ha,hb,← hi] using hdisj.symm
        · exact (hd (ha.trans hb.symm)).elim
      · apply ((T.link n).siblings_disjoint _ _ hi (congrArg Prod.fst hp)).mono
        · unfold SpatialColumnTree.half
          split_ifs <;> first | exact subset_union_left | exact subset_union_right
        · unfold SpatialColumnTree.half
          split_ifs <;> first | exact subset_union_left | exact subset_union_right
    · exact (hn hp).mono (T.column_nested n a) (T.column_nested n b)

/-- The projection of a true refined column landing in a predecessor is
the actual predecessor, by disjointness of the old columns. -/
theorem SpatialColumnTree.previous_unique (n : ℕ) {x : X} {a : T.Index (n+1)} {b : T.Index n}
    (ha : x ∈ T.columnSet (n+1) a) (hb : x ∈ T.columnSet n b) :
    T.previous n a = b := by
  by_contra hn
  exact disjoint_left.1 (T.column_disjoint n hn) (T.column_nested n a ha) hb

#print axioms SpatialColumnTree.column_disjoint
#print axioms SpatialColumnTree.previous_unique

end InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.Transfer
open scoped Function

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] {K : Set X}
variable (T : SpatialColumnTree G X K)

def SpatialColumnTree.baseSurvivor : Set X := ⋂ n, ⋃ i, (T.level n).base i

def SpatialColumnTree.fullSurvivor : Set X := ⋂ n, ⋃ q, T.columnSet n q

theorem SpatialColumnTree.base_subset_full : T.baseSurvivor ⊆ T.fullSurvivor := by
  intro x hx
  apply mem_iInter.2
  intro n
  obtain ⟨i,hi⟩ := mem_iUnion.1 (mem_iInter.1 hx n)
  exact mem_iUnion.2 ⟨(i,fun _ => false),x,hi,by
    change (T.level n).column i (fun _ => false) • x = x
    rw [T.zero_column,one_smul]⟩

theorem SpatialColumnTree.measurableSet_baseSurvivor [T2Space X]
    [MeasurableSpace X] [BorelSpace X] :
    MeasurableSet T.baseSurvivor :=
  MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
    ((T.level _).compact _).isClosed.measurableSet

theorem SpatialColumnTree.measurableSet_fullSurvivor {G' : Type*} [Group G']
    [TopologicalSpace G'] [MulAction G' X] [ContinuousSMul G' X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (S : SpatialColumnTree G' X K) :
    MeasurableSet S.fullSurvivor :=
  MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun _ =>
    (S.column_compact _ _).isClosed.measurableSet

noncomputable def SpatialColumnTree.readIndex (n : ℕ) (x : T.fullSurvivor) : T.Index n :=
  (mem_iUnion.1 (mem_iInter.1 x.2 n)).choose

lemma SpatialColumnTree.readIndex_mem (n : ℕ) (x : T.fullSurvivor) :
    x.1 ∈ T.columnSet n (T.readIndex n x) :=
  (mem_iUnion.1 (mem_iInter.1 x.2 n)).choose_spec

theorem SpatialColumnTree.readIndex_eq (n : ℕ) (x : T.fullSurvivor) {q : T.Index n}
    (hq : x.1 ∈ T.columnSet n q) : T.readIndex n x = q := by
  by_contra h
  exact disjoint_left.1 (T.column_disjoint n h) (T.readIndex_mem n x) hq

theorem SpatialColumnTree.readIndex_previous (n : ℕ) (x : T.fullSurvivor) :
    T.previous n (T.readIndex (n+1) x) = T.readIndex n x :=
  T.previous_unique n (T.readIndex_mem (n+1) x) (T.readIndex_mem n x)

noncomputable def SpatialColumnTree.readBits (x : T.fullSurvivor) : ℕ → Bool :=
  fun n => (T.readIndex (n+1) x).2 (Fin.last n)

theorem SpatialColumnTree.readBits_prefix (n : ℕ) (x : T.fullSurvivor) :
    (fun i : Fin n => T.readBits x i.val) = (T.readIndex n x).2 := by
  induction n with
  | zero => exact funext fun i => Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rfl
    · exact (congrFun ih j).trans (congrFun (congrArg Prod.snd (T.readIndex_previous n x).symm) j)

lemma SpatialColumnTree.read_base_zero (n : ℕ) (z : T.baseSurvivor) :
    (T.readIndex n ⟨z.1,T.base_subset_full z.2⟩).2 = (fun _ => false) := by
  obtain ⟨i,hi⟩ := mem_iUnion.1 (mem_iInter.1 z.2 n)
  apply congrArg Prod.snd (T.readIndex_eq n _ (q := (i,fun _ => false)) ?_)
  exact ⟨z.1,hi,by
    change (T.level n).column i (fun _ => false) • z.1 = z.1
    rw [T.zero_column,one_smul]⟩

/-- Measurable physical readout of any finite index and thereby of the whole
tape. The singleton preimage really is the corresponding compact column. -/
theorem SpatialColumnTree.measurable_readBits {G' : Type*} [Group G']
    [TopologicalSpace G'] [MulAction G' X] [ContinuousSMul G' X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (S : SpatialColumnTree G' X K) :
    Measurable S.readBits := by
  apply measurable_pi_iff.2
  intro n V _
  change MeasurableSet {x : S.fullSurvivor | (S.readIndex (n+1) x).2 (Fin.last n) ∈ V}
  have he : {x : S.fullSurvivor | (S.readIndex (n+1) x).2 (Fin.last n) ∈ V} =
      ⋃ q : S.Index (n+1), ⋃ _ : q.2 (Fin.last n) ∈ V,
        Subtype.val ⁻¹' S.columnSet (n+1) q := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,mem_preimage]
    exact ⟨fun hx => ⟨S.readIndex (n+1) x,hx,S.readIndex_mem (n+1) x⟩,
      fun ⟨q,hq,hx⟩ => by rwa [S.readIndex_eq _ x hx]⟩
  rw [he]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    (S.column_compact _ _).isClosed.measurableSet.preimage measurable_subtype_coe

#print axioms SpatialColumnTree.readBits_prefix
#print axioms SpatialColumnTree.measurable_readBits

end InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.Transfer
open scoped Function

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
variable {K : Set X} (T : SpatialColumnTree G X K)

noncomputable def SpatialColumnTree.forwardIndex (n : ℕ)
    (w : T.baseSurvivor × (ℕ → Bool)) : T.Index n :=
  ((T.readIndex n ⟨w.1.1,T.base_subset_full w.1.2⟩).1,fun j => w.2 j.val)

noncomputable def SpatialColumnTree.forwardMultiplier (n : ℕ)
    (w : T.baseSurvivor × (ℕ → Bool)) : G :=
  (T.level n).column (T.forwardIndex n w).1 (T.forwardIndex n w).2

noncomputable def SpatialColumnTree.reverseMultiplier (n : ℕ) (y : T.fullSurvivor) : G :=
  (T.level n).column (T.readIndex n y).1 (T.readIndex n y).2

theorem SpatialColumnTree.forwardIndex_previous (n : ℕ) (w : T.baseSurvivor × (ℕ → Bool)) :
    T.previous n (T.forwardIndex (n+1) w) = T.forwardIndex n w := by
  apply Prod.ext
  · let z : T.fullSurvivor := ⟨w.1.1,T.base_subset_full w.1.2⟩
    change (T.previous n (T.readIndex (n+1) z)).1 = (T.readIndex n z).1
    exact congrArg Prod.fst (T.readIndex_previous n z)
  · rfl

theorem SpatialColumnTree.forward_base_mem (n : ℕ) (w : T.baseSurvivor × (ℕ → Bool)) :
    w.1.1 ∈ (T.level n).base (T.forwardIndex n w).1 := by
  let z : T.fullSurvivor := ⟨w.1.1,T.base_subset_full w.1.2⟩
  have h := T.readIndex_mem n z
  change z.1 ∈ (fun x => (T.level n).column (T.readIndex n z).1 (T.readIndex n z).2 • x) ''
    (T.level n).base (T.readIndex n z).1 at h
  rw [T.read_base_zero n w.1,T.zero_column] at h
  change z.1 ∈ (T.level n).base (T.readIndex n z).1
  simpa only [one_smul,image_id'] using h

theorem SpatialColumnTree.forward_index_mem (n : ℕ) (w : T.baseSurvivor × (ℕ → Bool)) :
    T.forwardMultiplier n w • w.1.1 ∈ T.columnSet n (T.forwardIndex n w) :=
  ⟨w.1.1,T.forward_base_mem n w,rfl⟩

theorem SpatialColumnTree.reverse_index_mem (n : ℕ) (y : T.fullSurvivor) :
    (T.reverseMultiplier n y)⁻¹ • y.1 ∈ (T.level n).base (T.readIndex n y).1 := by
  obtain ⟨x,hx,h⟩ := T.readIndex_mem n y
  change (T.reverseMultiplier n y) • x = y.1 at h
  simpa only [← h,inv_smul_smul] using hx

section meas

variable [TopologicalSpace G] [ContinuousSMul G X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
variable [MeasurableSpace G]

omit [MeasurableSpace G] in
theorem SpatialColumnTree.measurable_readIndex_fiber (n : ℕ) (q : T.Index n) :
    MeasurableSet {x : T.fullSurvivor | T.readIndex n x = q} := by
  have he : {x : T.fullSurvivor | T.readIndex n x = q} =
      Subtype.val ⁻¹' T.columnSet n q := by
    ext x
    exact ⟨fun h => (show T.readIndex n x = q from h) ▸ T.readIndex_mem n x,
      fun h => T.readIndex_eq n x h⟩
  rw [he]
  exact (T.column_compact _ _).isClosed.measurableSet.preimage measurable_subtype_coe

theorem SpatialColumnTree.measurable_reverseMultiplier (n : ℕ) :
    Measurable (T.reverseMultiplier n) := by
  intro V _
  have he : (T.reverseMultiplier n) ⁻¹' V =
      ⋃ q : T.Index n, ⋃ _ : (T.level n).column q.1 q.2 ∈ V,
        {x : T.fullSurvivor | T.readIndex n x = q} := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_ofPred_eq]
    exact ⟨fun h => ⟨T.readIndex n x,h,rfl⟩,fun ⟨q,hq,hx⟩ =>
      by change (T.level n).column (T.readIndex n x).1 (T.readIndex n x).2 ∈ V
         rwa [hx]⟩
  rw [he]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    T.measurable_readIndex_fiber n q

omit [MeasurableSpace G] in
theorem SpatialColumnTree.measurable_forwardIndex_fiber (n : ℕ) (q : T.Index n) :
    MeasurableSet {x : T.baseSurvivor × (ℕ → Bool) | T.forwardIndex n x = q} := by
  let j (z : T.baseSurvivor) : T.fullSurvivor := ⟨z.1,T.base_subset_full z.2⟩
  have mj : Measurable j := measurable_subtype_coe.subtype_mk
  have he : {x : T.baseSurvivor × (ℕ → Bool) | T.forwardIndex n x = q} =
      {x | T.readIndex n (j x.1) = (q.1, fun _ => false)} ∩
      {x | (fun i : Fin n => x.2 i.val) = q.2} := by
    ext x
    change T.forwardIndex n x = q ↔ _
    rcases q with ⟨i,b⟩
    simp only [SpatialColumnTree.forwardIndex,mem_inter_iff,mem_ofPred_eq,Prod.ext_iff]
    simp only [T.read_base_zero n x.1,eq_self,and_true,j]
  rw [he]
  apply MeasurableSet.inter
  · exact (T.measurable_readIndex_fiber n _).preimage (mj.comp measurable_fst)
  · have mm : Measurable (fun x : T.baseSurvivor × (ℕ → Bool) => fun i : Fin n => x.2 i.val) :=
      measurable_pi_iff.2 fun i => (measurable_pi_apply i.val).comp measurable_snd
    exact mm (measurableSet_singleton _)

theorem SpatialColumnTree.measurable_forwardMultiplier (n : ℕ) :
    Measurable (T.forwardMultiplier n) := by
  intro V _
  have he : (T.forwardMultiplier n) ⁻¹' V =
      ⋃ q : T.Index n, ⋃ _ : (T.level n).column q.1 q.2 ∈ V,
        {x | T.forwardIndex n x = q} := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_ofPred_eq]
    exact ⟨fun h => ⟨T.forwardIndex n x,h,rfl⟩,fun ⟨q,hq,hx⟩ =>
      by change (T.level n).column (T.forwardIndex n x).1 (T.forwardIndex n x).2 ∈ V
         rwa [hx]⟩
  rw [he]
  exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
    T.measurable_forwardIndex_fiber n q

end meas

#print axioms SpatialColumnTree.measurable_reverseMultiplier
#print axioms SpatialColumnTree.measurable_forwardMultiplier

end InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.Transfer

/-- A single Borel limit of the actual finite column multipliers. The
uniform tail bound is valid without requiring an invariant metric. -/
theorem measurable_uniform_multiplier_limit {G Z : Type*} [Group G] [MetricSpace G]
    [CompleteSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace Z] (g : ℕ → Z → G) (mg : ∀ n, Measurable (g n))
    (r : ℕ → ℝ) (hr : Summable r)
    (hstep : ∀ n z, dist (g n z) (g (n + 1) z) ≤ r n)
    {U : Set G} (safety : ∀ z, Metric.closedBall (g 0 z) (∑' n, r n) ⊆ U) :
    ∃ l : Z → G, Measurable l ∧ TendstoUniformly g l atTop ∧ (∀ z, l z ∈ U) ∧
      (∀ n z, dist (g n z) (l z) ≤ ∑' m, r (n + m)) ∧
      (∀ i j k, (∀ᶠ n in atTop, g n j = k * g n i) → l j = k * l i) := by
  classical
  have ht (z : Z) : ∃ x, Tendsto (fun n => g n z) atTop (𝓝 x) :=
    cauchySeq_tendsto_of_complete
      (cauchySeq_of_dist_le_of_summable r (fun n => hstep n z) hr)
  choose l hl using ht
  have hm : Measurable l :=
    measurable_of_tendsto_metrizable mg (tendsto_pi_nhds.2 hl)
  have hb (n : ℕ) (z : Z) : dist (g n z) (l z) ≤ ∑' m, r (n + m) :=
    dist_le_tsum_of_dist_le_of_tendsto r (fun n => hstep n z) hr (hl z) n
  have hn : Tendsto (fun n : ℕ => ∑' m : ℕ, r (n + m)) atTop (𝓝 0) := by
    have ht' : Tendsto (fun n : ℕ => (∑' m, r m) - ∑ m ∈ Finset.range n, r m)
        atTop (𝓝 ((∑' m, r m) - (∑' m, r m))) :=
      tendsto_const_nhds.sub hr.hasSum.tendsto_sum_nat
    have hEt (n : ℕ) : (∑' m : ℕ, r (n + m)) =
        (∑' m, r m) - ∑ m ∈ Finset.range n, r m := by
      have he := hr.sum_add_tsum_nat_add n
      rw [← he,add_sub_cancel_left]
      exact tsum_congr fun m => congrArg r (Nat.add_comm n m)
    simpa only [hEt,sub_self] using ht'
  have hu : TendstoUniformly g l atTop := by
    apply Metric.tendstoUniformly_iff.2
    intro ε he
    filter_upwards [(Metric.tendsto_atTop.1 hn ε he |> fun ⟨N,hN⟩ =>
      (eventually_ge_atTop N).mono fun n hn' => hN n hn')] with n h n'
    have H := hb n n'
    rw [dist_comm]
    have hh : |∑' m : ℕ, r (n + m)| < ε := by simpa only [Real.dist_eq,sub_zero] using h
    exact lt_of_le_of_lt H (abs_lt.mp hh).2
  refine ⟨l,hm,hu,fun z => safety z ?_,hb,?_⟩
  · change dist (l z) (g 0 z) ≤ ∑' n, r n
    rw [dist_comm]
    simpa only [Nat.zero_add] using hb 0 z
  · intro i j k h
    have t : Tendsto (fun n => k * g n i) atTop (𝓝 (k * l i)) :=
      (continuous_const.mul continuous_id).tendsto (l i) |>.comp (hl i)
    exact tendsto_nhds_unique (hl j) (t.congr' (h.mono fun _ hn => hn.symm))

/-- Closed old columns retain the actual forward and reverse limits of
any compatible later multiplier path. This makes both inclusion directions
of the chart independent of eventual choice of identity neighborhoods. -/
theorem closed_columns_keep_forward_reverse_limits {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] {g : ℕ → G} {l : G} (hg : Tendsto g atTop (𝓝 l))
    {z y : X} {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hi : ∀ᶠ n in atTop, g n • z ∈ A ∧ (g n)⁻¹ • y ∈ B) :
    l • z ∈ A ∧ l⁻¹ • y ∈ B := by
  have f₁ : Continuous (fun x : G => x • z) := continuous_id.smul continuous_const
  have f₂ : Continuous (fun x : G => x⁻¹ • y) := continuous_inv.smul continuous_const
  exact ⟨hA.mem_of_tendsto ((f₁.tendsto _).comp hg) (hi.mono fun _ hs => hs.1),
    hB.mem_of_tendsto ((f₂.tendsto _).comp hg) (hi.mono fun _ hs => hs.2)⟩

#print axioms measurable_uniform_multiplier_limit
#print axioms closed_columns_keep_forward_reverse_limits

end InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.Transfer

variable {G X : Type*} [Group G] [MetricSpace G] [CompleteSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] {K : Set X} (T : SpatialColumnTree G X K)

/-- Actual two-sided spatial chart between the surviving compact column
tree and its base times the binary tape. Both sides are the physical sets,
not almost-everywhere abstract quotients. -/
theorem spatial_column_survivors_borel_equiv
    (r : ℕ → ℝ) (hr : Summable r)
    (hs : ∀ n i b, dist ((T.level (n+1)).column i b)
      ((T.level n).column ((T.link n).parent i) (b ∘ Fin.castSucc)) ≤ r n)
    {U : Set G} (hU : Metric.closedBall 1 (∑' n, r n) ⊆ U) :
    ∃ e : T.baseSurvivor × (ℕ → Bool) ≃ᵐ T.fullSurvivor,
      ∃ g : (T.baseSurvivor × (ℕ → Bool)) → G,
        (∀ w, g w ∈ U ∧ (e w).1 = g w • w.1.1) ∧ Measurable g ∧
        (∀ w n, T.readIndex n (e w) = T.forwardIndex n w) ∧
        (∀ y, (e.symm y).2 = T.readBits y) ∧
        (∀ w, Tendsto (fun n => T.forwardMultiplier n w) atTop (𝓝 (g w))) := by
  let C := T.baseSurvivor × (ℕ → Bool)
  let L := T.fullSurvivor
  have Hf (n : ℕ) (w : C) :
      dist (T.forwardMultiplier n w) (T.forwardMultiplier (n+1) w) ≤ r n := by
    rw [dist_comm]
    change dist ((T.level (n+1)).column (T.forwardIndex (n+1) w).1
        (T.forwardIndex (n+1) w).2) ((T.level n).column (T.forwardIndex n w).1
          (T.forwardIndex n w).2) ≤ r n
    rw [← T.forwardIndex_previous n w]
    exact hs n _ _
  have Hb (n : ℕ) (y : L) :
      dist (T.reverseMultiplier n y) (T.reverseMultiplier (n+1) y) ≤ r n := by
    rw [dist_comm]
    change dist ((T.level (n+1)).column (T.readIndex (n+1) y).1
        (T.readIndex (n+1) y).2) ((T.level n).column (T.readIndex n y).1
          (T.readIndex n y).2) ≤ r n
    rw [← T.readIndex_previous n y]
    exact hs n _ _
  have HU (w : C) : Metric.closedBall (T.forwardMultiplier 0 w) (∑' n, r n) ⊆ U := by
    change Metric.closedBall ((T.level 0).column _ _) _ ⊆ U
    rw [T.rootMul]
    exact hU
  obtain ⟨g,mg,ug,hUg,_,_⟩ :=
    measurable_uniform_multiplier_limit T.forwardMultiplier T.measurable_forwardMultiplier r hr Hf HU
  obtain ⟨h,mh,uh,_,_,_⟩ :=
    measurable_uniform_multiplier_limit T.reverseMultiplier T.measurable_reverseMultiplier r hr Hb
      (U := univ) (fun _ => subset_univ _)
  have hgm (w : C) (n : ℕ) : g w • w.1.1 ∈ T.columnSet n (T.forwardIndex n w) := by
    have HH (m : ℕ) (hm : n ≤ m) : T.columnSet m (T.forwardIndex m w) ⊆
        T.columnSet n (T.forwardIndex n w) := by
      induction m,hm using Nat.le_induction with
      | base => exact Subset.rfl
      | succ m _ ih =>
        have h' := T.column_nested m (T.forwardIndex (m+1) w)
        rw [T.forwardIndex_previous] at h'
        exact h'.trans ih
    have c : Continuous (fun k : G => k • w.1.1) := continuous_id.smul continuous_const
    exact (T.column_compact _ _).isClosed.mem_of_tendsto ((c.tendsto _).comp (ug.tendsto_at w))
      ((eventually_ge_atTop n).mono fun m hm => HH m hm (T.forward_index_mem m w))
  have hhm (y : L) (n : ℕ) : (h y)⁻¹ • y.1 ∈ (T.level n).base (T.readIndex n y).1 := by
    have HH (m : ℕ) (hm : n ≤ m) : (T.level m).base (T.readIndex m y).1 ⊆
        (T.level n).base (T.readIndex n y).1 := by
      induction m,hm using Nat.le_induction with
      | base => exact Subset.rfl
      | succ m _ ih =>
        have h' := (T.link m).lower_in (T.readIndex (m+1) y).1
        have he := congrArg Prod.fst (T.readIndex_previous m y)
        change (T.link m).parent (T.readIndex (m+1) y).1 = _ at he
        rw [he] at h'
        exact h'.trans ih
    have c : Continuous (fun k : G => k⁻¹ • y.1) := continuous_inv.smul continuous_const
    exact ((T.level n).compact _).isClosed.mem_of_tendsto ((c.tendsto _).comp (uh.tendsto_at y))
      ((eventually_ge_atTop n).mono fun m hm => HH m hm (T.reverse_index_mem m y))
  let f (w : C) : L := ⟨g w • w.1.1,mem_iInter.2 fun n => mem_iUnion.2 ⟨_,hgm w n⟩⟩
  let b (y : L) : C :=
    (⟨(h y)⁻¹ • y.1,mem_iInter.2 fun n => mem_iUnion.2 ⟨_,hhm y n⟩⟩,T.readBits y)
  have hf (w : C) (n : ℕ) : T.readIndex n (f w) = T.forwardIndex n w :=
    T.readIndex_eq n (f w) (hgm w n)
  have hB (y : L) (n : ℕ) : T.forwardIndex n (b y) = T.readIndex n y := by
    apply Prod.ext
    · let z : T.fullSurvivor := ⟨(b y).1.1,T.base_subset_full (b y).1.2⟩
      change (T.readIndex n z).1 = _
      have H : z.1 ∈ T.columnSet n ((T.readIndex n y).1,fun _ => false) := by
        refine ⟨z.1,hhm y n,?_⟩
        change (T.level n).column (T.readIndex n y).1 (fun _ => false) • z.1 = z.1
        rw [T.zero_column,one_smul]
      have he := T.readIndex_eq n z (q := ((T.readIndex n y).1,fun _ => false)) H
      have hf : (T.readIndex n z).1 =
          (((T.readIndex n y).1,fun _ => false) : T.Index n).1 :=
        congrArg (fun q : T.Index n => q.1) he
      exact hf
    · exact T.readBits_prefix n y
  have HbF (w : C) : h (f w) = g w := by
    have hh (n : ℕ) : T.reverseMultiplier n (f w) = T.forwardMultiplier n w := by
      change (T.level n).column (T.readIndex n (f w)).1 (T.readIndex n (f w)).2 = _
      rw [hf]
      rfl
    exact tendsto_nhds_unique (uh.tendsto_at (f w))
      ((ug.tendsto_at w).congr' (Eventually.of_forall fun n => (hh n).symm))
  have HfB (y : L) : g (b y) = h y := by
    have hh (n : ℕ) : T.forwardMultiplier n (b y) = T.reverseMultiplier n y := by
      change (T.level n).column (T.forwardIndex n (b y)).1 (T.forwardIndex n (b y)).2 = _
      rw [hB]
      rfl
    exact tendsto_nhds_unique (ug.tendsto_at (b y))
      ((uh.tendsto_at y).congr' (Eventually.of_forall fun n => (hh n).symm))
  have hleft (w : C) : b (f w) = w := by
    apply Prod.ext
    · apply Subtype.ext
      change (h (f w))⁻¹ • (g w • w.1.1) = w.1.1
      rw [HbF,inv_smul_smul]
    · funext n
      have hh := congrFun (congrArg Prod.snd (hf w (n+1))) (Fin.last n)
      exact hh
  have hright (y : L) : f (b y) = y := by
    apply Subtype.ext
    change g (b y) • ((h y)⁻¹ • y.1) = y.1
    rw [HfB,smul_inv_smul]
  have mf : Measurable f :=
    (mg.smul (measurable_subtype_coe.comp measurable_fst)).subtype_mk
  have mb : Measurable b :=
    (mh.inv.smul measurable_subtype_coe).subtype_mk.prodMk T.measurable_readBits
  let e : C ≃ᵐ L := ⟨⟨f,b,hleft,hright⟩,mf,mb⟩
  exact ⟨e,g,fun w => ⟨hUg w,rfl⟩,mg,hf,fun _ => rfl,ug.tendsto_at⟩

#print axioms spatial_column_survivors_borel_equiv

end InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.Transfer

variable {G X : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] {K : Set X} (T : SpatialColumnTree G X K)

/-- A finite tape flip uses one physical constant translation on each
actual finite column. The reference point and all later path indices stay
unchanged; crucially, no independent deformation of descendants is used. -/
theorem spatial_finite_flip_translation
    (g : T.baseSurvivor × (ℕ → Bool) → G)
    (hg : ∀ w, Tendsto (fun n => T.forwardMultiplier n w) atTop (𝓝 (g w)))
    {N : ℕ} (a : ℕ → Bool) (ha : ∀ n, N ≤ n → a n = false) (w : T.baseSurvivor × (ℕ → Bool)) :
    let w' := (w.1,fun n => Bool.xor (a n) (w.2 n))
    g w' = (T.forwardMultiplier N w' * (T.forwardMultiplier N w)⁻¹) * g w := by
  let w' := (w.1,fun n => Bool.xor (a n) (w.2 n))
  let k := T.forwardMultiplier N w' * (T.forwardMultiplier N w)⁻¹
  have hf (n : ℕ) (v : T.baseSurvivor × (ℕ → Bool)) :
      T.forwardMultiplier (n+1) v = T.forwardMultiplier n v *
        (if v.2 n then (T.link n).step (T.forwardIndex (n+1) v).1 else 1) := by
    change (T.level (n+1)).column (T.forwardIndex (n+1) v).1
      (T.forwardIndex (n+1) v).2 = _
    rw [(T.link n).multiplier]
    change (T.level n).column (T.previous n (T.forwardIndex (n+1) v)).1
      (T.previous n (T.forwardIndex (n+1) v)).2 *
        (if v.2 n then (T.link n).step (T.forwardIndex (n+1) v).1 else 1) = _
    rw [T.forwardIndex_previous]
    rfl
  have he (n : ℕ) (hn : N ≤ n) : T.forwardMultiplier n w' = k * T.forwardMultiplier n w := by
    induction n,hn using Nat.le_induction with
    | base => simp only [k,mul_assoc,inv_mul_cancel,mul_one]
    | succ n hN ih =>
      have hbit : w'.2 n = w.2 n := by
        change Bool.xor (a n) (w.2 n) = _
        rw [ha n hN]
        cases w.2 n <;> rfl
      have hIdx : (T.forwardIndex (n+1) w').1 = (T.forwardIndex (n+1) w).1 := rfl
      rw [hf,hf,ih,hIdx,hbit,mul_assoc]
  have c : Continuous (fun x : G => k * x) := continuous_const.mul continuous_id
  have H := (c.tendsto (g w)).comp (hg w)
  change g w' = k * g w
  exact tendsto_nhds_unique (hg w')
    (H.congr' ((eventually_ge_atTop N).mono fun n hn => (he n hn).symm))

#print axioms spatial_finite_flip_translation

end InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.Transfer
open scoped Function

/-- A countable Borel partition into actual translations preserves the
physical restriction when the translated cells partition the same set. -/
theorem piecewise_actual_action_preserves_restriction {G X I : Type*} [Group G]
    [MulAction G X] [MeasurableSpace X] [Countable I] (μ : Measure X)
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {L : Set X}
    (A B : I → Set X) (mA : ∀ i, MeasurableSet (A i)) (mB : ∀ i, MeasurableSet (B i))
    (g : I → G)
    (hCoverA : (⋃ i, A i) = L) (hCoverB : (⋃ i, B i) = L)
    (hDisjA : Pairwise (Disjoint on A)) (hDisjB : Pairwise (Disjoint on B))
    (hImage : ∀ i, (fun x => g i • x) '' A i = B i)
    (f : X → X) (mf : Measurable f) (hf : ∀ i x, x ∈ A i → f x = g i • x) :
    MeasurePreserving f (μ.restrict L) (μ.restrict L) := by
  refine ⟨mf,?_⟩
  apply Measure.ext
  intro U hU
  rw [Measure.map_apply mf hU,Measure.restrict_apply (mf hU),Measure.restrict_apply hU]
  let C (i : I) := f ⁻¹' U ∩ A i
  let D (i : I) := U ∩ B i
  have hc : (⋃ i, C i) = (f ⁻¹' U) ∩ L := by
    change (⋃ i, f ⁻¹' U ∩ A i) = (f ⁻¹' U) ∩ L
    rw [← hCoverA,inter_iUnion]
  have hd : (⋃ i, D i) = U ∩ L := by
    change (⋃ i, U ∩ B i) = U ∩ L
    rw [← hCoverB,inter_iUnion]
  rw [← hc, ← hd, measure_iUnion (Pairwise.mono hDisjA (fun _ _ h =>
    h.mono inter_subset_right inter_subset_right)) (fun i => (mf hU).inter (mA i)),
    measure_iUnion (Pairwise.mono hDisjB (fun _ _ h =>
    h.mono inter_subset_right inter_subset_right)) (fun i => hU.inter (mB i))]
  apply tsum_congr
  intro i
  have He : C i = (fun x => g i • x) ⁻¹' D i := by
    ext x
    constructor
    · intro hx
      have hfx : f x ∈ U := hx.1
      refine ⟨?_,hImage i ▸ ⟨x,hx.2,rfl⟩⟩
      change g i • x ∈ U
      rwa [← hf i x hx.2]
    · intro hx
      have hx' : g i • x ∈ (fun y => g i • y) '' A i := hImage i ▸ hx.2
      obtain ⟨y,hy,he⟩ := hx'
      have hxy : y = x := by
        simpa only [inv_smul_smul] using congrArg (fun v : X => (g i)⁻¹ • v) he
      have Ha : x ∈ A i := hxy ▸ hy
      have hgx : g i • x ∈ U := hx.1
      refine ⟨?_,Ha⟩
      change f x ∈ U
      rwa [hf i x Ha]
  change μ (C i) = μ (D i)
  rw [He,(hμ _).measure_preimage (hU.inter (mB i)).nullMeasurableSet]

#print axioms piecewise_actual_action_preserves_restriction

end InvariantsUniversality.Transport.Transfer

open MeasureTheory Set Filter
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer

/-- A finite alphabet measure is determined by its total if all singleton
masses are equal. No normalization or division by the total is required. -/
lemma finite_uniform_measure_eq {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {m n : Measure A}
    (hm : ∀ a b, m {a} = m {b}) (hn : ∀ a b, n {a} = n {b})
    (he : m univ = n univ) : m = n := by
  classical
  apply Measure.ext_of_singleton
  intro a
  have hE (ρ : Measure A) (hρ : ∀ a b, ρ {a} = ρ {b}) :
      ρ univ = (Fintype.card A : ℝ≥0∞) * ρ {a} := by
    have hU : (⋃ b : A, ({b} : Set A)) = univ := (iUnion_singleton_eq_range (fun b : A => b)).trans range_id
    have hD : Pairwise (fun x y : A => Disjoint ({x} : Set A) {y}) :=
      fun x y h => disjoint_singleton.2 h
    rw [← hU,measure_iUnion hD (fun b => measurableSet_singleton b),tsum_fintype]
    simp only [hρ _ a,Finset.sum_const,Fintype.card, nsmul_eq_mul]
  let _ : Nonempty A := ⟨a⟩
  have hC : (Fintype.card A : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (ENNReal.mul_right_inj hC (ENNReal.natCast_ne_top _)).1
  rwa [← hE m hm,← hE n hn]

/-- A finite tape law invariant under each finitely supported flip is the
actual scaled fair tape law. The proof uses all finite-coordinate projections. -/
theorem finite_flip_invariant_is_fair (μ : Measure Stream) [IsFiniteMeasure μ]
    (hinv : ∀ a : Stream, {i : ℕ | a i = true}.Finite → μ.map (shift a) = μ) :
    μ = μ univ • fair ℕ := by
  classical
  let c : ℝ≥0∞ := μ univ
  let P (s : Finset ℕ) := c • Measure.pi (fun _ : s => fairBit)
  let z : Measure Stream := c • fair ℕ
  let hfin (s : Finset ℕ) : IsFiniteMeasure (P s) :=
    ⟨by rw [show P s = c • Measure.pi (fun _ : s => fairBit) from rfl,
      Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
        exact measure_lt_top μ univ⟩
  have hz : IsProjectiveLimit z P := by
    intro s
    change (c • fair ℕ).map s.restrict = c • _
    rw [Measure.map_smul c s.measurable_restrict.aemeasurable, fair,
      Measure.infinitePi_map_restrict]
  have hμ : IsProjectiveLimit μ P := by
    intro s
    let q : Stream → s → Bool := s.restrict
    have mq : Measurable q := s.measurable_restrict
    let M := μ.map q
    let N := z.map q
    have he : M univ = N univ := by
      rw [Measure.map_apply mq MeasurableSet.univ,
        Measure.map_apply mq MeasurableSet.univ,preimage_univ,
        show z univ = μ univ from by rw [show z = c • fair ℕ from rfl,Measure.smul_apply,
          measure_univ,smul_eq_mul,mul_one]]
    have hw (a b : s → Bool) : ∃ η : Stream, {i : ℕ | η i = true}.Finite ∧
        (shift η) ⁻¹' (q ⁻¹' {b}) = q ⁻¹' {a} := by
      let η (i : ℕ) := if h : i ∈ s then Bool.xor (a ⟨i,h⟩) (b ⟨i,h⟩) else false
      refine ⟨η,s.finite_toSet.subset ?_,?_⟩
      · intro i hi
        by_contra hh
        change η i = true at hi
        have hn : η i = false := dite_eq_right hh
        exact Bool.noConfusion (hn.symm.trans hi)
      · ext x
        simp only [mem_preimage,mem_singleton_iff,funext_iff]
        constructor <;> intro H i
        · have h := H i
          change Bool.xor (η i) (x i) = b i at h
          simp only [η,dite_eq_left i.2] at h
          change x i = a i
          have H₁ : ∀ a b x : Bool, Bool.xor (Bool.xor a b) (Bool.xor (Bool.xor a b) x) = x := by decide
          have H₂ : ∀ a b : Bool, Bool.xor (Bool.xor a b) b = a := by decide
          have he := congrArg (Bool.xor (Bool.xor (a i) (b i))) h
          rwa [H₁,H₂] at he
        · change Bool.xor (η i) (x i) = b i
          simp only [η,dite_eq_left i.2,show x i = a i from H i]
          cases ha : a i <;> cases hb : b i <;> rfl
    have hm' (a b : s → Bool) : M {a} = M {b} := by
      obtain ⟨η,hη,hη'⟩ := hw a b
      have ht : MeasurableSet (q ⁻¹' ({b} : Set (s → Bool))) :=
        mq (measurableSet_singleton _)
      have hh := congrArg (fun ν : Measure Stream => ν (q ⁻¹' ({b} : Set (s → Bool))))
        (hinv η hη)
      rw [Measure.map_apply (measurable_shift _) ht,hη'] at hh
      simpa only [M, Measure.map_apply mq (measurableSet_singleton _)] using hh
    have hn' (a b : s → Bool) : N {a} = N {b} := by
      obtain ⟨η,_,hη'⟩ := hw a b
      have ht : MeasurableSet (q ⁻¹' ({b} : Set (s → Bool))) :=
        mq (measurableSet_singleton _)
      have hv : z.map (shift η) = z := by
        change (c • fair ℕ).map (shift η) = _
        rw [Measure.map_smul c (measurable_shift _).aemeasurable,fair_map_shift]
      have hh := congrArg (fun ν : Measure Stream => ν (q ⁻¹' ({b} : Set (s → Bool)))) hv
      rw [Measure.map_apply (measurable_shift _) ht,hη'] at hh
      simpa only [N, Measure.map_apply mq (measurableSet_singleton _)] using hh
    exact (finite_uniform_measure_eq hm' hn' he : M = N).trans (hz s)
  exact hμ.unique hz

/-- Cylinder fair bits are independent of the actual base once every finite
bit flip preserves the joint physical law and leaves the base fixed. -/
theorem finite_flip_invariant_joint_is_product {A : Type*} [MeasurableSpace A]
    (ρ : Measure (A × Stream)) [IsFiniteMeasure ρ]
    (hinv : ∀ a : Stream, {i : ℕ | a i = true}.Finite →
      ρ.map (Prod.map (id : A → A) (shift a)) = ρ) :
    ρ = ρ.fst.prod (fair ℕ) := by
  apply Measure.ext_prod
  intro B D hB hD
  let Q := (Prod.fst : A × Stream → A) ⁻¹' B
  let M := (ρ.restrict Q).map Prod.snd
  have mQ : MeasurableSet Q := measurable_fst hB
  have mval (T : Set Stream) (hT : MeasurableSet T) : M T = ρ (B ×ˢ T) := by
    rw [Measure.map_apply measurable_snd hT,Measure.restrict_apply (measurable_snd hT)]
    congr 1
    ext x
    simp only [Q,mem_inter_iff,mem_preimage,mem_prod]
    exact and_comm
  have hU : M univ = ρ.fst B := by
    rw [mval univ MeasurableSet.univ]
    change ρ (B ×ˢ univ) = (ρ.map Prod.fst) B
    rw [Measure.map_apply measurable_fst hB]
    congr 1
    ext x
    simp only [mem_prod,mem_univ,and_true,mem_preimage]
  have hM : ∀ a : Stream, {i : ℕ | a i = true}.Finite → M.map (shift a) = M := by
    intro a hfin
    have ms := measurable_shift a
    have mp : Measurable (Prod.map (id : A → A) (shift a)) :=
      measurable_fst.prodMk (ms.comp measurable_snd)
    apply Measure.ext
    intro T hT
    rw [Measure.map_apply ms hT,mval _ (ms hT),mval _ hT]
    have hh := congrArg (fun ν : Measure (A × Stream) => ν (B ×ˢ T)) (hinv a hfin)
    rw [Measure.map_apply mp (hB.prod hT)] at hh
    exact hh
  have he := finite_flip_invariant_is_fair M hM
  rw [Measure.prod_prod,← mval D hD,he,Measure.smul_apply,smul_eq_mul,hU]

#print axioms finite_flip_invariant_is_fair
#print axioms finite_flip_invariant_joint_is_product

end InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.Transfer
open scoped Function

variable {G X : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X] {K : Set X} (T : SpatialColumnTree G X K)

/-- The actual chart has product readout law for every finite action
invariant restriction, by exact finite-prefix translations. -/
theorem spatial_survivors_readout_product
    (μ : Measure X) (hfin : μ T.fullSurvivor ≠ ∞)
    (mμ : ∀ k : G, MeasurePreserving (fun x : X => k • x) μ μ)
    (e : T.baseSurvivor × Stream ≃ᵐ T.fullSurvivor)
    (g : T.baseSurvivor × Stream → G)
    (he : ∀ w, (e w).1 = g w • w.1.1)
    (hi : ∀ w n, T.readIndex n (e w) = T.forwardIndex n w)
    (hg : ∀ w, Tendsto (fun n => T.forwardMultiplier n w) atTop (𝓝 (g w))) :
    let m : Measure T.fullSurvivor := μ.comap Subtype.val
    m.map e.symm = (m.map e.symm).fst.prod (fair ℕ) := by
  classical
  let L := T.fullSurvivor
  let m : Measure L := μ.comap Subtype.val
  have mL : MeasurableSet L := T.measurableSet_fullSurvivor
  let me : MeasurableEmbedding (Subtype.val : L → X) := MeasurableEmbedding.subtype_coe mL
  have mMap : m.map Subtype.val = μ.restrict L := map_comap_subtype_coe mL μ
  have mFin : IsFiniteMeasure m := ⟨by
    rw [show m univ = μ L from by
      rw [show m = μ.comap Subtype.val from rfl,me.comap_apply, image_univ,Subtype.range_coe]]
    exact lt_top_iff_ne_top.2 hfin⟩
  apply finite_flip_invariant_joint_is_product
  intro a ha
  obtain ⟨N,hn⟩ := ha.bddAbove
  let n := N + 1
  have hmask (j : ℕ) (hj : n ≤ j) : a j = false := by
    cases h : a j
    · rfl
    · have hN := hn (show j ∈ {i : ℕ | a i = true} from h)
      omega
  let P : T.baseSurvivor × Stream → T.baseSurvivor × Stream := Prod.map id (shift a)
  have mP : Measurable P := measurable_fst.prodMk ((measurable_shift a).comp measurable_snd)
  have invP : Function.Involutive P := by
    intro w
    apply Prod.ext
    · rfl
    · funext j
      change Bool.xor (a j) (Bool.xor (a j) (w.2 j)) = w.2 j
      cases a j <;> cases w.2 j <;> rfl
  let F : L → L := fun y => e (P (e.symm y))
  have mF : Measurable F := e.measurable.comp (mP.comp e.symm.measurable)
  have invF : Function.Involutive F := by
    intro y
    simp only [F,e.symm_apply_apply,invP _,e.apply_symm_apply]
  let E (x : X) : X := if hx : x ∈ L then (F ⟨x,hx⟩).1 else x
  have mE : Measurable E :=
    (measurable_subtype_coe.comp mF).dite measurable_subtype_coe mL
  have E_eq (y : L) : E y.1 = (F y).1 := dite_eq_left y.2
  have invE : Function.Involutive E := by
    intro x
    by_cases hx : x ∈ L
    · let y : L := ⟨x,hx⟩
      change E (E y.1) = y.1
      rw [E_eq,E_eq,invF]
    · change E (if hx' : x ∈ L then (F ⟨x,hx'⟩).1 else x) = x
      rw [dite_eq_right hx]
      exact dite_eq_right hx
  let C (q : T.Index n) : Set X := L ∩ T.columnSet n q
  let D (q : T.Index n) : Set X := E '' C q
  have mC (q) : MeasurableSet (C q) := mL.inter (T.column_compact n q).isClosed.measurableSet
  have mD (q) : MeasurableSet (D q) := by
    have HH : D q = E ⁻¹' C q := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        change E (E x) ∈ C q
        rwa [invE]
      · intro hy
        exact ⟨E y,hy,invE y⟩
    rw [HH]
    exact (mC q).preimage mE
  have hC : (⋃ q, C q) = L := by
    ext y
    constructor
    · intro hy
      obtain ⟨q,hq⟩ := mem_iUnion.1 hy
      exact hq.1
    · intro hy
      exact mem_iUnion.2 ⟨_,hy,T.readIndex_mem n ⟨y,hy⟩⟩
  have hD : (⋃ q, D q) = L := by
    change (⋃ q, E '' C q) = L
    rw [← image_iUnion,hC]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (show E (⟨x,hx⟩ : L).1 ∈ L from by rw [E_eq]; exact (F _).2)
    · intro hy
      have hEy : E y ∈ L := by
        change E (⟨y,hy⟩ : L).1 ∈ L
        rw [E_eq]
        exact (F _).2
      exact ⟨E y,hEy,invE y⟩
  have dC : Pairwise (Disjoint on C) := fun i j hij =>
    (T.column_disjoint n hij).mono inter_subset_right inter_subset_right
  have dD : Pairwise (Disjoint on D) := by
    intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hh⟩
    exact disjoint_left.1 (dC hij) hx (invE.injective hh ▸ hy)
  let k (q : T.Index n) := (T.level n).column q.1 (fun j => Bool.xor (a j.val) (q.2 j)) *
    ((T.level n).column q.1 q.2)⁻¹
  have hk (q : T.Index n) (x : X) (hx : x ∈ C q) : E x = k q • x := by
    let y : L := ⟨x,hx.1⟩
    let w := e.symm y
    let w' := P w
    have hq : T.forwardIndex n w = q := by
      rw [← hi w n,e.apply_symm_apply]
      exact T.readIndex_eq n y hx.2
    have hFwd : T.forwardIndex n w' = (q.1,fun j => Bool.xor (a j.val) (q.2 j)) := by
      apply Prod.ext
      · have H := congrArg (fun q : T.Index n => q.1) hq
        exact H
      · funext j
        change Bool.xor (a j.val) (w.2 j.val) = _
        have H := congrFun (congrArg (fun q : T.Index n => q.2) hq) j
        change w.2 j.val = q.2 j at H
        rw [H]
    have hg' : g w' = k q * g w := by
      have HH := spatial_finite_flip_translation T g hg a hmask w
      change g w' = (T.forwardMultiplier n w' * (T.forwardMultiplier n w)⁻¹) * g w at HH
      unfold SpatialColumnTree.forwardMultiplier at HH
      rwa [hFwd,hq] at HH
    have hx' : x = g w • w.1.1 := by
      have HH := he w
      change (e (e.symm y)).1 = _ at HH
      rwa [e.apply_symm_apply] at HH
    change E y.1 = _
    rw [E_eq]
    change (e w').1 = _
    rw [he w',hg',mul_smul]
    have hb : w'.1 = w.1 := rfl
    rw [hb,← hx']
  have hImg (q : T.Index n) : (fun x => k q • x) '' C q = D q := by
    exact image_congr (fun x hx => (hk q x hx).symm)
  have pE := piecewise_actual_action_preserves_restriction μ mμ C D mC mD k
      hC hD dC dD hImg E mE hk
  have pF : m.map F = m := by
    apply me.map_injective
    rw [Measure.map_map me.measurable mF,
      show Subtype.val ∘ F = E ∘ Subtype.val from funext fun y => (E_eq y).symm,
      ← Measure.map_map mE me.measurable,mMap,pE.map_eq]
  change (m.map e.symm).map P = m.map e.symm
  rw [Measure.map_map mP e.symm.measurable,
    show P ∘ e.symm = e.symm ∘ F from funext fun y => (e.symm_apply_apply _).symm,
    ← Measure.map_map e.symm.measurable mF,pF]

#print axioms spatial_survivors_readout_product

end InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.Transfer

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] {K : Set X}
variable (T : SpatialColumnTree G X K)

def SpatialColumnTree.stage (n : ℕ) : Set X := ⋃ q, T.columnSet n q

def SpatialColumnTree.missingBase (n : ℕ) (i : Fin (T.level n).width) : Set X :=
    (T.level n).base i \ (⋃ j : Fin (T.level (n + 1)).width, ⋃ _ : (T.link n).parent j = i,
        (T.level (n + 1)).base j ∪ (fun x => (T.link n).step j • x) '' (T.level (n + 1)).base j)

lemma SpatialColumnTree.stage_zero : T.stage 0 = K := by
  have hn : 0 < (T.level 0).width := by rw [T.rootWidth]; decide
  have hq (q : T.Index 0) : T.columnSet 0 q = K := by
    unfold SpatialColumnTree.columnSet
    rw [T.rootMul,T.rootBase]
    simp only [one_smul,image_id']
  ext x
  change x ∈ (⋃ q, T.columnSet 0 q) ↔ _
  simp only [mem_iUnion,hq]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨(⟨0,hn⟩,fun _ => false),h⟩⟩

lemma SpatialColumnTree.stage_nested (n : ℕ) : T.stage (n+1) ⊆ T.stage n := by
  intro x hx
  obtain ⟨q,hq⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨_,T.column_nested n q hq⟩

theorem SpatialColumnTree.full_subset_root : T.fullSurvivor ⊆ K := by
  intro x hx
  have H : x ∈ T.stage 0 := mem_iInter.1 hx 0
  rwa [T.stage_zero] at H

theorem SpatialColumnTree.stage_loss_contained (n : ℕ) :
    T.stage n \ T.stage (n+1) ⊆ ⋃ q : T.Index n,
      (fun x => (T.level n).column q.1 q.2 • x) '' T.missingBase n q.1 := by
  intro x hx
  obtain ⟨q,hq⟩ := mem_iUnion.1 hx.1
  obtain ⟨z,hz,rfl⟩ := hq
  refine mem_iUnion.2 ⟨q,⟨z,⟨hz,?_⟩,rfl⟩⟩
  intro h
  simp only [mem_iUnion] at h
  obtain ⟨j,hj,he⟩ := h
  rcases he with hl | hh
  · let v : T.Index (n+1) := (j,Fin.lastCases false q.2)
    have he : T.previous n v = q := by
      refine Prod.ext hj ?_
      funext u
      change Fin.lastCases (motive := fun _ => Bool) false q.2 u.castSucc = q.2 u
      exact Fin.lastCases_castSucc _
    have hh : T.half n v = (T.level (n+1)).base j := by
      unfold SpatialColumnTree.half
      simp only [v,Fin.lastCases_last,Bool.false_eq_true,ite_false]
    apply hx.2
    apply mem_iUnion.2
    refine ⟨v,?_⟩
    rw [T.column_image_half,he,hh]
    exact mem_image_of_mem _ hl
  · let v : T.Index (n+1) := (j,Fin.lastCases true q.2)
    have he : T.previous n v = q := by
      refine Prod.ext hj ?_
      funext u
      change Fin.lastCases (motive := fun _ => Bool) true q.2 u.castSucc = q.2 u
      exact Fin.lastCases_castSucc _
    have hh' : T.half n v = (fun x => (T.link n).step j • x) '' (T.level (n+1)).base j := by
      unfold SpatialColumnTree.half
      simp only [v,Fin.lastCases_last,ite_true]
    apply hx.2
    apply mem_iUnion.2
    refine ⟨v,?_⟩
    rw [T.column_image_half,he,hh']
    exact mem_image_of_mem _ hh

theorem SpatialColumnTree.full_loss_contained :
    K \ T.fullSurvivor ⊆ ⋃ n, T.stage n \ T.stage (n+1) := by
  classical
  intro x hx
  have hn : ∃ n, x ∉ T.stage n := by
    by_contra! H
    exact hx.2 (mem_iInter.2 H)
  have hh := Nat.find_spec hn
  have hm : Nat.find hn ≠ 0 := by
    intro he
    exact hh (show x ∈ T.stage (Nat.find hn) from by rw [he,T.stage_zero]; exact hx.1)
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hm
  refine mem_iUnion.2 ⟨n,?_⟩
  refine ⟨?_,?_⟩
  · by_contra h
    exact Nat.find_min hn (by rw [he]; exact Nat.lt_succ_self n) h
  · have he' : Nat.find hn = n+1 := he
    rwa [← he']

theorem spatial_survivor_loss_bound {G' : Type*} [Group G'] [TopologicalSpace G']
    [MulAction G' X] [ContinuousSMul G' X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (S : SpatialColumnTree G' X K) (μ : Measure X)
    (mμ : ∀ k : G', MeasurePreserving (fun x : X => k • x) μ μ) :
    μ (K \ S.fullSurvivor) ≤ ∑' (n : ℕ), ∑' q : S.Index n, μ (S.missingBase n q.1) := by
  have mC (n) (j : Fin (S.level n).width) : MeasurableSet (S.missingBase n j) := by
    apply ((S.level n).compact j).isClosed.measurableSet.diff
    exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
      ((S.level (n+1)).compact i).isClosed.measurableSet.union
        (((S.level (n+1)).compact i).image (continuous_const_smul _)).isClosed.measurableSet
  calc
    _ ≤ ∑' n, μ (S.stage n \ S.stage (n+1)) :=
      (measure_mono S.full_loss_contained).trans (measure_iUnion_le _)
    _ ≤ _ := by
      apply ENNReal.tsum_le_tsum
      intro n
      refine (measure_mono (S.stage_loss_contained n)).trans ((measure_iUnion_le _).trans ?_)
      apply ENNReal.tsum_le_tsum
      intro q
      have he : (fun x => (S.level n).column q.1 q.2 • x) '' S.missingBase n q.1 =
          (fun x => ((S.level n).column q.1 q.2)⁻¹ • x) ⁻¹' S.missingBase n q.1 := by
        ext x
        constructor
        · rintro ⟨z,hz,rfl⟩
          change ((S.level n).column q.1 q.2)⁻¹ • ((S.level n).column q.1 q.2 • z) ∈ S.missingBase n q.1
          simpa only [inv_smul_smul] using hz
        · intro hx
          exact ⟨_,hx,smul_inv_smul _ _⟩
      rw [he,(mμ _).measure_preimage (mC n q.1).nullMeasurableSet]

#print axioms spatial_survivor_loss_bound

end InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.Transfer

/-- A local chart with exact product law for the physical carrier. -/
structure LocalSpatialChart (G X : Type*) [Group G] [MulAction G X] [MeasurableSpace X]
    (μ : Measure X) (U : Set G) where
  base : Set X
  carrier : Set X
  measurableBase : MeasurableSet base
  measurableCarrier : MeasurableSet carrier
  baseSubsetCarrier : base ⊆ carrier
  equiv : base × Stream ≃ᵐ carrier
  localOrbit : ∀ w, ∃ g ∈ U, (equiv w).1 = g • w.1.1
  independentFair :
    let m : Measure carrier := μ.comap Subtype.val
    m.map equiv.symm = (m.map equiv.symm).fst.prod (fair ℕ)

/-- Quantitative local chart on a compact positive finite part, under the
printed local-pair hypothesis. At most the prescribed positive loss is
removed, and the resulting carrier has positive measure. -/
theorem local_spatial_chart_compact_base {G X : Type*}
    [Group G] [MetricSpace G] [CompleteSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
    (μ : Measure X) [SFinite μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {K : Set X} (hK : IsCompact K) (hfin : μ K ≠ ∞)
    (hPair : ∀ D : Set X, MeasurableSet D → D ⊆ K → 0 < μ D →
      ∀ V : Set G, IsOpen V → (1 : G) ∈ V →
        ∃ k ∈ V, ∃ C : Set X, MeasurableSet C ∧ 0 < μ C ∧ C ⊆ D ∧
          (fun x => k • x) '' C ⊆ D ∧ Disjoint C ((fun x => k • x) '' C))
    {U : Set G} (oU : IsOpen U) (eU : (1 : G) ∈ U) {θ : ℝ}
    (hθ : 0 < θ) (θK : ENNReal.ofReal θ < μ K) :
    ∃ J : LocalSpatialChart G X μ U, J.carrier ⊆ K ∧ 0 < μ J.carrier ∧
      μ (K \ J.carrier) ≤ ENNReal.ofReal θ := by
  classical
  obtain ⟨R,hR,RU⟩ := Metric.isOpen_iff.mp oU 1 eU
  let u (n : ℕ) : ℝ := (1/2)^n
  have su : Summable u := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have u2 : (∑' n, u n) = 2 := by
    change (∑' n : ℕ, (1/2 : ℝ)^n) = _
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  let r (n : ℕ) := (R/4)*u n
  have rp (n) : 0 < r n := by dsimp [r,u]; positivity
  have sr : Summable r := su.mul_left _
  have rR : (∑' n, r n) < R := by
    change (∑' n, (R/4)*u n) < R
    rw [tsum_mul_left,u2]
    linarith
  have hU : Metric.closedBall 1 (∑' n, r n) ⊆ U :=
    (Metric.closedBall_subset_ball rR).trans RU
  let d (n : ℕ) : ℝ := (θ/2)*u n
  have dp (n) : 0 < d n := by dsimp [d,u]; positivity
  let D (n : ℕ) := ENNReal.ofReal (d n)
  have hD : (∑' n, D n) = ENNReal.ofReal θ := by
    change (∑' n, ENNReal.ofReal (d n)) = _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (dp n).le) (su.mul_left (θ/2))]
    change ENNReal.ofReal (∑' n, (θ/2)*u n) = _
    rw [tsum_mul_left,u2]
    congr 1
    ring
  let cap (n w : ℕ) : ℝ≥0∞ := ↑(Fintype.card (Fin w × (Fin n → Bool)) + 1)
  let ε (n w _ : ℕ) : ℝ≥0∞ := D n / cap n w
  have hp (n w j) : 0 < ε n w j :=
    ENNReal.div_pos (ne_of_gt (ENNReal.ofReal_pos.2 (dp n))) (ENNReal.natCast_ne_top _)
  obtain ⟨T,_,hdist,hloss⟩ := exists_spatial_column_tree μ hμ hK hfin hPair r rp ε hp
  have hMeasure : μ (K \ T.fullSurvivor) ≤ ENNReal.ofReal θ := by
    apply (spatial_survivor_loss_bound T μ hμ).trans
    rw [← hD]
    apply ENNReal.tsum_le_tsum
    intro n
    have HB (q : T.Index n) : μ (T.missingBase n q.1) ≤ D n / cap n (T.level n).width :=
      (hloss n q.1).le
    refine (ENNReal.tsum_le_tsum HB).trans ?_
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    let c := Fintype.card (T.Index n)
    have hc : (c : ℝ≥0∞) ≤ cap n (T.level n).width := by
      change (c : ℝ≥0∞) ≤ ((c+1 : ℕ) : ℝ≥0∞)
      exact_mod_cast Nat.le_succ c
    have hcap0 : cap n (T.level n).width ≠ 0 := by
      change ((c+1 : ℕ) : ℝ≥0∞) ≠ 0
      exact_mod_cast Nat.succ_ne_zero c
    have hcapinf : cap n (T.level n).width ≠ ∞ := ENNReal.natCast_ne_top _
    change (c : ℝ≥0∞) * (D n / cap n (T.level n).width) ≤ D n
    exact (mul_le_mul_left hc _).trans (ENNReal.mul_div_cancel hcap0 hcapinf).le
  have hSF : μ T.fullSurvivor ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono T.full_subset_root)
  have hPos : 0 < μ T.fullSurvivor := by
    by_contra! h
    have H := measure_inter_add_sdiff (μ := μ) K T.measurableSet_fullSurvivor
    rw [inter_eq_right.2 T.full_subset_root,nonpos_iff_eq_zero.1 h,zero_add] at H
    exact (not_le_of_gt θK) (H ▸ hMeasure)
  obtain ⟨e,g,hg,_,hi,_,ht⟩ := spatial_column_survivors_borel_equiv T r sr hdist hU
  let J : LocalSpatialChart G X μ U :=
    ⟨T.baseSurvivor,T.fullSurvivor,T.measurableSet_baseSurvivor,T.measurableSet_fullSurvivor,
      T.base_subset_full,e,fun w => ⟨g w,(hg w).1,(hg w).2⟩,
      spatial_survivors_readout_product T μ hSF hμ e g (fun w => (hg w).2) hi ht⟩
  exact ⟨J,T.full_subset_root,hPos,hMeasure⟩

#print axioms local_spatial_chart_compact_base

end InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.Transfer
open scoped Function

/-- The exact restart step into a conull disjoint collection. It uses only
the available positive physical chart on each positive measurable part. -/
theorem conull_countable_spatial_chart_family {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] (μ : Measure X) [SFinite μ] (U : Set G)
    {B : Set X} (mB : MeasurableSet B)
    (hAvailable : ∀ D : Set X, MeasurableSet D → D ⊆ B → 0 < μ D →
      ∃ J : LocalSpatialChart G X μ U, J.carrier ⊆ D ∧ 0 < μ J.carrier ∧ μ J.carrier ≠ ∞) :
    ∃ F : Set (LocalSpatialChart G X μ U), F.Countable ∧
      (∀ J ∈ F, J.carrier ⊆ B ∧ 0 < μ J.carrier ∧ μ J.carrier ≠ ∞) ∧
      F.PairwiseDisjoint LocalSpatialChart.carrier ∧
      μ (B \ ⋃ J ∈ F, J.carrier) = 0 := by
  classical
  let T := LocalSpatialChart G X μ U
  let A : T → Set X := LocalSpatialChart.carrier
  let good : Set T := {J | A J ⊆ B ∧ 0 < μ (A J) ∧ μ (A J) ≠ ∞}
  let P : Set (Set T) := {F | F ⊆ good ∧ F.PairwiseDisjoint A}
  obtain ⟨F,hF⟩ : ∃ F, Maximal (fun F => F ∈ P) F := by
    refine zorn_subset P fun S hS hchain => ?_
    refine ⟨⋃₀ S,⟨?_,(pairwiseDisjoint_sUnion hchain.directedOn).2
      (fun Q hQ => (hS hQ).2)⟩,fun Q hQ => subset_sUnion_of_mem hQ⟩
    exact sUnion_subset_iff.2 fun Q hQ => (hS hQ).1
  have hc : F.Countable := by
    apply countable_coe_iff.mp
    let f (i : F) := A (i : T)
    have hm (i : F) : MeasurableSet (f i) := i.1.measurableCarrier
    have hd : Pairwise (Disjoint on f) := fun i j h => hF.prop.2 i.2 j.2
      (fun h' => h (Subtype.ext h'))
    have hn : Set.Countable {i : F | 0 < μ (f i)} :=
      Measure.countable_meas_pos_of_disjoint_iUnion hm hd
    have hu : {i : F | 0 < μ (f i)} = univ := by
      ext i
      exact iff_of_true (hF.prop.1 i.2).2.1 (mem_univ _)
    rw [hu] at hn
    exact countable_univ_iff.mp hn
  refine ⟨F,hc,hF.prop.1,hF.prop.2,?_⟩
  let V := ⋃ J ∈ F, A J
  change μ (B \ V) = 0
  by_contra h
  have mV : MeasurableSet V := MeasurableSet.biUnion hc fun (J : T) _ => J.measurableCarrier
  obtain ⟨J,hJ,pJ,fJ⟩ := hAvailable (B \ V) (mB.diff mV) sdiff_subset (bot_lt_iff_ne_bot.2 h)
  have HS (Q : T) (hq : Q ∈ F) : Disjoint (A J) (A Q) := by
    refine disjoint_left.2 ?_
    intro x hx hx'
    exact (hJ hx).2 (mem_iUnion.2 ⟨Q,mem_iUnion.2 ⟨hq,hx'⟩⟩)
  have hJ' : J ∈ F := hF.mem_of_prop_insert
    ⟨insert_subset_iff.2 ⟨⟨hJ.trans sdiff_subset,pJ,fJ⟩,hF.prop.1⟩,
      hF.prop.2.insert (fun Q hq _ => HS Q hq)⟩
  have hEmp : A J = ∅ := disjoint_self.1 (HS J hJ')
  exact (ne_of_gt pJ) (by change μ (A J) = 0; rw [hEmp,measure_empty])

/-- The local-chart lemma on any Borel part: a countable family of disjoint
positive physical carriers covers it modulo zero. This is the literal
spatial construction under the local-pair hypothesis, for a continuous
Polish realization (or any chosen compatible complete metric). -/
theorem local_spatial_charts_sigmaFinite {G X : Type*}
    [Group G] [MetricSpace G] [CompleteSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
    (μ : Measure X) [SigmaFinite μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {B : Set X} (mB : MeasurableSet B)
    (hp : ∀ D : Set X, MeasurableSet D → D ⊆ B → μ D ≠ ∞ → 0 < μ D →
      ∀ V : Set G, IsOpen V → (1 : G) ∈ V →
        ∃ k ∈ V, ∃ C : Set X, MeasurableSet C ∧ 0 < μ C ∧ C ⊆ D ∧
          (fun x => k • x) '' C ⊆ D ∧ Disjoint C ((fun x => k • x) '' C))
    {U : Set G} (oU : IsOpen U) (eU : (1 : G) ∈ U) :
    ∃ F : Set (LocalSpatialChart G X μ U), F.Countable ∧
      (∀ J ∈ F, J.carrier ⊆ B ∧ 0 < μ J.carrier ∧ μ J.carrier ≠ ∞) ∧
      F.PairwiseDisjoint LocalSpatialChart.carrier ∧
      μ (B \ ⋃ J ∈ F, J.carrier) = 0 := by
  apply conull_countable_spatial_chart_family μ U mB
  intro D mD hDB pD
  have hh : ∃ n : ℕ, 0 < μ (D ∩ spanningSets μ n) := by
    by_contra! H
    have h0 : μ (⋃ n, D ∩ spanningSets μ n) = 0 :=
      measure_iUnion_null_iff.2 fun n => nonpos_iff_eq_zero.1 (H n)
    rw [← inter_iUnion,iUnion_spanningSets,inter_univ] at h0
    exact (ne_of_gt pD) h0
  obtain ⟨n,hn⟩ := hh
  have hnfin : μ (D ∩ spanningSets μ n) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_spanningSets_lt_top μ n).ne (measure_mono inter_subset_right)
  obtain ⟨K,hK,hKc,hKp⟩ := (mD.inter (measurableSet_spanningSets μ n)).exists_lt_isCompact_of_ne_top hnfin hn
  have hKf : μ K ≠ ∞ := ne_top_of_le_ne_top hnfin (measure_mono hK)
  have hKD : K ⊆ D := hK.trans inter_subset_left
  let θ := (μ K).toReal / 2
  have θp : 0 < θ := half_pos (ENNReal.toReal_pos hKp.ne' hKf)
  have θK : ENNReal.ofReal θ < μ K := by
    have hR := ENNReal.toReal_pos hKp.ne' hKf
    calc
      ENNReal.ofReal θ < ENNReal.ofReal (μ K).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff hR).2 (by dsimp [θ]; linarith)
      _ = μ K := ENNReal.ofReal_toReal hKf
  obtain ⟨J,hJ,pJ,_⟩ :=
    local_spatial_chart_compact_base μ hμ hKc hKf
      (fun A mA hAK pA =>
        hp A mA (hAK.trans (hKD.trans hDB)) (ne_top_of_le_ne_top hKf (measure_mono hAK)) pA)
      oU eU θp θK
  exact ⟨J,hJ.trans hKD,pJ,ne_top_of_le_ne_top hKf (measure_mono hJ)⟩

/-- In the finite invariant case every positive part of the uncountable
orbit region has the required pair, hence the exact conull chart family. -/
theorem local_spatial_charts_finite_invariant {G X : Type*}
    [Group G] [MetricSpace G] [CompleteSpace G] [TopologicalSpace.SeparableSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousSMul G X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {B : Set X} (mB : MeasurableSet B)
    (hN : ∀ x ∈ B, ¬ IsOpen (MulAction.stabilizer G x : Set G))
    {U : Set G} (oU : IsOpen U) (eU : (1 : G) ∈ U) :
    ∃ F : Set (LocalSpatialChart G X μ U), F.Countable ∧
      (∀ J ∈ F, J.carrier ⊆ B ∧ 0 < μ J.carrier ∧ μ J.carrier ≠ ∞) ∧
      F.PairwiseDisjoint LocalSpatialChart.carrier ∧
      μ (B \ ⋃ J ∈ F, J.carrier) = 0 :=
  local_spatial_charts_sigmaFinite μ hμ mB
    (fun _ mD hDB _ pD _ oV eV =>
      finite_invariant_positive_local_pair μ hμ mD pD (fun x hx => hN x (hDB hx)) oV eV) oU eU

#print axioms conull_countable_spatial_chart_family
#print axioms local_spatial_charts_sigmaFinite
#print axioms local_spatial_charts_finite_invariant

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped Topology

namespace InvariantsUniversality.Transport.Transfer

private theorem nonmeagre_complement_test {G : Type*} [TopologicalSpace G] [BaireSpace G]
    {B : Set (Set G)} (hB : TopologicalSpace.IsTopologicalBasis B)
    {s U : Set G} (hS : BaireMeasurableSet s) (hU : IsOpen U) :
    ¬ IsMeagre (U ∩ sᶜ) ↔
      ∃ V ∈ B, V.Nonempty ∧ V ⊆ U ∧ IsMeagre (V ∩ s) := by
  classical
  constructor
  · intro hN
    obtain ⟨O,hO,hEq⟩ := hS.compl.residualEq_isOpen
    have h₁ : IsMeagre (sᶜ \ O) := by
      change ∀ᶠ x in residual G, x ∉ sᶜ \ O
      exact hEq.mono fun x hx h => h.2 ((Iff.of_eq hx).1 h.1)
    have h₂ : IsMeagre (O ∩ s) := by
      change ∀ᶠ x in residual G, x ∉ O ∩ s
      exact hEq.mono fun x hx h => ((Iff.of_eq hx).2 h.1) h.2
    have hn : (U ∩ O).Nonempty := by
      by_contra hn
      apply hN
      have hs : U ∩ sᶜ ⊆ sᶜ \ O := fun x hx => ⟨hx.2,fun h => hn ⟨x,hx.1,h⟩⟩
      exact h₁.mono hs
    obtain ⟨x,hx⟩ := hn
    obtain ⟨V,hV,hx',hsub⟩ := hB.mem_nhds_iff.1 ((hU.inter hO).mem_nhds hx)
    have hVS : V ∩ s ⊆ O ∩ s := fun y hy => ⟨(hsub hy.1).2,hy.2⟩
    exact ⟨V,hV,⟨x,hx'⟩,hsub.trans inter_subset_left,h₂.mono hVS⟩
  · rintro ⟨V,hV,hN,hVU,hVS⟩ hBad
    apply not_isMeagre_of_isOpen (hB.isOpen hV) hN
    exact (hVS.union (hBad.mono (inter_subset_inter_left _ hVU))).mono (fun x hx => by
      by_cases hs : x ∈ s
      · exact Or.inl ⟨hx,hs⟩
      · exact Or.inr ⟨hx,hs⟩)

/-- The nonmeagre section test is Borel on the arbitrary measurable
left factor, with no regularity or probability assumption there. -/
theorem measurable_nonmeagre_sections {P G : Type*}
    [MeasurableSpace P] [TopologicalSpace G] [BaireSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {B : Set (Set G)} (hBc : B.Countable) (hB : TopologicalSpace.IsTopologicalBasis B)
    {S : Set (P × G)} (mS : MeasurableSet S) :
    ∀ U ∈ B, MeasurableSet {p | ¬ IsMeagre (U ∩ Prod.mk p ⁻¹' S)} := by
  classical
  let hBtype : Countable B := hBc.to_subtype
  induction S,mS using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty =>
    intro U _
    have h : {p : P | ¬ IsMeagre (U ∩ Prod.mk p ⁻¹' (∅ : Set (P × G)))} = ∅ := by
      ext p
      simp [IsMeagre.empty]
    rw [h]
    exact MeasurableSet.empty
  | basic S hS =>
    obtain ⟨L,mL,R,mR,rfl⟩ := hS
    intro U _
    by_cases h : IsMeagre (U ∩ R)
    · rw [show {p : P | ¬ IsMeagre (U ∩ Prod.mk p ⁻¹' (L ×ˢ R))} = ∅ by
        ext p
        constructor
        · intro hp
          have hh : U ∩ Prod.mk p ⁻¹' (L ×ˢ R) ⊆ U ∩ R := fun g hg => ⟨hg.1,hg.2.2⟩
          exact (hp (h.mono hh)).elim
        · exact fun hp => hp.elim]
      exact MeasurableSet.empty
    · rw [show {p : P | ¬ IsMeagre (U ∩ Prod.mk p ⁻¹' (L ×ˢ R))} = L by
        ext p
        constructor
        · intro hp
          by_contra hp'
          have hh : U ∩ Prod.mk p ⁻¹' (L ×ˢ R) = ∅ := by
            ext g
            exact ⟨fun hg => (hp' hg.2.1).elim,fun hg => hg.elim⟩
          exact hp (hh.symm ▸ IsMeagre.empty)
        · intro hp hg
          have hh : U ∩ R ⊆ U ∩ Prod.mk p ⁻¹' (L ×ˢ R) := fun x hx => ⟨hx.1,hp,hx.2⟩
          exact h (hg.mono hh)]
      exact mL
  | compl S mS ih =>
    intro U hU
    let V := {v : B | v.val.Nonempty ∧ v.val ⊆ U}
    have hEq : {p : P | ¬ IsMeagre (U ∩ Prod.mk p ⁻¹' Sᶜ)} =
      ⋃ v : V, {p | ¬ IsMeagre (v.val.val ∩ Prod.mk p ⁻¹' S)}ᶜ := by
      ext p
      have hSM : BaireMeasurableSet (Prod.mk p ⁻¹' S) :=
        (mS.preimage measurable_prodMk_left).baireMeasurableSet
      rw [mem_iUnion]
      change (¬ IsMeagre (U ∩ (Prod.mk p ⁻¹' S)ᶜ)) ↔ _
      rw [nonmeagre_complement_test hB hSM (hB.isOpen hU)]
      constructor
      · rintro ⟨W,hWB,hWne,hWU,hWS⟩
        exact ⟨⟨⟨W,hWB⟩,hWne,hWU⟩,fun h => h hWS⟩
      · rintro ⟨⟨⟨W,hWB⟩,hWne,hWU⟩,hWS⟩
        exact ⟨W,hWB,hWne,hWU,by
          by_contra h
          exact hWS h⟩
    rw [hEq]
    exact MeasurableSet.iUnion fun v => (ih v.val.val v.val.property).compl
  | iUnion S _ _ ih =>
    intro U hU
    have hEq : {p : P | ¬ IsMeagre (U ∩ Prod.mk p ⁻¹' (⋃ i, S i))} =
      ⋃ i : ℕ, {p | ¬ IsMeagre (U ∩ Prod.mk p ⁻¹' S i)} := by
      ext p
      rw [mem_iUnion]
      change (¬ IsMeagre (U ∩ Prod.mk p ⁻¹' (⋃ i, S i))) ↔ _
      rw [preimage_iUnion,inter_iUnion]
      change (¬ IsMeagre (⋃ i, U ∩ Prod.mk p ⁻¹' S i)) ↔
        ∃ i, ¬ IsMeagre (U ∩ Prod.mk p ⁻¹' S i)
      constructor
      · intro h
        by_contra! hh
        exact h (isMeagre_iUnion hh)
      · rintro ⟨i,hi⟩ h
        exact hi (h.mono (subset_iUnion (fun j => U ∩ Prod.mk p ⁻¹' S j) i))
    rw [hEq]
    exact MeasurableSet.iUnion fun i => ih i U hU

#print axioms measurable_nonmeagre_sections

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped Topology

namespace InvariantsUniversality.Transport.Transfer

/-- The intrinsic closed set on which a set is locally nonmeagre.
The construction itself is equivariant under every homeomorphism,
without any Borel choice of a representative. -/
def categoryCarrier {G : Type*} [TopologicalSpace G] (S : Set G) : Set G :=
  {g | ∀ U : Set G, IsOpen U → g ∈ U → ¬ IsMeagre (U ∩ S)}

theorem isClosed_categoryCarrier {G : Type*} [TopologicalSpace G] (S : Set G) :
    IsClosed (categoryCarrier S) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.2
  intro x hx
  classical
  change ¬ (∀ U : Set G, IsOpen U → x ∈ U → ¬ IsMeagre (U ∩ S)) at hx
  push Not at hx
  obtain ⟨U,hU,hx,hM⟩ := hx
  exact Filter.mem_of_superset (hU.mem_nhds hx) (fun y hy hy' => hy' U hU hy hM)

private theorem nonmeagre_mod_open {G : Type*} [TopologicalSpace G] [BaireSpace G]
    {s O : Set G} (hO : IsOpen O) (hEq : s =ᶠ[residual G] O) {U : Set G} (hU : IsOpen U) :
    ¬ IsMeagre (U ∩ s) ↔ (U ∩ O).Nonempty := by
  have hs : IsMeagre (s \ O) := by
    change ∀ᶠ x in residual G, x ∉ s \ O
    exact hEq.mono fun x hx h => h.2 ((Iff.of_eq hx).1 h.1)
  have hO' : IsMeagre (O \ s) := by
    change ∀ᶠ x in residual G, x ∉ O \ s
    exact hEq.mono fun x hx h => h.2 ((Iff.of_eq hx).2 h.1)
  classical
  constructor
  · intro hh
    by_contra hn
    have hsub : U ∩ s ⊆ s \ O := fun x hx => ⟨hx.2,fun ho => hn ⟨x,hx.1,ho⟩⟩
    exact hh (hs.mono hsub)
  · intro hne hn
    apply not_isMeagre_of_isOpen (hU.inter hO) hne
    have hsub : U ∩ O ⊆ (U ∩ s) ∪ (O \ s) := fun x hx => by
      by_cases h : x ∈ s
      · exact Or.inl ⟨hx.1,h⟩
      · exact Or.inr ⟨hx.2,h⟩
    exact (hn.union hO').mono hsub

theorem categoryCarrier_eq_closure {G : Type*} [TopologicalSpace G] [BaireSpace G]
    {s O : Set G} (hO : IsOpen O) (hEq : s =ᶠ[residual G] O) :
    categoryCarrier s = closure O := by
  ext x
  rw [mem_closure_iff]
  exact ⟨fun h U hU hx => (nonmeagre_mod_open hO hEq hU).1 (h U hU hx),
    fun h U hU hx => (nonmeagre_mod_open hO hEq hU).2 (h U hU hx)⟩

theorem categoryCarrier_recovers_baire_set {G : Type*} [TopologicalSpace G] [BaireSpace G]
    {s : Set G} (hS : BaireMeasurableSet s) : s =ᶠ[residual G] categoryCarrier s := by
  obtain ⟨O,hO,hEq⟩ := hS.residualEq_isOpen
  exact (categoryCarrier_eq_closure hO hEq).symm ▸ hEq.trans (closure_residualEq hO.isLocallyClosed).symm

theorem categoryCarrier_hits_iff {G : Type*} [TopologicalSpace G] [BaireSpace G]
    {s U : Set G} (hS : BaireMeasurableSet s) (hU : IsOpen U) :
    (U ∩ categoryCarrier s).Nonempty ↔ ¬ IsMeagre (U ∩ s) := by
  obtain ⟨O,hO,hEq⟩ := hS.residualEq_isOpen
  rw [categoryCarrier_eq_closure hO hEq,nonmeagre_mod_open hO hEq hU]
  constructor
  · rintro ⟨x,hx,hx'⟩
    exact (mem_closure_iff.1 hx') U hU hx
  · exact Set.Nonempty.mono (inter_subset_inter_right _ subset_closure)

theorem categoryCarrier_image {G H : Type*} [TopologicalSpace G] [TopologicalSpace H]
    (e : G ≃ₜ H) (S : Set G) :
    categoryCarrier (e '' S) = e '' categoryCarrier S := by
  ext y
  constructor
  · intro hy
    refine ⟨e.symm y,?_,e.apply_symm_apply y⟩
    intro U hU hx hM
    have hMeagre := e.isInducing.isMeagre_image hM
    rw [image_inter e.injective] at hMeagre
    exact hy (e '' U) (e.isOpenMap U hU) ⟨e.symm y,hx,e.apply_symm_apply y⟩ hMeagre
  · rintro ⟨x,hx,rfl⟩ U hU hUx hm
    have hMeagre := hm.preimage_of_isOpenMap e.continuous e.isOpenMap
    rw [preimage_inter,preimage_image_eq _ e.injective] at hMeagre
    exact hx (e ⁻¹' U) (hU.preimage e.continuous) hUx hMeagre

theorem measurable_categoryCarrier_hits {P G : Type*}
    [MeasurableSpace P] [TopologicalSpace G] [BaireSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {B : Set (Set G)} (hBc : B.Countable) (hB : TopologicalSpace.IsTopologicalBasis B)
    {S : Set (P × G)} (mS : MeasurableSet S) {U : Set G} (hU : IsOpen U) :
    MeasurableSet {p | (U ∩ categoryCarrier (Prod.mk p ⁻¹' S)).Nonempty} := by
  let hBtype : Countable B := hBc.to_subtype
  let Q := {v : B | v.val ⊆ U}
  have h := measurable_nonmeagre_sections hBc hB mS
  have hEq : {p | (U ∩ categoryCarrier (Prod.mk p ⁻¹' S)).Nonempty} =
      ⋃ v : Q, {p | ¬ IsMeagre (v.val.val ∩ Prod.mk p ⁻¹' S)} := by
    ext p
    have hs : BaireMeasurableSet (Prod.mk p ⁻¹' S) :=
      (mS.preimage measurable_prodMk_left).baireMeasurableSet
    rw [mem_iUnion]
    change (U ∩ categoryCarrier (Prod.mk p ⁻¹' S)).Nonempty ↔ _
    constructor
    · rintro ⟨x,hx,hF⟩
      obtain ⟨V,hV,hxV,hVU⟩ := hB.mem_nhds_iff.1 (hU.mem_nhds hx)
      exact ⟨⟨⟨V,hV⟩,hVU⟩,(categoryCarrier_hits_iff hs (hB.isOpen hV)).1 ⟨x,hxV,hF⟩⟩
    · rintro ⟨⟨⟨V,hV⟩,hVU⟩,hh⟩
      exact ((categoryCarrier_hits_iff hs (hB.isOpen hV)).2 hh).mono
        (inter_subset_inter_left _ hVU)
  rw [hEq]
  exact MeasurableSet.iUnion fun v => h v.val.val v.val.property

#print axioms categoryCarrier_recovers_baire_set
#print axioms categoryCarrier_image
#print axioms measurable_categoryCarrier_hits

end InvariantsUniversality.Transport.Transfer


open Set Filter
open scoped Topology

namespace InvariantsUniversality.Transport.Transfer

/-- A bounded compatible right-invariant distance. The proof uses
stock uniform metrization and takes the supremum over actual right
translations rather than changing the group topology. -/
theorem bounded_compatible_rightInvariant_distance {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T0Space G] [FirstCountableTopology G] :
    ∃ d : G → G → ℝ,
      (∀ x y, 0 ≤ d x y ∧ d x y ≤ 1) ∧ (∀ x y, d x y = d y x) ∧
      (∀ x y, d x y = 0 ↔ x = y) ∧ (∀ x y z, d x z ≤ d x y + d y z) ∧
      (∀ x y a, d (x*a) (y*a) = d x y) ∧
      (∀ x (ε : ℝ), 0 < ε → {y | d x y < ε} ∈ 𝓝 x) ∧
      (∀ x (N : Set G), N ∈ 𝓝 x → ∃ ε : ℝ, 0 < ε ∧ {y | d x y < ε} ⊆ N) := by
  classical
  let ur := IsTopologicalGroup.rightUniformSpace G
  let : UniformSpace G := ur
  let hc : (uniformity G).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_one']
    infer_instance
  let m : MetricSpace G := UniformSpace.metricSpace G
  let : MetricSpace G := m
  let d (x y : G) : ℝ := ⨆ a : G, min 1 (dist (x*a) (y*a))
  have hB (x y : G) : BddAbove (range fun a : G => min 1 (dist (x*a) (y*a))) := by
    exact ⟨1,by rintro _ ⟨a,rfl⟩; exact min_le_left _ _⟩
  have hD (x y a : G) : min 1 (dist (x*a) (y*a)) ≤ d x y := le_ciSup (hB x y) a
  have hRoot (x y : G) : min 1 (dist x y) ≤ d x y := by simpa only [mul_one] using hD x y 1
  have hSym (x y : G) : d x y = d y x := iSup_congr fun a =>
    congrArg (min 1) (dist_comm (x*a) (y*a))
  have hNonneg (x y : G) : 0 ≤ d x y := (le_min (by norm_num) dist_nonneg).trans (hRoot x y)
  have hUniform (ε : ℝ) (hε : 0 < ε) :
      ∃ U ∈ 𝓝 (1 : G), ∀ x y, y*x⁻¹ ∈ U → dist x y < ε := by
    have hh := Metric.dist_mem_uniformity (α := G) hε
    change {p : G × G | dist p.1 p.2 < ε} ∈
      Filter.comap (fun p : G × G => p.2 * p.1⁻¹) (𝓝 (1 : G)) at hh
    obtain ⟨U,hU,hS⟩ := mem_comap.1 hh
    exact ⟨U,hU,fun x y h => hS (show (x,y) ∈ (fun p : G × G => p.2*p.1⁻¹) ⁻¹' U from h)⟩
  refine ⟨d,fun x y => ⟨hNonneg x y,ciSup_le fun _ => min_le_left _ _⟩,
    hSym,?_,?_,?_,?_,?_⟩
  · intro x y
    constructor
    · intro h
      have h' := (hRoot x y).trans_eq h
      by_contra hh
      have hp : 0 < dist x y := dist_pos.2 hh
      exact (lt_min (by norm_num) hp).not_ge h'
    · rintro rfl
      simp [d]
  · intro x y z
    apply ciSup_le
    intro a
    have h₁ := hD x y a
    have h₂ := hD y z a
    calc
      min 1 (dist (x*a) (z*a)) ≤
          min 1 (dist (x*a) (y*a)) + min 1 (dist (y*a) (z*a)) := by
        by_cases hx : dist (x*a) (y*a) ≤ 1 <;> by_cases hy : dist (y*a) (z*a) ≤ 1
        · rw [min_eq_right hx,min_eq_right hy]
          exact (min_le_right _ _).trans (dist_triangle _ _ _)
        · rw [min_eq_left (le_of_not_ge hy)]
          exact (min_le_left _ _).trans (le_add_of_nonneg_left (le_min (by norm_num) dist_nonneg))
        · rw [min_eq_left (le_of_not_ge hx)]
          exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min (by norm_num) dist_nonneg))
        · rw [min_eq_left (le_of_not_ge hx)]
          exact (min_le_left _ _).trans (le_add_of_nonneg_right (le_min (by norm_num) dist_nonneg))
      _ ≤ d x y + d y z := add_le_add h₁ h₂
  · intro x y a
    have hs : Function.Surjective (fun b : G => a*b) :=
      fun b => ⟨a⁻¹*b,by simp [← mul_assoc]⟩
    simpa only [d,mul_assoc] using hs.iSup_comp (fun b => min 1 (dist (x*b) (y*b)))
  · intro x ε hε
    obtain ⟨U,hU,hCtl⟩ := hUniform (ε/2) (by linarith)
    have mF : Continuous (fun y : G => y*x⁻¹) := continuous_id.mul continuous_const
    have hN : (fun y : G => y*x⁻¹) ⁻¹' U ∈ 𝓝 x :=
      mF.continuousAt.preimage_mem_nhds (by simpa only [mul_inv_cancel] using hU)
    refine mem_of_superset hN (fun y hy => ?_)
    change y*x⁻¹ ∈ U at hy
    have hys : ∀ a : G, min 1 (dist (x*a) (y*a)) ≤ ε/2 := by
      intro a
      have hyy : (y*a)*(x*a)⁻¹ ∈ U := by
        simpa only [mul_inv_rev,mul_assoc,mul_inv_cancel_left] using hy
      exact (min_le_right _ _).trans (hCtl _ _ hyy).le
    exact (ciSup_le hys).trans_lt (by linarith)
  · intro x N hN
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.1 hN
    refine ⟨min 1 r,lt_min (by norm_num) hr,fun y hy => hsub ?_⟩
    change dist y x < r
    have hh : min 1 (dist x y) < min 1 r := (hRoot x y).trans_lt hy
    rw [dist_comm]
    by_contra! h
    exact hh.not_ge (min_le_min_left 1 h)

#print axioms bounded_compatible_rightInvariant_distance

end InvariantsUniversality.Transport.Transfer


open Set Filter
open scoped Topology

namespace InvariantsUniversality.Transport.Transfer

/-- Closed bounded-Lipschitz profiles in the full Tychonoff cube.
No completeness assumption on d is involved. -/
def LipschitzProfileSet {G : Type*} (d : G → G → ℝ) :
    Set (G → Set.Icc (0 : ℝ) 1) :=
  {f | ∀ x y, |(f y).val - (f x).val| ≤ d x y}

abbrev LipschitzProfile {G : Type*} (d : G → G → ℝ) := ↥(LipschitzProfileSet d)

theorem isClosed_lipschitzProfileSet {G : Type*} (d : G → G → ℝ) :
    IsClosed (LipschitzProfileSet d) := by
  rw [show LipschitzProfileSet d = ⋂ x : G, ⋂ y : G, {f | |(f y : ℝ) - (f x : ℝ)| ≤ d x y} by
    ext f; simp [LipschitzProfileSet]]
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_le (((continuous_subtype_val.comp (continuous_apply y)).sub
      (continuous_subtype_val.comp (continuous_apply x))).abs) continuous_const

theorem compact_lipschitzProfile {G : Type*} (d : G → G → ℝ) :
    CompactSpace (LipschitzProfile d) :=
  isCompact_iff_compactSpace.1 (isClosed_lipschitzProfileSet d).isCompact

theorem continuous_lipschitzProfile_value {G : Type*} [TopologicalSpace G]
    {d : G → G → ℝ} (hBall : ∀ x ε, 0 < ε → {y | d x y < ε} ∈ 𝓝 x)
    (f : LipschitzProfile d) : Continuous (fun x => (f.val x).val) := by
  apply continuous_iff_continuousAt.2
  intro x
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hBall x ε hε] with y hy
  rw [Real.dist_eq]
  exact (f.property x y).trans_lt hy

/-- Compactness makes dense coordinate restriction an embedding.
There is no separate completion/extension theorem for the profile
coordinates. -/
theorem closedEmbedding_lipschitzProfile_denseEval {G : Type*} [TopologicalSpace G]
    {d : G → G → ℝ} (hBall : ∀ x ε, 0 < ε → {y | d x y < ε} ∈ 𝓝 x)
    {a : ℕ → G} (ha : DenseRange a) :
    Topology.IsClosedEmbedding (fun (f : LipschitzProfile d) (n : ℕ) => f.val (a n)) := by
  let D (f : LipschitzProfile d) (n : ℕ) := f.val (a n)
  have mD : Continuous D := continuous_pi fun n => (continuous_apply _).comp continuous_subtype_val
  have hInj : Function.Injective D := by
    intro f g h
    apply Subtype.ext
    funext x
    apply Subtype.ext
    have he := ha.equalizer (continuous_lipschitzProfile_value hBall f)
      (continuous_lipschitzProfile_value hBall g) (by
        funext i
        exact congrArg Subtype.val (congrFun h i))
    exact congrFun he x
  let hC := compact_lipschitzProfile d
  exact mD.isClosedEmbedding hInj

theorem polish_lipschitzProfile {G : Type*} [TopologicalSpace G]
    {d : G → G → ℝ} (hBall : ∀ x ε, 0 < ε → {y | d x y < ε} ∈ 𝓝 x)
    {a : ℕ → G} (ha : DenseRange a) : PolishSpace (LipschitzProfile d) :=
  (closedEmbedding_lipschitzProfile_denseEval hBall ha).polishSpace

theorem measurable_lipschitzProfile_of_dense_eval {G P : Type*} [TopologicalSpace G]
    [MeasurableSpace P] {d : G → G → ℝ}
    [MeasurableSpace (LipschitzProfile d)] [BorelSpace (LipschitzProfile d)]
    (hBall : ∀ x ε, 0 < ε → {y | d x y < ε} ∈ 𝓝 x)
    {a : ℕ → G} (ha : DenseRange a) {F : P → LipschitzProfile d}
    (mF : ∀ n, Measurable (fun p => (F p).val (a n))) : Measurable F :=
  ((closedEmbedding_lipschitzProfile_denseEval hBall ha).measurableEmbedding.measurable_comp_iff).1
    (Measurable.of_eval mF)

/-- The actual action on curves is precomposition by right
translation. This is a left action with no choice of representatives. -/
@[instance_reducible] def lipschitzProfileAction {G : Type*} [Group G] {d : G → G → ℝ}
    (hRight : ∀ x y a, d (x*a) (y*a) = d x y) : MulAction G (LipschitzProfile d) where
  smul a f := ⟨fun x => f.val (x*a),fun x y => hRight x y a ▸ f.property (x*a) (y*a)⟩
  one_smul f := by ext x; change ((f.val (x*1)).val) = (f.val x).val; rw [mul_one]
  mul_smul a b f := by
    ext x
    change ((f.val (x*(a*b))).val) = (f.val ((x*a)*b)).val
    rw [mul_assoc]

theorem continuous_lipschitzProfileAction {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    {d : G → G → ℝ} (hBall : ∀ x ε, 0 < ε → {y | d x y < ε} ∈ 𝓝 x)
    (hRight : ∀ x y a, d (x*a) (y*a) = d x y) :
    let _I := lipschitzProfileAction hRight
    ContinuousSMul G (LipschitzProfile d) := by
  let I := lipschitzProfileAction hRight
  refine ⟨?_⟩
  let A (w : G × LipschitzProfile d) : LipschitzProfile d := w.1 • w.2
  change Continuous A
  apply Continuous.subtype_mk
  apply continuous_pi
  intro x
  apply Continuous.subtype_mk
  change Continuous (fun w : G × LipschitzProfile d => (w.2.val (x*w.1)).val)
  apply continuous_iff_continuousAt.2
  intro w
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hHalf : 0 < ε/2 := by linarith
  have hL : Continuous (fun v : G × LipschitzProfile d => x*v.1) :=
    continuous_const.mul continuous_fst
  have hOne : ∀ᶠ v in 𝓝 w, d (x*w.1) (x*v.1) < ε/2 :=
    hL.continuousAt.preimage_mem_nhds (hBall (x*w.1) (ε/2) hHalf)
  have hE : Continuous (fun v : G × LipschitzProfile d => (v.2.val (x*w.1)).val) :=
    continuous_subtype_val.comp ((continuous_apply _).comp (continuous_subtype_val.comp continuous_snd))
  have he := Metric.tendsto_nhds.1 (hE.continuousAt (x := w)) (ε/2) hHalf
  filter_upwards [hOne,he] with v hv he
  have hFirst : dist (v.2.val (x*v.1)).val (v.2.val (x*w.1)).val < ε/2 := by
    rw [Real.dist_eq]
    exact (v.2.property (x*w.1) (x*v.1)).trans_lt hv
  exact (dist_triangle _ (v.2.val (x*w.1)).val _).trans_lt
    ((add_lt_add hFirst he).trans_le (by linarith))

#print axioms compact_lipschitzProfile
#print axioms polish_lipschitzProfile
#print axioms continuous_lipschitzProfileAction

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped Topology

namespace InvariantsUniversality.Transport.Transfer

noncomputable def distanceToCategoryCarrier {G : Type*} (d : G → G → ℝ)
    (F : Set G) (x : G) : ℝ := by
  classical
  exact if F.Nonempty then sInf (d x '' F) else 1

private theorem carrierDist_bddBelow {G : Type*} {d : G → G → ℝ}
    (hNonneg : ∀ x y, 0 ≤ d x y) (F : Set G) (x : G) :
    BddBelow (d x '' F) :=
  ⟨0,by rintro _ ⟨a,_,rfl⟩; exact hNonneg x a⟩

theorem distanceToCategoryCarrier_bound {G : Type*} {d : G → G → ℝ}
    (hB : ∀ x y, 0 ≤ d x y ∧ d x y ≤ 1) (F : Set G) (x : G) :
    distanceToCategoryCarrier d F x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  unfold distanceToCategoryCarrier
  split
  · rename_i hF
    obtain ⟨a,ha⟩ := hF
    exact ⟨Real.sInf_nonneg (by rintro _ ⟨a,_,rfl⟩; exact (hB x a).1),
      (csInf_le (carrierDist_bddBelow (fun x y => (hB x y).1) F x) ⟨a,ha,rfl⟩).trans (hB x a).2⟩
  · exact ⟨by norm_num,le_rfl⟩

theorem abs_sub_distanceToCategoryCarrier_le {G : Type*} {d : G → G → ℝ}
    (h₀ : ∀ x y, 0 ≤ d x y) (hSym : ∀ x y, d x y = d y x)
    (hTri : ∀ x y z, d x z ≤ d x y + d y z) (F : Set G) (x y : G) :
    |distanceToCategoryCarrier d F y - distanceToCategoryCarrier d F x| ≤ d x y := by
  classical
  by_cases hF : F.Nonempty
  · have hh (x y : G) : sInf (d y '' F) - d y x ≤ sInf (d x '' F) := by
      apply le_csInf (hF.image _)
      rintro _ ⟨a,ha,rfl⟩
      have h₁ := csInf_le (carrierDist_bddBelow h₀ F y) (show d y a ∈ d y '' F from ⟨a,ha,rfl⟩)
      linarith [hTri y x a]
    simp only [distanceToCategoryCarrier,ite_eq_left hF]
    rw [abs_le]
    have h₁ := hh x y
    have h₂ := hh y x
    rw [hSym y x] at h₁
    exact ⟨by linarith,by linarith⟩
  · simpa only [distanceToCategoryCarrier,ite_eq_right hF,sub_self,abs_zero] using h₀ x y

theorem distanceToCategoryCarrier_lt_iff {G : Type*} {d : G → G → ℝ}
    (h₀ : ∀ x y, 0 ≤ d x y) (F : Set G) (x : G) {r : ℝ} (hr : r ≤ 1) :
    distanceToCategoryCarrier d F x < r ↔ ({y | d x y < r} ∩ F).Nonempty := by
  classical
  by_cases hF : F.Nonempty
  · simp only [distanceToCategoryCarrier,ite_eq_left hF]
    rw [csInf_lt_iff (carrierDist_bddBelow h₀ F x) (hF.image _)]
    exact ⟨fun ⟨b,⟨a,ha,hb⟩,hbr⟩ => ⟨a,by change d x a < r; rwa [hb],ha⟩,
      fun ⟨a,har,ha⟩ => ⟨d x a,⟨a,ha,rfl⟩,har⟩⟩
  · simp only [distanceToCategoryCarrier,ite_eq_right hF]
    exact ⟨fun h => (hr.not_gt h).elim,fun h => (hF (h.mono inter_subset_right)).elim⟩

theorem zero_distanceToCategoryCarrier_iff {G : Type*} [TopologicalSpace G]
    {d : G → G → ℝ} (hB : ∀ x y, 0 ≤ d x y ∧ d x y ≤ 1)
    (hdiag : ∀ x, d x x = 0)
    (hLocal : ∀ x (N : Set G), N ∈ 𝓝 x → ∃ ε : ℝ, 0 < ε ∧ {y | d x y < ε} ⊆ N)
    {F : Set G} (mF : IsClosed F) (x : G) :
    distanceToCategoryCarrier d F x = 0 ↔ x ∈ F := by
  classical
  constructor
  · intro hx
    by_contra hnot
    obtain ⟨ε,hε,hSub⟩ := hLocal x Fᶜ (mF.isOpen_compl.mem_nhds hnot)
    have hlt : distanceToCategoryCarrier d F x < min ε 1 := by
      rw [hx]
      exact lt_min hε (by norm_num)
    obtain ⟨a,ha,hF⟩ := (distanceToCategoryCarrier_lt_iff (fun x y => (hB x y).1) F x
      (min_le_right ε 1)).1 hlt
    exact (hSub ((show d x a < min ε 1 from ha).trans_le (min_le_left _ _))) hF
  · intro hx
    have hF : F.Nonempty := ⟨x,hx⟩
    rw [distanceToCategoryCarrier,ite_eq_left hF]
    exact le_antisymm ((csInf_le (carrierDist_bddBelow (fun x y => (hB x y).1) F x)
      ⟨x,hx,rfl⟩).trans_eq (hdiag x))
      (Real.sInf_nonneg (by rintro _ ⟨a,_,rfl⟩; exact (hB x a).1))

theorem distanceToCategoryCarrier_rightImage {G : Type*} [Group G] {d : G → G → ℝ}
    (hRight : ∀ x y a, d (x*a) (y*a) = d x y) (F : Set G) (x a : G) :
    distanceToCategoryCarrier d ((fun y => y*a⁻¹) '' F) x =
      distanceToCategoryCarrier d F (x*a) := by
  classical
  have hE : ((fun y => y*a⁻¹) '' F).Nonempty ↔ F.Nonempty := image_nonempty
  by_cases hF : F.Nonempty
  · simp only [distanceToCategoryCarrier,ite_eq_left (hE.2 hF),ite_eq_left hF]
    rw [image_image]
    exact congrArg (fun f => sInf (f '' F)) (funext fun y => by
      rw [← hRight x (y*a⁻¹) a]
      simp [mul_assoc])
  · simp only [distanceToCategoryCarrier,ite_eq_right (fun h => hF (hE.1 h)),ite_eq_right hF]

theorem measurable_distanceToCategorySection {P G : Type*}
    [MeasurableSpace P] [TopologicalSpace G] [BaireSpace G]
    [MeasurableSpace G] [BorelSpace G]
    {B : Set (Set G)} (hBc : B.Countable) (hB : TopologicalSpace.IsTopologicalBasis B)
    {S : Set (P × G)} (mS : MeasurableSet S)
    {d : G → G → ℝ} (h₀ : ∀ x y, 0 ≤ d x y)
    (hTri : ∀ x y z, d x z ≤ d x y + d y z)
    (hBall : ∀ x ε, 0 < ε → {y | d x y < ε} ∈ 𝓝 x)
    (hBnd : ∀ x y, d x y ≤ 1) (x : G) :
    Measurable (fun p => distanceToCategoryCarrier d (categoryCarrier (Prod.mk p ⁻¹' S)) x) := by
  apply measurable_of_Iio
  intro r
  by_cases hr : r ≤ 1
  · have hopen : IsOpen {y | d x y < r} := by
      apply isOpen_iff_mem_nhds.2
      intro y hy
      have hp : 0 < r - d x y := sub_pos.2 hy
      exact mem_of_superset (hBall y _ hp) (fun z hz => by
        change d x z < r
        change d y z < r-d x y at hz
        linarith [hTri x y z])
    have he : (fun p => distanceToCategoryCarrier d (categoryCarrier (Prod.mk p ⁻¹' S)) x) ⁻¹' Iio r =
        {p | ({y | d x y < r} ∩ categoryCarrier (Prod.mk p ⁻¹' S)).Nonempty} := by
      ext p
      exact distanceToCategoryCarrier_lt_iff h₀ _ x hr
    rw [he]
    exact measurable_categoryCarrier_hits hBc hB mS hopen
  · have he : (fun p => distanceToCategoryCarrier d (categoryCarrier (Prod.mk p ⁻¹' S)) x) ⁻¹' Iio r = univ := by
      ext p
      exact ⟨fun _ => mem_univ _,fun _ => (distanceToCategoryCarrier_bound
        (fun x y => ⟨h₀ x y,hBnd x y⟩) _ x).2.trans_lt (lt_of_not_ge hr)⟩
    rw [he]
    exact MeasurableSet.univ

#print axioms distanceToCategoryCarrier_rightImage
#print axioms zero_distanceToCategoryCarrier_iff
#print axioms measurable_distanceToCategorySection

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped Topology

namespace InvariantsUniversality.Transport.Transfer

universe u v

/-- A physical Borel action has a measurable equivariant embedding
into a compact metrizable continuous action. The Borel image is
not asserted closed; its image measure is supported there. -/
structure CompactBorelMulActionModel (G : Type u) (X : Type v)
    [Monoid G] [TopologicalSpace G] [MulAction G X] [MeasurableSpace X] where
  Space : Type u
  topology : TopologicalSpace Space
  compact : @CompactSpace Space topology
  polish : @PolishSpace Space topology
  action : MulAction G Space
  continuousAction : @ContinuousSMul G Space action.toSMul _ topology
  embed : X → Space
  embedding : @MeasurableEmbedding X Space _ (@borel _ topology) embed
  equivariant : ∀ g x, embed (g • x) = action.smul g (embed x)

theorem borel_action_compact_continuous_realization {G : Type u} {X : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] (mAct : Measurable (fun w : G × X => w.1 • w.2)) :
    Nonempty (CompactBorelMulActionModel G X) := by
  classical
  obtain ⟨d,hB,hSym,hZero,hTri,hRight,hBall,hLocal⟩ :=
    bounded_compatible_rightInvariant_distance (G := G)
  obtain ⟨a,hA⟩ := TopologicalSpace.exists_dense_seq G
  obtain ⟨B,hBc,_,hB'⟩ := TopologicalSpace.exists_countable_basis G
  let K := LipschitzProfile d
  let : CompactSpace K := compact_lipschitzProfile d
  let : PolishSpace K := polish_lipschitzProfile hBall hA
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : MulAction G K := lipschitzProfileAction hRight
  let : ContinuousSMul G K := continuous_lipschitzProfileAction hBall hRight
  let Y := ℕ → K
  let Yact : MulAction G Y := Pi.mulAction G
  have yCont : ContinuousSMul G Y := ⟨continuous_pi fun n =>
    continuous_smul.comp (continuous_fst.prodMk ((continuous_apply n).comp continuous_snd))⟩
  let W (n : ℕ) : Set (X × G) := {q | q.2 • q.1 ∈ MeasurableSpace.natGeneratingSequence X n}
  have mW (n : ℕ) : MeasurableSet (W n) :=
    (MeasurableSpace.measurableSet_natGeneratingSequence (α:=X) n).preimage
      (mAct.comp (measurable_snd.prodMk measurable_fst))
  let C (n : ℕ) (x : X) := categoryCarrier (Prod.mk x ⁻¹' W n)
  let e (x : X) (n : ℕ) : K :=
    ⟨fun g => ⟨distanceToCategoryCarrier d (C n x) g,distanceToCategoryCarrier_bound hB _ _⟩,
      abs_sub_distanceToCategoryCarrier_le (fun x y => (hB x y).1) hSym hTri _⟩
  have hMeas (n : ℕ) : Measurable (fun x => e x n) := by
    apply measurable_lipschitzProfile_of_dense_eval hBall hA
    intro i
    exact (measurable_distanceToCategorySection hBc hB' (mW n) (fun x y => (hB x y).1)
      hTri hBall (fun x y => (hB x y).2) (a i)).subtype_mk
  have hEmbed : Measurable e := Measurable.of_eval hMeas
  have hEvEq (x y : X) (he : e x = e y) (n : ℕ) : C n x = C n y := by
    ext g
    have hh := congrArg (fun v : Y => ((v n).val g).val) he
    rw [← zero_distanceToCategoryCarrier_iff hB (fun z => (hZero z z).2 rfl) hLocal
      (isClosed_categoryCarrier _) g,
      ← zero_distanceToCategoryCarrier_iff hB (fun z => (hZero z z).2 rfl) hLocal
      (isClosed_categoryCarrier _) g]
    change distanceToCategoryCarrier d (C n x) g = 0 ↔ distanceToCategoryCarrier d (C n y) g = 0
    change distanceToCategoryCarrier d (C n x) g = distanceToCategoryCarrier d (C n y) g at hh
    rw [hh]
  have hInj : Function.Injective e := by
    intro x y hxy
    have hRec (n : ℕ) (z : X) : (Prod.mk z ⁻¹' W n) =ᶠ[residual G] C n z :=
      categoryCarrier_recovers_baire_set ((mW n).preimage measurable_prodMk_left).baireMeasurableSet
    have hh (n : ℕ) : ∀ᶠ g in residual G,
        (g • x ∈ MeasurableSpace.natGeneratingSequence X n) =
          (g • y ∈ MeasurableSpace.natGeneratingSequence X n) :=
      (hRec n x).trans ((hEvEq x y hxy n).symm ▸ (hRec n y).symm)
    obtain ⟨g,hg⟩ := (dense_of_mem_residual ((eventually_countable_forall.2 hh :
      ∀ᶠ g in residual G, ∀ n, (g • x ∈ MeasurableSpace.natGeneratingSequence X n) =
        (g • y ∈ MeasurableSpace.natGeneratingSequence X n)))).nonempty
    have hy : g • x = g • y := MeasurableSpace.injective_mapNatBool X (by
      funext n
      exact congrArg (fun p => @decide p (Classical.propDecidable p)) (hg n))
    simpa only [inv_smul_smul] using congrArg (fun w : X => g⁻¹ • w) hy
  have hEquiv (g : G) (x : X) : e (g • x) = Yact.smul g (e x) := by
    funext n
    apply Subtype.ext
    funext h
    apply Subtype.ext
    have hPre : Prod.mk (g • x) ⁻¹' W n = (Homeomorph.mulRight g⁻¹) '' (Prod.mk x ⁻¹' W n) := by
      ext a
      constructor
      · intro ha
        have hh : a*g ∈ Prod.mk x ⁻¹' W n := by
          change (a*g) • x ∈ MeasurableSpace.natGeneratingSequence X n
          rw [mul_smul]
          exact ha
        exact ⟨a*g,hh,by change a*g*g⁻¹ = a; simp [mul_assoc]⟩
      · rintro ⟨b,hb,rfl⟩
        change (b*g⁻¹) • (g • x) ∈ MeasurableSpace.natGeneratingSequence X n
        rw [mul_smul,inv_smul_smul]
        exact hb
    have hC : C n (g • x) = (Homeomorph.mulRight g⁻¹) '' C n x := by
      simp only [C,hPre,categoryCarrier_image]
    change distanceToCategoryCarrier d (C n (g • x)) h =
      distanceToCategoryCarrier d (C n x) (h*g)
    rw [hC]
    exact distanceToCategoryCarrier_rightImage hRight _ h g
  have hM := hEmbed.measurableEmbedding hInj
  have hMB : @MeasurableEmbedding X Y _ (borel Y) e := by
    rw [← BorelSpace.measurable_eq (α := Y)]
    exact hM
  exact ⟨⟨Y,inferInstance,inferInstance,inferInstance,Yact,yCont,e,hMB,hEquiv⟩⟩

#print axioms borel_action_compact_continuous_realization

end InvariantsUniversality.Transport.Transfer

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace InvariantsUniversality.Transport.Transfer

universe u v

theorem CompactBorelMulActionModel.stabilizer_eq {G : Type u} {X : Type v}
    [Group G] [TopologicalSpace G] [MulAction G X] [MeasurableSpace X]
    (M : CompactBorelMulActionModel G X) (x : X) :
    let _act := M.action
    (MulAction.stabilizer G (M.embed x) : Set G) = (MulAction.stabilizer G x : Set G) := by
  let _act := M.action
  let _meas := @borel M.Space M.topology
  ext g
  change M.action.smul g (M.embed x) = M.embed x ↔ g • x = x
  rw [← M.equivariant]
  exact ⟨fun h => M.embedding.injective h,congrArg M.embed⟩

/-- The compact model pushforward preserves the old invariant law;
every spatial chart remains inside the actual embedded Borel piece.
No orbit countability or source nonsingularity is changed. -/
theorem borel_action_chart_in_compact_model {G : Type u} {X : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] (mAct : Measurable (fun w : G × X => w.1 • w.2))
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {A : Set X} (mA : MeasurableSet A)
    (hN : ∀ x ∈ A, ¬ IsOpen (MulAction.stabilizer G x : Set G))
    {U : Set G} (oU : IsOpen U) (eU : (1 : G) ∈ U) :
    ∃ M : CompactBorelMulActionModel G X,
      let _top := M.topology
      let _meas := @borel M.Space M.topology
      let _act := M.action
      let Λ := μ.map M.embed
      ∃ F : Set (LocalSpatialChart G M.Space Λ U), F.Countable ∧
        (∀ J ∈ F, J.carrier ⊆ M.embed '' A ∧ 0 < Λ J.carrier ∧ Λ J.carrier ≠ ∞) ∧
        F.PairwiseDisjoint LocalSpatialChart.carrier ∧
        Λ (M.embed '' A \ ⋃ J ∈ F, J.carrier) = 0 := by
  obtain ⟨M⟩ := borel_action_compact_continuous_realization mAct
  refine ⟨M,?_⟩
  let _top := M.topology
  let _meas := @borel M.Space M.topology
  let _borel : BorelSpace M.Space := ⟨rfl⟩
  let _act := M.action
  let _polish := M.polish
  let _continuous := M.continuousAction
  let Λ := μ.map M.embed
  have hPres' (g : G) : MeasurePreserving (fun y : M.Space => g • y) Λ Λ := by
    have mG : Measurable (fun y : M.Space => g • y) := (continuous_const.smul continuous_id).measurable
    refine ⟨mG,?_⟩
    change (μ.map M.embed).map (fun y => g • y) = μ.map M.embed
    calc
      _ = μ.map ((fun y : M.Space => g • y) ∘ M.embed) :=
        Measure.map_map mG M.embedding.measurable
      _ = μ.map (M.embed ∘ (fun x : X => g • x)) := by
        congr 1
        funext x
        exact (M.equivariant g x).symm
      _ = _ := by rw [← Measure.map_map M.embedding.measurable (hμ g).measurable,(hμ g).map_eq]
  have hMeas : MeasurableSet (M.embed '' A) := M.embedding.measurableSet_image' mA
  have hN' : ∀ y ∈ M.embed '' A, ¬ IsOpen (MulAction.stabilizer G y : Set G) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [M.stabilizer_eq]
    exact hN x hx
  let := TopologicalSpace.upgradeIsCompletelyMetrizable G
  exact local_spatial_charts_finite_invariant Λ hPres' hMeas hN' oU eU

#print axioms CompactBorelMulActionModel.stabilizer_eq
#print axioms borel_action_chart_in_compact_model

end InvariantsUniversality.Transport.Transfer

open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer

noncomputable def measurableEquiv_preimage_of_embedded_range {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Nonempty X]
    {e : X → Y} (me : MeasurableEmbedding e)
    (S : Set Y) (hS : S ⊆ Set.range e) : (e ⁻¹' S : Set X) ≃ᵐ S := by
  let Q := Function.extend e id (fun _ => Classical.choice ‹Nonempty X›)
  have mQ : Measurable Q := me.measurable_extend measurable_id measurable_const
  have hQ (x : X) : Q (e x) = x := me.injective.extend_apply _ _ x
  have hE (y : S) : e (Q y.val) = y.val := by
    obtain ⟨x,hx⟩ := hS y.property
    rw [← hx,hQ]
  let q (y : S) : (e ⁻¹' S : Set X) := ⟨Q y.val, by change e (Q y.val) ∈ S; rw [hE]; exact y.property⟩
  refine ⟨⟨fun x => ⟨e x.val,x.property⟩,q,?_,?_⟩,?_,?_⟩
  · intro x; exact Subtype.ext (hQ x.val)
  · intro y; exact Subtype.ext (hE y)
  · exact (me.measurable.comp measurable_subtype_coe).subtype_mk
  · exact (mQ.comp measurable_subtype_coe).subtype_mk

theorem map_subtype_comap_of_embedding_preimage {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [Nonempty X]
    (μ : Measure X) {e : X → Y} (me : MeasurableEmbedding e)
    {S : Set Y} (mS : MeasurableSet S) (hS : S ⊆ Set.range e) :
    (μ.comap (Subtype.val : (e ⁻¹' S : Set X) → X)).map
        (measurableEquiv_preimage_of_embedded_range me S hS) =
      (μ.map e).comap (Subtype.val : S → Y) := by
  let E := measurableEquiv_preimage_of_embedded_range me S hS
  ext V mV
  rw [Measure.map_apply E.measurable mV,
    (MeasurableEmbedding.subtype_coe (mS.preimage me.measurable)).comap_apply,
    (MeasurableEmbedding.subtype_coe mS).comap_apply,
    Measure.map_apply me.measurable ((MeasurableEmbedding.subtype_coe mS).measurableSet_image' mV)]
  congr 1
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨E p,hp,rfl⟩
  · rintro ⟨y,hy,hx⟩
    have H : e x ∈ S := hx ▸ y.property
    refine ⟨⟨x,H⟩,?_,rfl⟩
    change E ⟨x,H⟩ ∈ V
    exact (show E ⟨x,H⟩ = y from Subtype.ext hx.symm) ▸ hy

/-- Pull back the chart itself from the compact continuous model, not
just its ambient orbit classification. Both bases and carrier are
original physical points, with their exact original measure. -/
noncomputable def pullback_local_spatial_chart {G X Y : Type*}
    [Group G] [MulAction G X] [MulAction G Y]
    [MeasurableSpace X] [MeasurableSpace Y] [Nonempty X]
    (μ : Measure X) {e : X → Y} (me : MeasurableEmbedding e)
    (he : ∀ g : G, ∀ x : X, e (g • x) = g • e x)
    {U : Set G} (J : LocalSpatialChart G Y (μ.map e) U)
    (hJ : J.carrier ⊆ Set.range e) : LocalSpatialChart G X μ U := by
  let B := measurableEquiv_preimage_of_embedded_range me J.base (J.baseSubsetCarrier.trans hJ)
  let C := measurableEquiv_preimage_of_embedded_range me J.carrier hJ
  let P : (e ⁻¹' J.base : Set X) × Stream ≃ᵐ J.base × Stream :=
    MeasurableEquiv.prodCongr B (MeasurableEquiv.refl Stream)
  let E := P.trans (J.equiv.trans C.symm)
  refine ⟨e ⁻¹' J.base,e ⁻¹' J.carrier,J.measurableBase.preimage me.measurable,
    J.measurableCarrier.preimage me.measurable,preimage_mono J.baseSubsetCarrier,E,?_,?_⟩
  · intro w
    obtain ⟨g,hg,ho⟩ := J.localOrbit (P w)
    refine ⟨g,hg,me.injective ?_⟩
    rw [he]
    have hs := congrArg Subtype.val (C.apply_symm_apply (J.equiv (P w)))
    change e (E w).val = g • e w.1.val
    exact hs.trans ho
  · let α := μ.comap (Subtype.val : (e ⁻¹' J.carrier : Set X) → X)
    let β := (μ.map e).comap (Subtype.val : J.carrier → Y)
    let γ := β.map J.equiv.symm
    let q := (γ.fst.map B.symm)
    have heC : α.map C = β := map_subtype_comap_of_embedding_preimage μ me J.measurableCarrier hJ
    have hγ : γ = γ.fst.prod (fair ℕ) := J.independentFair
    have hA : α.map E.symm = γ.map P.symm := by
      unfold γ
      rw [← heC]
      simp_rw [Measure.map_map P.symm.measurable J.equiv.symm.measurable,
        Measure.map_map (P.symm.measurable.comp J.equiv.symm.measurable) C.measurable]
      rfl
    have hP : γ.map P.symm = q.prod (fair ℕ) := by
      change γ.map (Prod.map B.symm id) = q.prod (fair ℕ)
      calc
        _ = (γ.fst.prod (fair ℕ)).map (Prod.map B.symm id) := congrArg _ hγ
        _ = _ := by
          unfold q
          rw [← Measure.map_prod_map _ _ B.symm.measurable
            (measurable_id : Measurable (id : Stream → Stream)),Measure.map_id]
    have hh : α.map E.symm = q.prod (fair ℕ) := hA.trans hP
    change α.map E.symm = (α.map E.symm).fst.prod (fair ℕ)
    rw [hh]
    have he : (q.prod (fair ℕ)).fst = q := by
      change Measure.map Prod.fst (q.prod (fair ℕ)) = q
      rw [Measure.map_fst_prod,measure_univ,one_smul]
    rw [he]

#print axioms map_subtype_comap_of_embedding_preimage
#print axioms pullback_local_spatial_chart

/-- The fixed finite invariant merely-Borel action has the exact
original-space spatial chart family used in deterministic repair.
The countable Borel orbit partition is independent of this statement. -/
theorem borel_action_spatial_charts_finite_invariant {G X : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MulAction G X] (mAct : Measurable (fun w : G × X => w.1 • w.2))
    (μ : Measure X) [IsFiniteMeasure μ] (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {A : Set X} (mA : MeasurableSet A)
    (hN : ∀ x ∈ A, ¬ IsOpen (MulAction.stabilizer G x : Set G))
    {U : Set G} (oU : IsOpen U) (eU : (1 : G) ∈ U) :
    ∃ H : Set (LocalSpatialChart G X μ U), H.Countable ∧
      (∀ J ∈ H, J.carrier ⊆ A ∧ 0 < μ J.carrier ∧ μ J.carrier ≠ ∞) ∧
      H.PairwiseDisjoint LocalSpatialChart.carrier ∧ μ (A \ ⋃ J ∈ H, J.carrier) = 0 := by
  obtain ⟨M,hM⟩ := borel_action_chart_in_compact_model mAct μ hμ mA hN oU eU
  let _top := M.topology
  let _meas := @borel M.Space M.topology
  let _act := M.action
  obtain ⟨F,hF,hs,hD,h0⟩ := hM
  let e := M.embed
  let Λ := μ.map e
  let pull (J : F) : LocalSpatialChart G X μ U :=
    pullback_local_spatial_chart μ M.embedding M.equivariant J.val
      ((hs J.val J.property).1.trans (image_subset_range _ _))
  let H := Set.range pull
  have hPull (J : F) : (pull J).carrier = e ⁻¹' J.val.carrier := rfl
  let hFtype : Countable F := hF.to_subtype
  refine ⟨H,countable_range pull,?_,?_,?_⟩
  · rintro Q ⟨J,rfl⟩
    rw [hPull,← Measure.map_apply M.embedding.measurable J.val.measurableCarrier]
    have hOld := hs J.val J.property
    exact ⟨fun x hx => (M.embedding.injective.mem_set_image.1 ((hOld.1) hx)),hOld.2⟩
  · rintro _ ⟨J,rfl⟩ _ ⟨K,rfl⟩ hd
    have hJK : J.val ≠ K.val := fun h => hd (congrArg pull (Subtype.ext h))
    change Disjoint (pull J).carrier (pull K).carrier
    rw [hPull,hPull]
    exact (hD J.property K.property hJK).preimage e
  · have hSet : A \ ⋃ J ∈ H, J.carrier = e ⁻¹' (e '' A \ ⋃ J ∈ F, J.carrier) := by
      ext x
      constructor
      · rintro ⟨hx,hn⟩
        refine ⟨⟨x,hx,rfl⟩,?_⟩
        intro h
        obtain ⟨J,hJ,hxJ⟩ := mem_iUnion₂.1 h
        have hh : x ∈ (pull ⟨J,hJ⟩).carrier := hxJ
        exact hn (mem_iUnion₂.2 ⟨pull ⟨J,hJ⟩,mem_range_self _,hh⟩)
      · rintro ⟨hx,hn⟩
        refine ⟨M.embedding.injective.mem_set_image.1 hx,?_⟩
        intro h
        obtain ⟨J,⟨K,rfl⟩,hxK⟩ := mem_iUnion₂.1 h
        exact hn (mem_iUnion₂.2 ⟨K.val,K.property,hxK⟩)
    rw [hSet,← Measure.map_apply M.embedding.measurable
      ((M.embedding.measurableSet_image' mA).diff (MeasurableSet.biUnion hF fun J _ =>
        J.measurableCarrier))]
    exact h0

#print axioms borel_action_spatial_charts_finite_invariant

end InvariantsUniversality.Transport.Transfer

open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer

/-- One original-space conull spatial chart yields a total two-sided
mod-null Borel representation and its exact base-law times tape. -/
theorem local_spatial_chart_as_transferIso {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {U : Set G}
    (J : LocalSpatialChart G X μ U) [Nonempty J.base]
    (hConull : ∀ᵐ x ∂μ, x ∈ J.carrier) :
    ∃ η : Measure J.base, ∃ _fin : IsFiniteMeasure η,
      ∃ f : TransferIso (η.prod (fair ℕ)) μ,
        ∀ z, f.toFun z = (J.equiv z).val := by
  let α : Measure J.carrier := μ.comap Subtype.val
  let ζ := α.map J.equiv.symm
  let η := ζ.fst
  let finα : IsFiniteMeasure α := ⟨by
    rw [(MeasurableEmbedding.subtype_coe J.measurableCarrier).comap_apply]
    exact measure_lt_top _ _⟩
  let finζ : IsFiniteMeasure ζ := Measure.isFiniteMeasure_map α J.equiv.symm
  let finη : IsFiniteMeasure η := Measure.isFiniteMeasure_map ζ Prod.fst
  let write : J.base × Stream → X := Subtype.val ∘ J.equiv
  have hWrite : MeasurableEmbedding write :=
    (MeasurableEmbedding.subtype_coe J.measurableCarrier).comp J.equiv.measurableEmbedding
  let default : J.base × Stream := (Classical.choice ‹Nonempty J.base›,fun _ => false)
  let read := Function.extend write id (fun _ => default)
  have hRead : Measurable read := hWrite.measurable_extend measurable_id measurable_const
  have hLeft (z : J.base × Stream) : read (write z) = z := hWrite.injective.extend_apply _ _ z
  have hRight : ∀ᵐ x ∂μ, write (read x) = x := by
    refine hConull.mono fun x hx => ?_
    obtain ⟨z,hz⟩ := J.equiv.surjective ⟨x,hx⟩
    have h' : write z = x := congrArg Subtype.val hz
    rw [← h',hLeft]
  have hζ : ζ = η.prod (fair ℕ) := J.independentFair
  have hF : (η.prod (fair ℕ)).map write = μ := by
    calc
      _ = ζ.map write := congrArg (Measure.map write) hζ.symm
      _ = (ζ.map J.equiv).map Subtype.val := (Measure.map_map measurable_subtype_coe J.equiv.measurable).symm
      _ = α.map Subtype.val :=
        congrArg (Measure.map Subtype.val) (MeasurableEquiv.map_symm_map J.equiv.symm)
      _ = μ := (map_comap_subtype_coe J.measurableCarrier μ).trans
        (Measure.restrict_eq_self_of_ae_mem hConull)
  have hR : μ.map read = η.prod (fair ℕ) := by
    calc
      _ = ((η.prod (fair ℕ)).map write).map read := congrArg (Measure.map read) hF.symm
      _ = _ := by
        rw [Measure.map_map hRead hWrite.measurable]
        have he : read ∘ write = id := funext hLeft
        rw [he,Measure.map_id]
  exact ⟨η,finη,⟨write,read,⟨hWrite.measurable,hF⟩,⟨hRead,hR⟩,ae_of_all _ hLeft,hRight⟩,
    fun _ => rfl⟩

#print axioms local_spatial_chart_as_transferIso

end InvariantsUniversality.Transport.Transfer

open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SharpRepair

/-- On one conull diffuse chart, the actual legal competitor subplan
pays for a deterministic map after the retained cutoff. Both the
physical gain and the additive cutoff loss use the original budgets. -/
theorem calibrated_diffuse_chart_against_competitor {G B X K : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [Finite K] [Nonempty K]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
    [MulAction G X] (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    (η : Measure B) [IsFiniteMeasure η] (J₀ : TransferIso (η.prod (fair ℕ)) μ)
    {ref : B → X} (mRef : Measurable ref) (hRef : ∀ z, ∃ g : G, g • ref z.1 = J₀.toFun z)
    {A : Set X} (mA : MeasurableSet A) {T : X → X} (mT : Measurable T)
    {color : X → ℕ} (mc : Measurable color) (V : ℕ → ℕ → Set G) (oV : ∀ i j, IsOpen (V i j))
    (E : K → Set (X × X)) (mE : ∀ e, MeasurableSet (E e))
    (hE : ∀ e, Equivalence (fun x y => (x,y) ∈ E e))
    (Family : ℕ → ℕ → Set (Set K)) (hUp : ∀ i j, IsUpperSet (Family i j))
    (oldOK : ∀ x ∈ A, (x,T x) ∈ calibratedOrbitEdge color V E Family)
    (hT : (partialGraphLaw μ A T).snd ≤ ν)
    (σ : Measure (X × X)) [IsFiniteMeasure σ] (hσX : σ.fst ≤ μ) (hσY : σ.snd ≤ ν)
    (hσ : ∀ᵐ z ∂σ, z ∈ calibratedOrbitEdge color V E Family) (k : ℕ) :
    ∃ (A' : Set X) (V' : X → X), MeasurableSet A' ∧ Measurable V' ∧ A ⊆ A' ∧
      (∀ x ∈ A', (x,V' x) ∈ calibratedOrbitEdge color V E Family) ∧
      (partialGraphLaw μ A' V').snd ≤ ν ∧
      (partialGraphLaw μ A T).real univ ≤ (partialGraphLaw μ A' V').real univ ∧
      σ.real univ ≤ (partialGraphLaw μ A' V').real univ + (partialGraphLaw μ A T).real univ / (k+1) ∧
      ((partialGraphLaw μ A' V').toSignedMeasure -
        (partialGraphLaw μ A T).toSignedMeasure).totalVariation.real univ ≤
          (2*(k : ℝ)+1) * ((partialGraphLaw μ A' V').real univ -
            (partialGraphLaw μ A T).real univ) := by
  let x₀ : X := Classical.choice ‹Nonempty X›
  let := upgradeStandardBorel X
  let R := calibratedOrbitEdge color V E Family
  have hR : AnalyticSet R := calibratedOrbitEdge_analytic mc oV mE Family mAct
  let π := partialGraphLaw μ A T
  have hπX : π.fst ≤ μ := (partialGraphLaw_source μ A mT).trans_le Measure.restrict_le_self
  have mGraph : Measurable (fun x : X => (x,T x)) := measurable_id.prodMk mT
  have mGInj : Function.Injective (fun x : X => (x,T x)) := fun _ _ h => congrArg Prod.fst h
  have hπ : ∀ᵐ z ∂π, z ∈ R :=
    ((mGraph.measurableEmbedding mGInj).ae_map_iff).2
      ((ae_restrict_mem mA).mono oldOK)
  obtain ⟨C,hCut,hS,hL,hBack,hEach,hAlt,hLow⟩ :=
    actual_retained_cutoff_paths_from_finite_laws hR x₀ x₀ π σ hπX hT hσX hσY hπ hσ k
  have hFwd (n : ℕ) (j : Fin (n+1)) : ∀ᵐ w ∂C n, (w.1 j,w.2 j) ∈ R := by
    filter_upwards [hAlt n] with w hw
    exact hw.1.2.1 _ (List.mem_ofFn.2 ⟨j,rfl⟩)
  obtain ⟨A',V',mA',mV',hSub,hLegal,hTarget,hν,hGain,hVariation⟩ :=
    calibrated_diffuse_realize_physical_cutoff mAct μ ν η J₀ mRef hRef mA mT mc V oV E mE hE
      Family hUp oldOK hT C k hCut hS hL hBack hEach hFwd
  refine ⟨A',V',mA',mV',hSub,hLegal,hν,?_,?_,hVariation⟩
  · rw [hGain]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  · let finC : IsFiniteMeasure (pathStartLaw C) := isFiniteMeasure_of_le μ (hS.trans Measure.sub_le)
    have hD : σ univ ≤ π univ + pathStartLaw C univ + π univ / (k+1 : ℕ) := by
      calc
        _ ≤ σ univ - π univ + π univ := le_tsub_add
        _ ≤ (pathStartLaw C univ + π univ / (k+1 : ℕ)) + π univ := add_le_add_left hLow _
        _ = _ := by ac_rfl
    have hTop : π univ + pathStartLaw C univ + π univ / (k+1 : ℕ) ≠ ∞ := by
      have hNe : (((k+1 : ℕ) : ℝ≥0∞)) ≠ 0 := by simp
      exact ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top π _,measure_ne_top (pathStartLaw C) _⟩,
          ENNReal.div_ne_top (measure_ne_top π _) hNe⟩
    have hReal := ENNReal.toReal_mono hTop hD
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top π _,measure_ne_top (pathStartLaw C) _⟩)
      (ENNReal.add_ne_top.mp hTop).2,
      ENNReal.toReal_add (measure_ne_top π _) (measure_ne_top (pathStartLaw C) _),
      ENNReal.toReal_div] at hReal
    rw [hGain]
    change σ.real univ ≤ π.real univ + (pathStartLaw C).real univ + π.real univ / (↑k+1)
    have hd : ((↑(k+1) : ℝ≥0∞)).toReal = (k : ℝ)+1 := by
      rw [ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one]
    rw [hd] at hReal
    exact hReal

#print axioms calibrated_diffuse_chart_against_competitor

end InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.Transfer
open scoped Function

/-- The Borel equivalences of paired disjoint physical pieces glue
without completing either sigma algebra or choosing a measurable enumeration. -/
theorem disjoint_measurableEquiv_glue {I X Y : Type*} [Countable I]
    [MeasurableSpace X] [MeasurableSpace Y] (A : I → Set X) (B : I → Set Y)
    (mA : ∀ i, MeasurableSet (A i)) (mB : ∀ i, MeasurableSet (B i))
    (dA : Pairwise (Disjoint on A)) (dB : Pairwise (Disjoint on B))
    (e : ∀ i, A i ≃ᵐ B i) :
    ∃ E : (⋃ i, A i) ≃ᵐ (⋃ i, B i),
      (∀ i (a : A i), (E ⟨a.1,mem_iUnion.2 ⟨i,a.2⟩⟩).1 = (e i a).1) ∧
      (∀ i (b : B i), (E.symm ⟨b.1,mem_iUnion.2 ⟨i,b.2⟩⟩).1 = ((e i).symm b).1) := by
  classical
  let A' := ⋃ i, A i
  let B' := ⋃ i, B i
  let f (a : A') : B' :=
    let h := mem_iUnion.1 a.2
    let v := e h.choose ⟨a.1,h.choose_spec⟩
    ⟨v.1,mem_iUnion.2 ⟨h.choose,v.2⟩⟩
  let g (b : B') : A' :=
    let h := mem_iUnion.1 b.2
    let v := (e h.choose).symm ⟨b.1,h.choose_spec⟩
    ⟨v.1,mem_iUnion.2 ⟨h.choose,v.2⟩⟩
  have hf (i) (a : A i) :
      f ⟨a.1,mem_iUnion.2 ⟨i,a.2⟩⟩ =
        ⟨(e i a).1,mem_iUnion.2 ⟨i,(e i a).2⟩⟩ := by
    let h : ∃ j, a.1 ∈ A j := mem_iUnion.1 (mem_iUnion.2 ⟨i,a.2⟩)
    have he : h.choose = i := by
      by_contra hh
      exact disjoint_left.1 (dA hh) h.choose_spec a.2
    apply Subtype.ext
    change (e h.choose ⟨a.1,h.choose_spec⟩).1 = _
    have Eq (j) (hj : j=i) (hm : a.1∈A j) : (e j ⟨a.1,hm⟩).1 = (e i a).1 := by
      subst j
      rfl
    exact Eq _ he _
  have hg (i) (b : B i) :
      g ⟨b.1,mem_iUnion.2 ⟨i,b.2⟩⟩ =
        ⟨((e i).symm b).1,mem_iUnion.2 ⟨i,((e i).symm b).2⟩⟩ := by
    let h : ∃ j, b.1 ∈ B j := mem_iUnion.1 (mem_iUnion.2 ⟨i,b.2⟩)
    have he : h.choose = i := by
      by_contra hh
      exact disjoint_left.1 (dB hh) h.choose_spec b.2
    apply Subtype.ext
    change ((e h.choose).symm ⟨b.1,h.choose_spec⟩).1 = _
    have Eq (j) (hj : j=i) (hm : b.1∈B j) : ((e j).symm ⟨b.1,hm⟩).1 = ((e i).symm b).1 := by
      subst j
      rfl
    exact Eq _ he _
  have hl (a : A') : g (f a) = a := by
    obtain ⟨x,hx⟩ := a
    obtain ⟨i,hi⟩ := mem_iUnion.1 hx
    let z : A i := ⟨x,hi⟩
    change g (f ⟨z.1,mem_iUnion.2 ⟨i,z.2⟩⟩) = _
    rw [hf,hg,(e i).symm_apply_apply]
  have hr (b : B') : f (g b) = b := by
    obtain ⟨y,hy⟩ := b
    obtain ⟨i,hi⟩ := mem_iUnion.1 hy
    let z : B i := ⟨y,hi⟩
    change f (g ⟨z.1,mem_iUnion.2 ⟨i,z.2⟩⟩) = _
    rw [hg,hf,(e i).apply_symm_apply]
  have measGlue {A0 : I → Set X} {B0 : Set Y} (mA0 : ∀ i, MeasurableSet (A0 i))
      (u : (⋃ i, A0 i) → B0) (us : ∀ i, A0 i → B0) (mu : ∀ i, Measurable (us i))
      (hu : ∀ i (x : A0 i), u ⟨x.1,mem_iUnion.2 ⟨i,x.2⟩⟩ = us i x) :
      Measurable u := by
    intro S mS
    let E (i : I) : Set (A0 i) := us i ⁻¹' S
    have hEq : u ⁻¹' S = ⋃ i, Subtype.val ⁻¹' ((Subtype.val : A0 i → X) '' E i) := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi⟩ := mem_iUnion.1 x.2
        refine mem_iUnion.2 ⟨i,⟨⟨x.1,hi⟩,?_,rfl⟩⟩
        change us i ⟨x.1,hi⟩ ∈ S
        rwa [← hu i ⟨x.1,hi⟩]
      · intro hx
        obtain ⟨i,z,hz,he⟩ := mem_iUnion.1 hx
        have eqX : (⟨z.1,mem_iUnion.2 ⟨i,z.2⟩⟩ : (⋃ i, A0 i)) = x := Subtype.ext he
        change u x ∈ S
        rwa [← eqX,hu]
    rw [hEq]
    exact MeasurableSet.iUnion fun i =>
      ((MeasurableEmbedding.subtype_coe (mA0 i)).measurableSet_image.2 (mu i mS)).preimage
        measurable_subtype_coe
  have mf : Measurable f := measGlue mA f (fun i a => ⟨(e i a).1,mem_iUnion.2 ⟨i,(e i a).2⟩⟩)
    (fun i => (measurable_subtype_coe.comp (e i).measurable).subtype_mk) hf
  -- Measurability in the opposite direction uses the same countable image calculation.
  have mg : Measurable g := by
    intro S mS
    let E (i : I) : Set (B i) := (fun b => (⟨((e i).symm b).1,mem_iUnion.2 ⟨i,((e i).symm b).2⟩⟩ : A')) ⁻¹' S
    have mE (i) : MeasurableSet (E i) :=
      ((measurable_subtype_coe.comp (e i).symm.measurable).subtype_mk) mS
    have hEq : g ⁻¹' S = ⋃ i, Subtype.val ⁻¹' ((Subtype.val : B i → Y) '' E i) := by
      ext y
      constructor
      · intro hy
        obtain ⟨i,hi⟩ := mem_iUnion.1 y.2
        refine mem_iUnion.2 ⟨i,⟨⟨y.1,hi⟩,?_,rfl⟩⟩
        change (⟨((e i).symm ⟨y.1,hi⟩).1,mem_iUnion.2 ⟨i,((e i).symm ⟨y.1,hi⟩).2⟩⟩ : A') ∈ S
        rwa [← hg i ⟨y.1,hi⟩]
      · intro hy
        obtain ⟨i,z,hz,he⟩ := mem_iUnion.1 hy
        have eqY : (⟨z.1,mem_iUnion.2 ⟨i,z.2⟩⟩ : B') = y := Subtype.ext he
        change g y ∈ S
        rwa [← eqY,hg]
    rw [hEq]
    exact MeasurableSet.iUnion fun i =>
      ((MeasurableEmbedding.subtype_coe (mB i)).measurableSet_image.2 (mE i)).preimage
        measurable_subtype_coe
  exact ⟨⟨⟨f,g,hl,hr⟩,mf,mg⟩,fun i a => congrArg Subtype.val (hf i a),
    fun i b => congrArg Subtype.val (hg i b)⟩

#print axioms disjoint_measurableEquiv_glue

end InvariantsUniversality.Transport.Transfer

namespace InvariantsUniversality.Transport.Transfer
open scoped Function

/-- Moving a Borel base constraint through a product does not change the
independent physical tape. -/
def measurableEquiv_prod_subtype_left {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    (A : Set X) : (Prod.fst ⁻¹' A : Set (X × W)) ≃ᵐ A × W :=
  ⟨⟨(fun x => (⟨x.1.1,x.2⟩,x.1.2)),
      (fun x => ⟨(x.1.1,x.2),x.1.2⟩),fun _ => rfl,fun _ => rfl⟩,
    (measurable_fst.comp measurable_subtype_coe).subtype_mk.prodMk
      (measurable_snd.comp measurable_subtype_coe),
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd).subtype_mk⟩

/-- The literal finite restrictions to countably many disjoint chart
carriers add to the restriction to their physical union. -/
lemma Measure.restrict_disjoint_iUnion {I X : Type*} [Countable I] [MeasurableSpace X]
    (μ : Measure X) (L : I → Set X) (mL : ∀ i, MeasurableSet (L i))
    (hL : Pairwise (Disjoint on L)) :
    μ.restrict (⋃ i, L i) = Measure.sum fun i => μ.restrict (L i) := by
  ext E mE
  rw [Measure.restrict_iUnion_apply hL mL mE,Measure.sum_apply _ mE]

/-- Assemble the countable physical family into one exact supplied product
chart. No component mixing is used in the base, orbit or fair tape. -/
theorem assemble_disjoint_local_spatial_charts {G X I : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] [Countable I] (μ : Measure X) {U : Set G}
    (J : I → LocalSpatialChart G X μ U)
    (hdis : Pairwise (fun i j => Disjoint (J i).carrier (J j).carrier))
    (hfinite : ∀ i, μ (J i).carrier ≠ ∞) :
    ∃ Q : LocalSpatialChart G X μ U,
      Q.base = (⋃ i, (J i).base) ∧ Q.carrier = (⋃ i, (J i).carrier) := by
  classical
  let A (i : I) : Set X := (J i).base
  let L (i : I) : Set X := (J i).carrier
  let B : Set X := ⋃ i, A i
  let C : Set X := ⋃ i, L i
  let S (i : I) : Set (X × Stream) := Prod.fst ⁻¹' A i
  let W : Set (X × Stream) := ⋃ i, S i
  let first (i : I) (x : A i) : B := ⟨x.1,mem_iUnion.2 ⟨i,x.2⟩⟩
  let last (i : I) (y : L i) : C := ⟨y.1,mem_iUnion.2 ⟨i,y.2⟩⟩
  have mfirst (i) : Measurable (first i) := measurable_subtype_coe.subtype_mk
  have mlast (i) : Measurable (last i) := measurable_subtype_coe.subtype_mk
  have mA (i) : MeasurableSet (A i) := (J i).measurableBase
  have mL (i) : MeasurableSet (L i) := (J i).measurableCarrier
  have mB : MeasurableSet B := MeasurableSet.iUnion mA
  have mC : MeasurableSet C := MeasurableSet.iUnion mL
  have dS : Pairwise (Disjoint on S) := fun i j h => Disjoint.preimage Prod.fst <|
    (hdis h).mono (J i).baseSubsetCarrier (J j).baseSubsetCarrier
  let equivs (i : I) : S i ≃ᵐ L i :=
    (measurableEquiv_prod_subtype_left (A i)).trans (J i).equiv
  obtain ⟨E,hE,hInv⟩ := disjoint_measurableEquiv_glue S L (fun i => (mA i).preimage measurable_fst)
    mL dS hdis equivs
  let xTo (x : B × Stream) : W := ⟨(x.1.1,x.2),by
    obtain ⟨i,hi⟩ := mem_iUnion.1 x.1.2
    exact mem_iUnion.2 ⟨i,hi⟩⟩
  let xFrom (x : W) : B × Stream :=
    (⟨x.1.1,by obtain ⟨i,hi⟩ := mem_iUnion.1 x.2; exact mem_iUnion.2 ⟨i,hi⟩⟩,x.1.2)
  let P : (B × Stream) ≃ᵐ W :=
    ⟨⟨xTo,xFrom,fun _ => rfl,fun _ => rfl⟩,
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd).subtype_mk,
      (measurable_fst.comp measurable_subtype_coe).subtype_mk.prodMk
        (measurable_snd.comp measurable_subtype_coe)⟩
  let Q := P.trans E
  have hlocal (x : B × Stream) : ∃ g ∈ U, (Q x).1 = g • x.1.1 := by
    obtain ⟨i,hi⟩ := mem_iUnion.1 x.1.2
    let w : S i := ⟨(x.1.1,x.2),hi⟩
    have hh := hE i w
    change (Q x).1 = ((J i).equiv (⟨x.1.1,hi⟩,x.2)).1 at hh
    rw [hh]
    exact (J i).localOrbit _
  have backward (i) :
      Q.symm ∘ last i = (Prod.map (first i) (id : Stream → Stream)) ∘ (J i).equiv.symm := by
    funext y
    let r := (equivs i).symm y
    have hB' : (E.symm (last i y)).1 = r.1 := hInv i y
    have hq1 : ((Q.symm (last i y)).1 : X) = (r.1).1 :=
      congrArg (Prod.fst : X × Stream → X) hB'
    have hq2 : (Q.symm (last i y)).2 = (r.1).2 :=
      congrArg (Prod.snd : X × Stream → Stream) hB'
    exact Prod.ext (Subtype.ext hq1) hq2
  let m (i : I) : Measure (L i) := μ.comap Subtype.val
  let M : Measure C := μ.comap Subtype.val
  let η (i : I) := ((m i).map (J i).equiv.symm).fst
  let nu : Measure B := Measure.sum (fun i => (η i).map (first i))
  have mi (i : I) : IsFiniteMeasure (m i) := ⟨by
    rw [show m i = μ.comap Subtype.val from rfl,
      (MeasurableEmbedding.subtype_coe (mL i)).comap_apply,image_univ,Subtype.range_coe]
    exact lt_top_iff_ne_top.2 (hfinite i)⟩
  have hM : M = Measure.sum (fun i => (m i).map (last i)) := by
    apply (MeasurableEmbedding.subtype_coe mC).map_injective
    rw [Measure.map_sum measurable_subtype_coe.aemeasurable,
      show M.map (Subtype.val : C → X) = μ.restrict C from map_comap_subtype_coe mC μ,
      show μ.restrict C = Measure.sum (fun i => μ.restrict (L i)) from
        Measure.restrict_disjoint_iUnion μ L mL hdis]
    congr 1
    funext i
    rw [Measure.map_map measurable_subtype_coe (mlast i)]
    change μ.restrict (L i) = (m i).map (Subtype.val : L i → X)
    exact (map_comap_subtype_coe (mL i) μ).symm
  have hk : M.map Q.symm = nu.prod (fair ℕ) := by
    rw [hM,Measure.map_sum Q.symm.measurable.aemeasurable]
    change _ = (Measure.sum (fun i => (η i).map (first i))).prod (fair ℕ)
    rw [Measure.prod_sum_left]
    congr 1
    funext i
    let h : IsFiniteMeasure (m i) := mi i
    have mprod : Measurable (Prod.map (first i) (id : Stream → Stream)) :=
      ((mfirst i).comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_map Q.symm.measurable (mlast i),backward,
      ← Measure.map_map mprod (J i).equiv.symm.measurable,
      show (m i).map (J i).equiv.symm = (η i).prod (fair ℕ) from (J i).independentFair,
      ← Measure.map_prod_map _ _ (mfirst i) measurable_id,Measure.map_id]
  have hs : (M.map Q.symm).fst = nu := by
    rw [hk]
    change (nu.prod (fair ℕ)).map Prod.fst = nu
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  let Z : LocalSpatialChart G X μ U :=
    ⟨B,C,mB,mC,iUnion_mono (fun i => (J i).baseSubsetCarrier),Q,hlocal,hk.trans
      (congrArg (fun a : Measure B => a.prod (fair ℕ)) hs.symm)⟩
  exact ⟨Z,rfl,rfl⟩

#print axioms assemble_disjoint_local_spatial_charts

end InvariantsUniversality.Transport.Transfer

open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace InvariantsUniversality.Transport.Transfer

theorem calibrated_diffuse_invariant_against_competitor {G X K : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [Finite K] [Nonempty K]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [MulAction G X] (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {N : Set X} (mN : MeasurableSet N)
    (hN : ∀ x ∈ N, ¬ IsOpen (MulAction.stabilizer G x : Set G))
    (hNμ : ∀ᵐ x ∂μ, x ∈ N)
    {A : Set X} (mA : MeasurableSet A) {T : X → X} (mT : Measurable T)
    {color : X → ℕ} (mc : Measurable color) (V : ℕ → ℕ → Set G) (oV : ∀ i j, IsOpen (V i j))
    (E : K → Set (X × X)) (mE : ∀ e, MeasurableSet (E e))
    (hE : ∀ e, Equivalence (fun x y => (x,y) ∈ E e))
    (Family : ℕ → ℕ → Set (Set K)) (hUp : ∀ i j, IsUpperSet (Family i j))
    (oldOK : ∀ x ∈ A, (x,T x) ∈ calibratedOrbitEdge color V E Family)
    (hT : (partialGraphLaw μ A T).snd ≤ ν)
    (σ : Measure (X × X)) [IsFiniteMeasure σ] (hσX : σ.fst ≤ μ) (hσY : σ.snd ≤ ν)
    (hσ : ∀ᵐ z ∂σ, z ∈ calibratedOrbitEdge color V E Family) (k : ℕ) :
    ∃ (A' : Set X) (V' : X → X), MeasurableSet A' ∧ Measurable V' ∧ A ⊆ A' ∧
      (∀ x ∈ A', (x,V' x) ∈ calibratedOrbitEdge color V E Family) ∧
      (partialGraphLaw μ A' V').snd ≤ ν ∧
      (partialGraphLaw μ A T).real univ ≤ (partialGraphLaw μ A' V').real univ ∧
      σ.real univ ≤ (partialGraphLaw μ A' V').real univ + (partialGraphLaw μ A T).real univ / (k+1) ∧
      ((partialGraphLaw μ A' V').toSignedMeasure -
        (partialGraphLaw μ A T).toSignedMeasure).totalVariation.real univ ≤
          (2*(k : ℝ)+1) * ((partialGraphLaw μ A' V').real univ -
            (partialGraphLaw μ A T).real univ) := by
  classical
  by_cases zero : μ univ = 0
  · have hσ0 : σ univ = 0 := by
      apply le_antisymm _ bot_le
      calc
        σ univ = σ.fst univ := by simp [Measure.fst,Measure.map_apply measurable_fst]
        _ ≤ μ univ := hσX _
        _ = 0 := zero
    refine ⟨A,T,mA,mT,Subset.rfl,oldOK,hT,le_rfl,?_,?_⟩
    · simp only [Measure.real, hσ0, ENNReal.toReal_zero]
      exact add_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg (by positivity))
    · simp [SignedMeasure.totalVariation_zero,Measure.real]
  have hpos : 0 < μ univ := bot_lt_iff_ne_bot.mpr zero
  obtain ⟨F,hF,hsub,hd,hFull⟩ := borel_action_spatial_charts_finite_invariant mAct μ hμ
    mN hN isOpen_univ (mem_univ (1 : G))
  let _c : Countable F := hF.to_subtype
  obtain ⟨Q,_,hQ⟩ := assemble_disjoint_local_spatial_charts μ (fun j : F => j.val)
    (fun i j h => hd i.property j.property (fun e => h (Subtype.ext e)))
    (fun j => (hsub _ j.property).2.2)
  have hBoth : (⋃ j : F, j.val.carrier) = (⋃ j ∈ F, j.carrier) := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j.val,j.property,hj⟩
    · rintro ⟨j,hj,hx⟩
      exact ⟨⟨j,hj⟩,hx⟩
  have hConull : ∀ᵐ x ∂μ, x ∈ Q.carrier := by
    have aeH : ∀ᵐ x ∂μ, x ∉ N \ (⋃ j ∈ F, j.carrier) := by
      exact ae_iff.2 (show μ {x | ¬ x ∉ (N \ ⋃ j ∈ F, j.carrier)} = 0 by
        rw [show {x | ¬ x ∉ (N \ ⋃ j ∈ F, j.carrier)} = (N \ ⋃ j ∈ F, j.carrier) by
          ext x
          simp only [mem_ofPred_eq,not_not]]
        exact hFull)
    filter_upwards [hNμ,aeH] with x hx hxc
    rw [hQ,hBoth]
    by_contra h
    exact hxc ⟨hx,h⟩
  have hNon : Q.carrier.Nonempty := by
    by_contra h
    have he : Q.carrier = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hh := hConull
    rw [he,ae_iff] at hh
    exact (ne_of_gt hpos) (by simpa using hh)
  obtain ⟨y,hy⟩ := hNon
  obtain ⟨w,_⟩ := Q.equiv.surjective ⟨y,hy⟩
  let _nb : Nonempty Q.base := ⟨w.1⟩
  let _std : StandardBorelSpace Q.base := Q.measurableBase.standardBorel
  obtain ⟨η,hη,J,hJ⟩ := local_spatial_chart_as_transferIso μ Q hConull
  let _fin : IsFiniteMeasure η := hη
  have hRef (z : Q.base × Stream) : ∃ g : G, g • z.1.val = J.toFun z := by
    obtain ⟨g,_,hg⟩ := Q.localOrbit z
    exact ⟨g,(hJ z).trans hg |>.symm⟩
  exact calibrated_diffuse_chart_against_competitor mAct μ ν η J measurable_subtype_coe hRef
    mA mT mc V oV E mE hE Family hUp oldOK hT σ hσX hσY hσ k

#print axioms calibrated_diffuse_invariant_against_competitor

end InvariantsUniversality.Transport.Transfer

open Set

namespace InvariantsUniversality.Transport.Transfer

/-- The full cutoff fraction follows from the additive physical loss;
if the old mass already suffices, the actual old map is kept. -/
theorem sharp_fraction_from_additive_loss {P : Type*} (f : P → ℝ) (q : P → Prop)
    (p : P) (hp : q p) (S : Set ℝ) (v : ℝ) (hV : IsLUB S v) (k : ℕ)
    (hImprove : ∀ w ∈ S, ∃ p', q p' ∧ f p ≤ f p' ∧ w ≤ f p' + f p / (↑k+1)) :
    ∃ p', q p' ∧ max (f p) (((k : ℝ)+1)/((k : ℝ)+2)*v) ≤ f p' := by
  let a : ℝ := (k : ℝ)+1
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : 0 < a+1 := by positivity
  have hden : (k : ℝ)+2 = a+1 := by dsimp [a]; ring
  rw [hden]
  change ∃ p', q p' ∧ max (f p) (a/(a+1)*v) ≤ f p'
  by_cases h : a/(a+1)*v ≤ f p
  · exact ⟨p,hp,max_le le_rfl h⟩
  have hcut : a/(a+1)*v + f p/a < v := by
    have hlt : f p < a/(a+1)*v := lt_of_not_ge h
    have hdiv := div_lt_div_of_pos_right hlt ha
    have he : (a/(a+1)*v)/a + a/(a+1)*v = v := by
      field_simp [ne_of_gt ha,ne_of_gt ha1]
      ring
    linarith
  have hex : ∃ w ∈ S, a/(a+1)*v + f p/a < w := by
    by_contra! h'
    exact (not_le_of_gt hcut) (hV.2 h')
  obtain ⟨w,hw,ht⟩ := hex
  obtain ⟨p',hq,hm,hLoss⟩ := hImprove w hw
  change w ≤ f p' + f p/a at hLoss
  exact ⟨p',hq,max_le hm (by linarith)⟩

#print axioms sharp_fraction_from_additive_loss

end InvariantsUniversality.Transport.Transfer

open Set MeasureTheory Filter

namespace InvariantsUniversality.Transport.Transfer

variable {S : Type*} [MeasurableSpace S]

noncomputable def lawVariation (a b : Measure S) [IsFiniteMeasure a] [IsFiniteMeasure b] : ℝ :=
  (a.toSignedMeasure-b.toSignedMeasure).totalVariation.real univ

theorem lawVariation_congr {a b c d : Measure S}
    [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] [IsFiniteMeasure d]
    (h : a = c) (h' : b = d) : lawVariation a b = lawVariation c d := by
  subst c
  subst d
  rfl

theorem lawVariation_eq_sub (a b : Measure S) [IsFiniteMeasure a] [IsFiniteMeasure b] :
    lawVariation a b = (a-b).real univ + (b-a).real univ := by
  unfold lawVariation
  rw [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub]
  rw [Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart,measureReal_add_apply]

theorem lawVariation_add_bound (a b c d : Measure S)
    [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] [IsFiniteMeasure d] :
    lawVariation (a+b) (c+d) ≤ lawVariation a c + lawVariation b d := by
  have subadd (x y z w : Measure S)
      [IsFiniteMeasure x] [IsFiniteMeasure y] [IsFiniteMeasure z] [IsFiniteMeasure w] :
      (x+y)-(z+w) ≤ (x-z)+(y-w) := by
    apply Measure.sub_le_of_le_add
    have hx : x ≤ x-z+z := (Measure.sub_le_iff_le_add).1 le_rfl
    have hy : y ≤ y-w+w := (Measure.sub_le_iff_le_add).1 le_rfl
    exact (add_le_add hx hy).trans_eq (by ac_rfl)
  have hc₁ : ((a+b)-(c+d)).real univ ≤ ((a-c)+(b-d)).real univ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (subadd a b c d univ)
  have hc₂ : ((c+d)-(a+b)).real univ ≤ ((c-a)+(d-b)).real univ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (subadd c d a b univ)
  rw [measureReal_add_apply] at hc₁ hc₂
  rw [lawVariation_eq_sub,lawVariation_eq_sub,lawVariation_eq_sub]
  linarith

#print axioms lawVariation_add_bound

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped ENNReal 

namespace InvariantsUniversality.Transport.Transfer

def mapBudgetMasses {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (R : Set (X × Y)) : Set ℝ :=
  {m | ∃ (A : Set X) (T : X → Y), MeasurableSet A ∧ Measurable T ∧
    (∀ x ∈ A, (x,T x) ∈ R) ∧ (partialGraphLaw μ A T).snd ≤ ν ∧
    (partialGraphLaw μ A T).real univ = m}

theorem mapBudgetMasses_has_lub {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Nonempty Y] (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) (R : Set (X × Y)) :
    ∃ v, IsLUB (mapBudgetMasses μ ν R) v := by
  let y₀ := Classical.choice ‹Nonempty Y›
  have hn : (mapBudgetMasses μ ν R).Nonempty := by
    refine ⟨0,∅,fun _ => y₀,MeasurableSet.empty,measurable_const,by simp,?_,?_⟩
    · simpa [partialGraphLaw,Measure.snd] using (Measure.zero_le ν)
    · rw [Measure.real,partialGraphLaw_mass _ _ measurable_const,measure_empty,ENNReal.toReal_zero]
  have hb : BddAbove (mapBudgetMasses μ ν R) := by
    refine ⟨μ.real univ,?_⟩
    rintro s ⟨A,T,_,mt,_,_,rfl⟩
    exact ENNReal.toReal_mono (measure_ne_top μ _) ((partialGraphLaw_mass μ A mt).trans_le
      (measure_mono (subset_univ _)))
  exact ⟨_,isLUB_csSup hn hb⟩

/-- Actual deterministic gain on the diffuse portion, with the genuine
deterministic benchmark and no fixed source/target isomorphism premise. -/
theorem calibrated_diffuse_invariant_frontier {G X K : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [Finite K] [Nonempty K]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MulAction G X]
    (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {N : Set X} (mN : MeasurableSet N)
    (hN : ∀ x ∈ N, ¬ IsOpen (MulAction.stabilizer G x : Set G))
    (hNμ : ∀ᵐ x ∂μ, x ∈ N)
    {A : Set X} (mA : MeasurableSet A) {T : X → X} (mT : Measurable T)
    {color : X → ℕ} (mc : Measurable color) (V : ℕ → ℕ → Set G) (oV : ∀ i j, IsOpen (V i j))
    (E : K → Set (X × X)) (mE : ∀ e, MeasurableSet (E e))
    (hE : ∀ e, Equivalence (fun x y => (x,y) ∈ E e))
    (Family : ℕ → ℕ → Set (Set K)) (hUp : ∀ i j, IsUpperSet (Family i j))
    (oldOK : ∀ x ∈ A, (x,T x) ∈ calibratedOrbitEdge color V E Family)
    (hT : (partialGraphLaw μ A T).snd ≤ ν)
    (k : ℕ) (v : ℝ) (hV : IsLUB (mapBudgetMasses μ ν (calibratedOrbitEdge color V E Family)) v) :
    ∃ (A' : Set X) (V' : X → X), MeasurableSet A' ∧ Measurable V' ∧ A ⊆ A' ∧
      (∀ x ∈ A', (x,V' x) ∈ calibratedOrbitEdge color V E Family) ∧
      (partialGraphLaw μ A' V').snd ≤ ν ∧
      max ((partialGraphLaw μ A T).real univ) (((k : ℝ)+1)/((k : ℝ)+2)*v) ≤
        (partialGraphLaw μ A' V').real univ ∧
      lawVariation (partialGraphLaw μ A' V') (partialGraphLaw μ A T) ≤
        (2*(k : ℝ)+1) * ((partialGraphLaw μ A' V').real univ - (partialGraphLaw μ A T).real univ) := by
  let R := calibratedOrbitEdge color V E Family
  let f (p : Set X × (X → X)) := (partialGraphLaw μ p.1 p.2).real univ
  let q (p : Set X × (X → X)) := MeasurableSet p.1 ∧ Measurable p.2 ∧ A ⊆ p.1 ∧
    (∀ x ∈ p.1, (x,p.2 x) ∈ R) ∧ (partialGraphLaw μ p.1 p.2).snd ≤ ν ∧
    lawVariation (partialGraphLaw μ p.1 p.2) (partialGraphLaw μ A T) ≤
      (2*(k : ℝ)+1) * (f p - f (A,T))
  have hq : q (A,T) := by
    refine ⟨mA,mT,Subset.rfl,oldOK,hT,?_⟩
    simp [lawVariation,f,SignedMeasure.totalVariation_zero,Measure.real]
  have hImprove (w : ℝ) (hw : w ∈ mapBudgetMasses μ ν R) :
      ∃ p', q p' ∧ f (A,T) ≤ f p' ∧ w ≤ f p' + f (A,T)/(↑k+1) := by
    obtain ⟨B,U,mB,mU,hOK,hCap,hw⟩ := hw
    let σ := partialGraphLaw μ B U
    have hσX : σ.fst ≤ μ := (partialGraphLaw_source μ B mU).trans_le Measure.restrict_le_self
    have hGraph : MeasurableEmbedding (fun x : X => (x,U x)) :=
      (measurable_id.prodMk mU).measurableEmbedding (fun _ _ h => congrArg Prod.fst h)
    have hσ : ∀ᵐ z ∂σ, z ∈ R :=
      (hGraph.ae_map_iff).2 ((ae_restrict_mem mB).mono hOK)
    obtain ⟨B',U',mB',mU',hSub,hOut,hT',hGain,hCompare,hCost⟩ :=
      calibrated_diffuse_invariant_against_competitor mAct μ ν hμ mN hN hNμ mA mT mc V oV
        E mE hE Family hUp oldOK hT σ hσX hCap hσ k
    exact ⟨(B',U'),⟨mB',mU',hSub,hOut,hT',hCost⟩,hGain,hw ▸ hCompare⟩
  obtain ⟨p,hp,hG⟩ := sharp_fraction_from_additive_loss f q (A,T) hq _ v hV k hImprove
  exact ⟨p.1,p.2,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1,hG,hp.2.2.2.2.2⟩

#print axioms mapBudgetMasses_has_lub
#print axioms calibrated_diffuse_invariant_frontier

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem partialGraph_restrict_source (μ : Measure X) {A D : Set X}
    (mA : MeasurableSet A) (T : X → Y) :
    partialGraphLaw (μ.restrict D) A T = partialGraphLaw μ (A ∩ D) T := by
  unfold partialGraphLaw
  rw [Measure.restrict_restrict mA]

theorem partialGraph_split_source (μ : Measure X) {A D : Set X}
    (mA : MeasurableSet A) (mD : MeasurableSet D) {T : X → Y} (mT : Measurable T) :
    partialGraphLaw μ A T =
      partialGraphLaw (μ.restrict D) (A ∩ D) T +
      partialGraphLaw (μ.restrict Dᶜ) (A ∩ Dᶜ) T := by
  rw [partialGraph_restrict_source μ (mA.inter mD),
    partialGraph_restrict_source μ (mA.inter mD.compl)]
  simp only [inter_assoc, inter_self]
  have h₁ : Disjoint (A ∩ D) (A ∩ Dᶜ) :=
    disjoint_compl_right.mono inter_subset_right inter_subset_right
  have h₂ : (A ∩ D) ∪ (A ∩ Dᶜ) = A := by
    rw [← inter_union_distrib_left,union_compl_self,inter_univ]
  rw [← partialGraphLaw_union μ h₁ (mA.inter mD.compl) mT,h₂]

/-- Paste both deterministic components with actual physical domains,
target measure, graph laws, and a single variation cap. -/
theorem partialGraph_paste_frontier
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    {A B C D : Set X} (mA : MeasurableSet A) (mB : MeasurableSet B) (mC : MeasurableSet C)
    (mD : MeasurableSet D) {F : Set Y} (mF : MeasurableSet F)
    {T U V : X → Y} (mT : Measurable T) (mU : Measurable U) (mV : Measurable V)
    (R : Set (X × Y))
    (hB : ∀ x ∈ B, (x,U x) ∈ R) (hC : ∀ x ∈ C, (x,V x) ∈ R)
    (dB : ∀ᵐ x ∂μ.restrict D, x ∈ A ∩ D → x ∈ B)
    (dC : ∀ᵐ x ∂μ.restrict Dᶜ, x ∈ A ∩ Dᶜ → x ∈ C)
    (capB : (partialGraphLaw (μ.restrict D) B U).snd ≤ ν.restrict F)
    (capC : (partialGraphLaw (μ.restrict Dᶜ) C V).snd ≤ ν.restrict Fᶜ)
    (L : ℝ)
    (costB : lawVariation (partialGraphLaw (μ.restrict D) B U) (partialGraphLaw (μ.restrict D) (A ∩ D) T) ≤
      L * ((partialGraphLaw (μ.restrict D) B U).real univ -
        (partialGraphLaw (μ.restrict D) (A ∩ D) T).real univ))
    (costC : lawVariation (partialGraphLaw (μ.restrict Dᶜ) C V) (partialGraphLaw (μ.restrict Dᶜ) (A ∩ Dᶜ) T) ≤
      L * ((partialGraphLaw (μ.restrict Dᶜ) C V).real univ -
        (partialGraphLaw (μ.restrict Dᶜ) (A ∩ Dᶜ) T).real univ)) :
    ∃ (A' : Set X) (T' : X → Y), MeasurableSet A' ∧ Measurable T' ∧
      (∀ᵐ x ∂μ, x ∈ A → x ∈ A') ∧
      (∀ x ∈ A', (x,T' x) ∈ R) ∧ (partialGraphLaw μ A' T').snd ≤ ν ∧
      partialGraphLaw μ A' T' = partialGraphLaw (μ.restrict D) B U + partialGraphLaw (μ.restrict Dᶜ) C V ∧
      lawVariation (partialGraphLaw μ A' T') (partialGraphLaw μ A T) ≤
        L * ((partialGraphLaw μ A' T').real univ - (partialGraphLaw μ A T).real univ) := by
  classical
  let A' := (B ∩ D) ∪ (C ∩ Dᶜ)
  let T' (x : X) := if x ∈ D then U x else V x
  have mT' : Measurable T' := mU.ite mD mV
  have h₁ : Disjoint (B ∩ D) (C ∩ Dᶜ) :=
    disjoint_compl_right.mono inter_subset_right inter_subset_right
  have hEq : partialGraphLaw μ A' T' =
      partialGraphLaw (μ.restrict D) B U + partialGraphLaw (μ.restrict Dᶜ) C V := by
    rw [partialGraphLaw_union μ h₁ (mC.inter mD.compl) mT',
      partialGraph_restrict_source μ mB,partialGraph_restrict_source μ mC]
    congr 1
    · exact partialGraphLaw_congr μ (mB.inter mD) (fun x hx => by simp [T',hx.2])
    · exact partialGraphLaw_congr μ (mC.inter mD.compl) (fun x hx => by simp [T', (show x ∉ D from hx.2)])
  refine ⟨A',T',(mB.inter mD).union (mC.inter mD.compl),mT',?_,?_,?_,hEq,?_⟩
  · have eB : ∀ᵐ x ∂μ, x ∈ D → x ∈ A ∩ D → x ∈ B := (ae_restrict_iff' mD).1 dB
    have eC : ∀ᵐ x ∂μ, x ∈ Dᶜ → x ∈ A ∩ Dᶜ → x ∈ C := (ae_restrict_iff' mD.compl).1 dC
    filter_upwards [eB,eC] with x hx hy h
    by_cases hD : x ∈ D
    · exact Or.inl ⟨hx hD ⟨h,hD⟩,hD⟩
    · exact Or.inr ⟨hy hD ⟨h,hD⟩,hD⟩
  · rintro x (h|h)
    · simpa [T',h.2] using hB x h.1
    · simpa [T', (show x ∉ D from h.2)] using hC x h.1
  · rw [hEq,Measure.snd,Measure.map_add _ _ measurable_snd]
    exact (add_le_add capB capC).trans_eq (Measure.restrict_add_restrict_compl mF)
  · have hOld := partialGraph_split_source μ mA mD mT
    rw [lawVariation_congr hEq hOld, hEq, hOld]
    apply (lawVariation_add_bound _ _ _ _).trans
    rw [measureReal_add_apply,measureReal_add_apply]
    calc
      _ ≤ _ := add_le_add costB costC
      _ = _ := by ring

#print axioms partialGraph_paste_frontier

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory

namespace InvariantsUniversality.Transport.Transfer

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem partialGraph_restrict_target (μ : Measure X) {A D : Set X}
    (mA : MeasurableSet A) (mD : MeasurableSet D) {F : Set Y} (mF : MeasurableSet F)
    {T : X → Y} (mT : Measurable T)
    (h : ∀ x ∈ A, x ∈ D ↔ T x ∈ F) :
    (partialGraphLaw (μ.restrict D) (A ∩ D) T).snd =
      ((partialGraphLaw μ A T).snd).restrict F := by
  rw [partialGraph_restrict_source μ (mA.inter mD), inter_assoc,inter_self,
    partialGraphLaw_target _ _ mT,partialGraphLaw_target _ _ mT]
  ext S mS
  rw [Measure.map_apply mT mS,Measure.restrict_apply (mT mS), Measure.restrict_apply mS,
    Measure.map_apply mT (mS.inter mF),Measure.restrict_apply (mT (mS.inter mF))]
  apply congrArg μ
  ext x
  constructor
  · rintro ⟨hx,hA,hD⟩
    exact ⟨⟨hx,(h x hA).1 hD⟩,hA⟩
  · rintro ⟨⟨hx,hF⟩,hA⟩
    exact ⟨hx,hA,(h x hA).2 hF⟩

theorem measurePreserving_restrict_invariant {μ : Measure X} {f : X → X}
    (h : MeasurePreserving f μ μ) {D : Set X} (mD : MeasurableSet D)
    (hD : ∀ x, f x ∈ D ↔ x ∈ D) :
    MeasurePreserving f (μ.restrict D) (μ.restrict D) := by
  have hPre : f ⁻¹' D = D := Set.ext hD
  simpa only [hPre] using h.restrict_preimage mD

#print axioms partialGraph_restrict_target
#print axioms measurePreserving_restrict_invariant

end InvariantsUniversality.Transport.Transfer


/-! Physical deterministic-slot components for Invariants and Universality, Theorem 14.3.2. This file does not claim either the whole fair-sweep theorem or the diffuse case. -/


open Set MeasureTheory Filter
open scoped ENNReal BigOperators

namespace InvariantsUniversality.Transport.Frontier

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The Borel value at the first stabilized stage, including a specified
fallback on the exceptional set. No measurable inverse of a partner
assignment or arbitrary Skolemization across x is assumed. -/
theorem exists_measurable_stable_sweep_limit
    (μ : Measure X) (f : ℕ → X → Y) (hf : ∀ n, Measurable (f n))
    (fallback : Y)
    (hstep : ∀ n, MeasurableSet {x | f (n+1) x ≠ f n x})
    (hsum : (∑' n, μ {x | f (n+1) x ≠ f n x}) ≠ ∞) :
    ∃ g : X → Y, Measurable g ∧
      (∀ x n, (∀ m ≥ n, f (m+1) x = f m x) → g x = f n x) ∧
      (∀ x, (¬∃ n, ∀ m ≥ n, f (m+1) x = f m x) → g x = fallback) ∧
      ∀ᵐ x ∂μ, ∀ᶠ n in atTop, f n x = g x := by
  classical
  let A (n : ℕ) : Set X := {x | ∀ m ≥ n, f (m+1) x = f m x}
  have hAm (n : ℕ) : MeasurableSet (A n) := by
    have he : A n = ⋂ m : ℕ, if m ≥ n then {x | f (m+1) x ≠ f m x}ᶜ else univ := by
      ext x
      constructor
      · intro h
        refine mem_iInter.mpr fun m => ?_
        by_cases hm : m ≥ n
        · rw [ite_eq_left hm]
          exact fun hne => hne (h m hm)
        · simp [hm]
      · intro h m hm
        simpa [hm] using mem_iInter.mp h m
    rw [he]
    exact MeasurableSet.iInter fun m => by
      by_cases hm : m ≥ n <;> simp [hm,(hstep m).compl]
  let E (n : ℕ) := A n \ ⋃ j : Fin n, A j.val
  let Good := ⋃ n, A n
  have hGood : MeasurableSet Good := MeasurableSet.iUnion hAm
  have hE (n : ℕ) : MeasurableSet (E n) := (hAm n).diff (MeasurableSet.iUnion fun j => hAm j.val)
  let h (x : X) := ∃ n, x ∈ A n
  let g (x : X) : Y := if hx : h x then f (Nat.find hx) x else fallback
  have halways (x : X) (n : ℕ) (hx : x ∈ A n) (m : ℕ) (hm : n ≤ m) : f m x = f n x := by
    exact Nat.le_induction rfl (fun p hp e => (hx p hp).trans e) m hm
  have hfirst (x : X) (hx : h x) : x ∈ E (Nat.find hx) := by
    refine ⟨Nat.find_spec hx,?_⟩
    intro he
    obtain ⟨j,hj⟩ := mem_iUnion.mp he
    exact not_le_of_gt j.isLt (Nat.find_min' hx hj)
  have hunique (x : X) (n : ℕ) (hn : x ∈ E n) :
      Nat.find (show h x from ⟨n,hn.1⟩) = n := by
    let hh : h x := ⟨n,hn.1⟩
    apply le_antisymm (Nat.find_min' hh hn.1)
    by_contra! ht
    exact hn.2 (mem_iUnion.mpr ⟨⟨Nat.find hh,ht⟩,Nat.find_spec hh⟩)
  have hg (U : Set Y) (hU : MeasurableSet U) : MeasurableSet (g ⁻¹' U) := by
    have he :
        g ⁻¹' U = (⋃ n : ℕ, E n ∩ (f n ⁻¹' U)) ∪ (if fallback ∈ U then Goodᶜ else ∅) := by
      ext x
      by_cases hx : h x
      · have hxG : x ∈ Good := mem_iUnion.mpr hx
        constructor
        · intro hgx
          apply Or.inl
          refine mem_iUnion.mpr ⟨Nat.find hx,hfirst x hx,?_⟩
          simpa only [g,dite_eq_left hx,mem_preimage] using hgx
        · rintro (he | he)
          · obtain ⟨n,hn,hnU⟩ := mem_iUnion.mp he
            have hfind : Nat.find hx = n := hunique x n hn
            simpa only [g,dite_eq_left hx,hfind,mem_preimage] using hnU
          · by_cases hb : fallback ∈ U
            · exact (show x ∉ Good by simpa only [ite_eq_left hb,mem_compl_iff] using he) hxG |>.elim
            · simp [hb] at he
      · have hxG : x ∉ Good := fun hg => hx (mem_iUnion.mp hg)
        simp only [g,dite_eq_right hx,mem_preimage,mem_union,mem_iUnion,mem_inter_iff]
        constructor
        · intro hb
          exact Or.inr (by simpa [hb] using hxG)
        · rintro (⟨n,hn,_⟩ | hb)
          · exact (hx ⟨n,hn.1⟩).elim
          · by_contra! h'
            simp [h'] at hb
    rw [he]
    exact (MeasurableSet.iUnion fun n => (hE n).inter (hf n hU)).union
      (by split <;> simp [hGood.compl])
  have hknown (x : X) (n : ℕ) (hx : x ∈ A n) : g x = f n x := by
    have hh : h x := ⟨n,hx⟩
    change (if hx : h x then f (Nat.find hx) x else fallback) = _
    rw [dite_eq_left hh]
    exact (halways x (Nat.find hh) (Nat.find_spec hh) n (Nat.find_min' hh hx)).symm
  refine ⟨g,hg,hknown, fun x hx => ?_,?_⟩
  · exact dite_eq_right hx
  · filter_upwards [ae_eventually_notMem (μ := μ) hsum] with x hx
    obtain ⟨n,hn⟩ := eventually_atTop.mp hx
    have hn' : x ∈ A n := fun m hm => (not_not.mp (hn m hm))
    exact eventually_atTop.mpr ⟨n,fun m hm => (halways x n hn' m hm).trans (hknown x n hn').symm⟩

omit [MeasurableSpace Y] in
/-- Every stage may have a different null exception; no extra
selection hypothesis is needed to retain the path legality or domain
condition at the limit. -/
theorem stable_sweep_retains_pointwise_tests
    (μ : Measure X) (f : ℕ → X → Y) (g : X → Y) (P : X → Y → Prop)
    (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, f n x = g x)
    (hP : ∀ n, ∀ᵐ x ∂μ, P x (f n x)) :
    ∀ᵐ x ∂μ, P x (g x) := by
  filter_upwards [h,ae_all_iff.mpr hP] with x hx hp
  obtain ⟨n,hn⟩ := eventually_atTop.mp hx
  exact (hn n le_rfl) ▸ hp n

/-- Target caps on any measurable output test survive stabilization.
In particular, taking just tests disjoint from the unused/cemetery
label gives the actual subprobability target cap for partial maps. -/
theorem stable_sweep_preserves_test_cap
    (μ : Measure X) (f : ℕ → X → Y) (g : X → Y)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, f n x = g x)
    (U : Set Y) (hU : MeasurableSet U) (b : ℝ≥0∞)
    (hb : ∀ n, μ (f n ⁻¹' U) ≤ b) : μ (g ⁻¹' U) ≤ b := by
  let A (n : ℕ) := (g ⁻¹' U) ∩ ⋂ m : ℕ, if m ≥ n then f m ⁻¹' U else univ
  have hAm (n : ℕ) : MeasurableSet (A n) := (hg hU).inter (MeasurableSet.iInter fun m => by
    by_cases hm : m ≥ n
    · simpa only [ite_eq_left hm] using hf m hU
    · simp only [ite_eq_right hm]; exact MeasurableSet.univ)
  have hmono : Monotone A := by
    intro n m hnm x hx
    refine ⟨hx.1,mem_iInter.mpr fun j => ?_⟩
    by_cases hj : j ≥ m
    · have h : j ≥ n := hnm.trans hj
      simpa only [ite_eq_left hj,ite_eq_left h] using mem_iInter.mp hx.2 j
    · simp [hj]
  have he : (⋃ n, A n) =ᵐ[μ] g ⁻¹' U := by
    filter_upwards [h] with x hx
    rw [eq_iff_iff]
    constructor
    · intro hx'
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx'
      exact hn.1
    · intro hx'
      obtain ⟨n,hn⟩ := eventually_atTop.mp hx
      refine mem_iUnion.mpr ⟨n,hx',mem_iInter.mpr fun j => ?_⟩
      by_cases hj : j ≥ n
      · simpa only [ite_eq_left hj,mem_preimage,hn j hj] using hx'
      · simp [hj]
  rw [← measure_congr he,hmono.measure_iUnion]
  apply iSup_le
  intro n
  apply le_trans (measure_mono (fun x hx => ?_)) (hb n)
  simpa only [ite_eq_left (le_refl n)] using mem_iInter.mp hx.2 n


/-- A finite total gain budget pays the entire sequence of changed
status/partner regions. It is the precise (2k+2)-times-gain hypothesis
used after one sweep of an augmenting path type. -/
theorem sum_changed_regions_le_gain
    (μ : Measure X) [IsFiniteMeasure μ] (C : ℕ → Set X)
    (m : ℕ → ℝ) (v A : ℝ) (hv : ∀ n, m n ≤ v) (hA : 0 ≤ A)
    (hC : ∀ n, μ.real (C n) ≤ A * (m (n+1)-m n)) :
    (∑' n, μ (C n)) ≤ ENNReal.ofReal (A*(v-m 0)) := by
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  have hfin : (∑ i ∈ Finset.range n, μ (C i)) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top _ _
  apply (ENNReal.le_ofReal_iff_toReal_le hfin (mul_nonneg hA (sub_nonneg.mpr (hv 0)))).mpr
  rw [ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  change (∑ i ∈ Finset.range n, μ.real (C i)) ≤ A*(v-m 0)
  have he (n : ℕ) : (∑ i ∈ Finset.range n, A*(m (i+1)-m i)) = A*(m n-m 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      ring
  calc
    _ ≤ ∑ i ∈ Finset.range n, A*(m (i+1)-m i) := Finset.sum_le_sum fun i _ => hC i
    _ = A*(m n-m 0) := he n
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right (hv n) _) hA

/-- The complete one-side stopping and stabilization step of the
countable-slot proof. The exact total gain pricing produces a Borel
limit obeying all stagewise pointwise tests and target caps. -/
theorem stable_sweep_from_bounded_gain
    (μ : Measure X) [IsFiniteMeasure μ] (f : ℕ → X → Y)
    (hf : ∀ n, Measurable (f n)) (fallback : Y)
    (hstep : ∀ n, MeasurableSet {x | f (n+1) x ≠ f n x})
    (m : ℕ → ℝ) (v A : ℝ) (hv : ∀ n, m n ≤ v) (hA : 0 ≤ A)
    (hprice : ∀ n, μ.real {x | f (n+1) x ≠ f n x} ≤ A*(m (n+1)-m n)) :
    ∃ g : X → Y, Measurable g ∧
      (∀ᵐ x ∂μ, ∀ᶠ n in atTop, f n x = g x) ∧
      (∀ P : X → Y → Prop, (∀ n, ∀ᵐ x ∂μ, P x (f n x)) → ∀ᵐ x ∂μ, P x (g x)) ∧
      (∀ (U : Set Y), MeasurableSet U → ∀ b, (∀ n, μ (f n ⁻¹' U) ≤ b) → μ (g ⁻¹' U) ≤ b) := by
  have h := sum_changed_regions_le_gain μ (fun n => {x | f (n+1) x ≠ f n x}) m v A hv hA hprice
  obtain ⟨g,hg,_,_,hgS⟩ := exists_measurable_stable_sweep_limit μ f hf fallback hstep
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  exact ⟨g,hg,hgS,fun P hP => stable_sweep_retains_pointwise_tests μ f g P hgS hP,
    fun U hU b hb => stable_sweep_preserves_test_cap μ f g hf hg hgS U hU b hb⟩


/-- The points whose successive partner values eventually no longer change. -/
def slotStable {A B : Type*} (f : ℕ → A → B) : Set A :=
  {x | ∃ n, ∀ m ≥ n, f (m+1) x = f m x}

omit [MeasurableSpace Y] in
theorem measurableSet_slotStable (f : ℕ → X → Y)
    (hm : ∀ n, MeasurableSet {x | f (n+1) x ≠ f n x}) :
    MeasurableSet (slotStable f) := by
  have he : slotStable f = ⋃ n : ℕ, ⋂ m : ℕ, if n ≤ m then {x | f (m+1) x ≠ f m x}ᶜ else univ := by
    ext x
    simp [slotStable]
  rw [he]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun m => by
    by_cases hm' : n ≤ m <;> simp [hm',(hm m).compl]

omit [MeasurableSpace Y] in
theorem ae_slotStable (μ : Measure X) (f : ℕ → X → Y)
    (h : (∑' n, μ {x | f (n+1) x ≠ f n x}) ≠ ∞) :
    ∀ᵐ x ∂μ, x ∈ slotStable f := by
  filter_upwards [ae_eventually_notMem (μ := μ) h] with x hx
  obtain ⟨n, hn⟩ := eventually_atTop.mp hx
  exact ⟨n, fun m hm => not_not.mp (hn m hm)⟩

/-- Keep a partner only when both endpoints belong to their stable domains. -/
noncomputable def trimSlots (S : Set X) (T : Set Y) (f : X → Y ⊕ Unit) : X → Y ⊕ Unit :=
  open Classical in fun x => if x ∈ S ∧ f x ∈ Sum.inl '' T then f x else .inr ()

theorem measurable_trimSlots (S : Set X) (T : Set Y) (f : X → Y ⊕ Unit)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hf : Measurable f) :
    Measurable (trimSlots S T f) := by
  classical
  exact Measurable.ite (hS.inter (hf hT.inl_image)) hf measurable_const

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem trimSlots_inl (S : Set X) (T : Set Y) (f : X → Y ⊕ Unit) (x : X) (y : Y) :
    trimSlots S T f x = .inl y ↔ x ∈ S ∧ y ∈ T ∧ f x = .inl y := by
  classical
  unfold trimSlots
  split
  · rename_i hg
    constructor
    · intro h
      exact ⟨hg.1, by simpa [h] using hg.2, h⟩
    · exact fun h => h.2.2
  · rename_i hg
    constructor
    · exact fun h => nomatch h
    · rintro ⟨hx,hy,h⟩
      exact (hg ⟨hx,⟨y,hy,h.symm⟩⟩).elim

theorem ae_trimSlots_eq (μ : Measure X) (ν : Measure Y) (S : Set X) (T : Set Y)
    (f : X → Y ⊕ Unit) (hT : MeasurableSet T)
    (hS : ∀ᵐ x ∂μ, x ∈ S) (hν : ∀ᵐ y ∂ν, y ∈ T)
    (hcap : ∀ U : Set Y, MeasurableSet U → μ (f ⁻¹' (Sum.inl '' U)) ≤ ν U) :
    trimSlots S T f =ᵐ[μ] f := by
  classical
  have hz : μ (f ⁻¹' (Sum.inl '' Tᶜ)) = 0 := le_antisymm
    ((hcap Tᶜ hT.compl).trans (show ν Tᶜ ≤ 0 from le_of_eq (ae_iff.mp hν))) bot_le
  have hb : ∀ᵐ x ∂μ, f x ∉ Sum.inl '' Tᶜ := by
    apply ae_iff.mpr
    have he : {x | ¬(f x ∉ Sum.inl '' Tᶜ)} = f ⁻¹' (Sum.inl '' Tᶜ) := by
      ext x
      exact not_not
    change μ {x | ¬(f x ∉ Sum.inl '' Tᶜ)} = 0
    rw [he]
    exact hz
  filter_upwards [hS,hb] with x hx hx'
  rcases h : f x with y | u
  · have hy : y ∈ T := by
      by_contra hy
      exact hx' ⟨y,hy,h.symm⟩
    exact (trimSlots_inl S T f x y).mpr ⟨hx,hy,h⟩
  · cases u
    unfold trimSlots
    exact ite_eq_right (by simp [h])

/-- Simultaneous stabilization of the actual two partner maps. At every
point, not just almost everywhere, the surviving assignments are reciprocal.
The cap is used only to discard null exceptional partners without changing
either limiting map almost everywhere. -/
theorem stable_sweep_partial_bijection
    (μ : Measure X) (ν : Measure Y)
    (f : ℕ → X → Y ⊕ Unit) (g : ℕ → Y → X ⊕ Unit)
    (hf : ∀ n, Measurable (f n)) (hg : ∀ n, Measurable (g n))
    (hfStep : ∀ n, MeasurableSet {x | f (n+1) x ≠ f n x})
    (hgStep : ∀ n, MeasurableSet {y | g (n+1) y ≠ g n y})
    (hfSum : (∑' n, μ {x | f (n+1) x ≠ f n x}) ≠ ∞)
    (hgSum : (∑' n, ν {y | g (n+1) y ≠ g n y}) ≠ ∞)
    (hmatch : ∀ n x y, f n x = .inl y ↔ g n y = .inl x)
    (hfCap : ∀ n (U : Set Y), MeasurableSet U → μ (f n ⁻¹' (Sum.inl '' U)) ≤ ν U)
    (hgCap : ∀ n (U : Set X), MeasurableSet U → ν (g n ⁻¹' (Sum.inl '' U)) ≤ μ U) :
    ∃ F : X → Y ⊕ Unit, ∃ G : Y → X ⊕ Unit,
      Measurable F ∧ Measurable G ∧
      (∀ x y, F x = .inl y ↔ G y = .inl x) ∧
      (∀ᵐ x ∂μ, ∀ᶠ n in atTop, f n x = F x) ∧
      (∀ᵐ y ∂ν, ∀ᶠ n in atTop, g n y = G y) ∧
      (∀ (U : Set Y), MeasurableSet U → μ (F ⁻¹' (Sum.inl '' U)) ≤ ν U) ∧
      (∀ (U : Set X), MeasurableSet U → ν (G ⁻¹' (Sum.inl '' U)) ≤ μ U) := by
  classical
  obtain ⟨F,hF,hFstable,_,hFae⟩ :=
    exists_measurable_stable_sweep_limit μ f hf (.inr ()) hfStep hfSum
  obtain ⟨G,hG,hGstable,_,hGae⟩ :=
    exists_measurable_stable_sweep_limit ν g hg (.inr ()) hgStep hgSum
  have hSf := measurableSet_slotStable f hfStep
  have hSg := measurableSet_slotStable g hgStep
  let F' := trimSlots (slotStable f) (slotStable g) F
  let G' := trimSlots (slotStable g) (slotStable f) G
  have hF' : Measurable F' := measurable_trimSlots _ _ _ hSf hSg hF
  have hG' : Measurable G' := measurable_trimSlots _ _ _ hSg hSf hG
  have hFc (U : Set Y) (hU : MeasurableSet U) : μ (F ⁻¹' (Sum.inl '' U)) ≤ ν U :=
    stable_sweep_preserves_test_cap μ f F hf hF hFae _ hU.inl_image _ (fun n => hfCap n U hU)
  have hGc (U : Set X) (hU : MeasurableSet U) : ν (G ⁻¹' (Sum.inl '' U)) ≤ μ U :=
    stable_sweep_preserves_test_cap ν g G hg hG hGae _ hU.inl_image _ (fun n => hgCap n U hU)
  have hFA := ae_slotStable μ f hfSum
  have hGA := ae_slotStable ν g hgSum
  have hFeq : F' =ᵐ[μ] F := ae_trimSlots_eq μ ν _ _ F hSg hFA hGA hFc
  have hGeq : G' =ᵐ[ν] G := ae_trimSlots_eq ν μ _ _ G hSf hGA hFA hGc
  have hfA : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, f n x = F' x := by
    filter_upwards [hFae,hFeq] with x hx heq
    exact hx.mono (fun _ h => h.trans heq.symm)
  have hgA : ∀ᵐ y ∂ν, ∀ᶠ n in atTop, g n y = G' y := by
    filter_upwards [hGae,hGeq] with y hy heq
    exact hy.mono (fun _ h => h.trans heq.symm)
  refine ⟨F',G',hF',hG',?_,hfA,hgA,?_,?_⟩
  · intro x y
    dsimp [F',G']
    rw [trimSlots_inl,trimSlots_inl]
    have hc (hx : x ∈ slotStable f) (hy : y ∈ slotStable g) : F x = .inl y ↔ G y = .inl x := by
      obtain ⟨n,hn⟩ := hx
      obtain ⟨m,hm⟩ := hy
      rw [hFstable x (max n m) (fun i hi => hn i ((le_max_left n m).trans hi)),
          hGstable y (max n m) (fun i hi => hm i ((le_max_right n m).trans hi))]
      exact hmatch _ _ _
    exact ⟨fun ⟨hx,hy,h⟩ => ⟨hy,hx,(hc hx hy).mp h⟩, fun ⟨hy,hx,h⟩ => ⟨hx,hy,(hc hx hy).mpr h⟩⟩
  · exact fun U hU => stable_sweep_preserves_test_cap μ f F' hf hF' hfA _ hU.inl_image _ (fun n => hfCap n U hU)
  · exact fun U hU => stable_sweep_preserves_test_cap ν g G' hg hG' hgA _ hU.inl_image _ (fun n => hgCap n U hU)

end InvariantsUniversality.Transport.Frontier


open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Frontier

/-- Every countably coded path type is visited arbitrarily late. -/
def slotSweepType (n : ℕ) : ℕ := n.unpair.1

theorem slotSweepType_fair (i N : ℕ) : ∃ n ≥ N, slotSweepType n = i :=
  ⟨Nat.pair i N,Nat.right_le_pair _ _,by simp [slotSweepType]⟩

/-- Actual path test for the current partial matching, rather than a
limiting condition on the marginal laws. Forward legality and distinct
vertices are supplied by the static family of candidate path addresses. -/
def SlotAugmentingAt {X Y : Type*} {k : ℕ}
    (f : X → Y ⊕ Unit) (g : Y → X ⊕ Unit) (L : Fin (k+1) → X) (R : Fin (k+1) → Y) : Prop :=
  f (L 0) = .inr () ∧ g (R (Fin.last k)) = .inr () ∧
    ∀ i : Fin k, f (L i.succ) = .inl (R i.castSucc)

/-- A fixed surviving candidate has finitely many actual coordinates;
it is therefore present at an arbitrarily late visit of its own type
and its first vertex would be filled, contradicting stabilization.
The proof does not measure or assume nullness of the set of witnesses. -/
theorem no_stable_short_augmenting_path {X Y P : Type*} {k : ℕ}
    (L : P → Fin (k+1) → X) (R : P → Fin (k+1) → Y) (code : P → ℕ)
    (f : ℕ → X → Y ⊕ Unit) (g : ℕ → Y → X ⊕ Unit)
    (F : X → Y ⊕ Unit) (G : Y → X ⊕ Unit)
    (hfill : ∀ n p, slotSweepType n = code p → SlotAugmentingAt (f n) (g n) (L p) (R p) →
      f (n+1) (L p 0) = .inl (R p 0))
    (p : P) (hF : ∀ i, ∀ᶠ n in atTop, f n (L p i) = F (L p i))
    (hG : ∀ᶠ n in atTop, g n (R p (Fin.last k)) = G (R p (Fin.last k))) :
    ¬ SlotAugmentingAt F G (L p) (R p) := by
  classical
  intro h
  have hL : ∀ᶠ n in atTop, ∀ i, f n (L p i) = F (L p i) := eventually_all.mpr hF
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hL.and hG)
  obtain ⟨n,hn,hi⟩ := slotSweepType_fair (code p) N
  have hnow : SlotAugmentingAt (f n) (g n) (L p) (R p) := by
    obtain ⟨hf,hg⟩ := hN n hn
    exact ⟨(hf 0).trans h.1,hg.trans h.2.1,fun i => (hf i.succ).trans (h.2.2 i)⟩
  have hnext := (hN (n+1) (hn.trans (Nat.le_succ n))).1 0
  have he := (hfill n p hi hnow).symm.trans (hnext.trans h.1)
  exact nomatch he

variable {X Γ : Type*} [MeasurableSpace X] [Group Γ] [Countable Γ] [MulAction Γ X]

/-- Saturate all exceptional null points by the actual countable group,
with no pointwise assumption of joint measurability in a group topology. -/
theorem orbit_invariant_conull_core (μ : Measure X) (A : Set X) (hA : MeasurableSet A)
    (hμ : ∀ᵐ x ∂μ, x ∈ A) (hsmul : ∀ a : Γ, Measurable (fun x : X => a • x))
    (hphys : ∀ a : Γ, μ.map (fun x : X => a • x) ≪ μ) :
    ∃ B : Set X, MeasurableSet B ∧ (∀ᵐ x ∂μ, x ∈ B) ∧ B ⊆ A ∧
      ∀ (a : Γ) (x : X), a • x ∈ B ↔ x ∈ B := by
  let B := ⋂ a : Γ, (fun x : X => a • x) ⁻¹' A
  have hBA : B ⊆ A := fun x hx => by
    have hall := mem_iInter.mp hx (1 : Γ)
    simpa only [mem_preimage,one_smul] using hall
  refine ⟨B,MeasurableSet.iInter (fun a => hsmul a hA),?_,hBA,?_⟩
  · have hgood (a : Γ) : ∀ᵐ x ∂μ, a • x ∈ A := by
      have hNull : μ.map (fun x : X => a • x) Aᶜ = 0 := hphys a (ae_iff.mp hμ)
      rw [Measure.map_apply (hsmul a) hA.compl] at hNull
      exact ae_iff.mpr hNull
    filter_upwards [ae_all_iff.mpr hgood] with x h
    exact mem_iInter.mpr h
  · intro a x
    constructor
    · intro hx
      apply mem_iInter.mpr
      intro b
      have he := mem_iInter.mp hx (b*a⁻¹)
      simpa only [mem_preimage,smul_smul,inv_mul_cancel_right] using he
    · intro hx
      apply mem_iInter.mpr
      intro b
      have he := mem_iInter.mp hx (b*a)
      simpa only [mem_preimage,smul_smul] using he

end InvariantsUniversality.Transport.Frontier


open Set MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Frontier

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Exact allowed neighborhood; neither a topological closure nor a
measurable envelope of the relation is used. -/
def slotNbr (R : X → Y → Prop) (A : Set X) : Set Y :=
  {y | ∃ x ∈ A, R x y}

/-- All source vertices accessible after at most n reverse matched
steps; unmatched source points are included at each stage. -/
def slotReach (R : X → Y → Prop) (f : X → Y ⊕ Unit) : ℕ → Set X
  | 0 => f ⁻¹' {Sum.inr ()}
  | n+1 => f ⁻¹' {Sum.inr ()} ∪ f ⁻¹' (Sum.inl '' slotNbr R (slotReach R f n))

theorem measurableSet_slotReach (R : X → Y → Prop) (f : X → Y ⊕ Unit)
    (hf : Measurable f) (hR : ∀ A, MeasurableSet A → MeasurableSet (slotNbr R A)) (n : ℕ) :
    MeasurableSet (slotReach R f n) := by
  have hb : MeasurableSet ({Sum.inr ()} : Set (Y ⊕ Unit)) := by
    simp [measurableSet_sum_iff,preimage]
  induction n with
  | zero => exact hf hb
  | succ n ih => exact (hf hb).union (hf (hR _ ih).inl_image)

/-- The exact physical mass accounting of one alternating layer. -/
theorem slotReach_mass_step (R : X → Y → Prop) (f : X → Y ⊕ Unit)
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hf : Measurable f) (hR : ∀ A, MeasurableSet A → MeasurableSet (slotNbr R A))
    (n : ℕ)
    (hs : μ (f ⁻¹' (Sum.inl '' slotNbr R (slotReach R f n))) =
      ν (slotNbr R (slotReach R f n))) :
    μ.real (slotReach R f (n+1)) = μ.real (slotReach R f 0) + ν.real (slotNbr R (slotReach R f n)) := by
  have hdisjoint : Disjoint (f ⁻¹' {Sum.inr ()}) (f ⁻¹' (Sum.inl '' slotNbr R (slotReach R f n))) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨y,_,hy⟩
    have hh : f x = .inr () := hx
    rw [hh] at hy
    exact nomatch hy
  have hN := hR _ (measurableSet_slotReach R f hf hR n)
  dsimp only [slotReach]
  rw [measureReal_def,measure_union hdisjoint (hf hN.inl_image),hs,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  rfl

/-- The two marginal budgets bound a competing subplan at each physical
cut. The actual relation need not itself be measurable; support is
asserted as the corresponding almost-everywhere predicate. -/
theorem competing_mass_le_slot_cut (R : X → Y → Prop) (A : Set X)
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π : Measure (X × Y)) [IsFiniteMeasure π]
    (hA : MeasurableSet A) (hB : MeasurableSet (slotNbr R A))
    (hR : ∀ᵐ p ∂π, R p.1 p.2) (ha : π.map Prod.fst ≤ μ) (hb : π.map Prod.snd ≤ ν) :
    π.real univ ≤ μ.real Aᶜ + ν.real (slotNbr R A) := by
  let C := Prod.fst ⁻¹' Aᶜ ∪ Prod.snd ⁻¹' slotNbr R A
  have hC : ∀ᵐ p ∂π, p ∈ C := by
    filter_upwards [hR] with p hp
    by_cases h : p.1 ∈ A
    · exact Or.inr ⟨p.1,h,hp⟩
    · exact Or.inl h
  have he : π univ = π C := (measure_congr (Filter.eventuallyEqSet_univ.mpr hC)).symm
  have h₁ : π (Prod.fst ⁻¹' Aᶜ) ≤ μ Aᶜ := by
    rw [← Measure.map_apply measurable_fst hA.compl]
    exact ha _
  have h₂ : π (Prod.snd ⁻¹' slotNbr R A) ≤ ν (slotNbr R A) := by
    rw [← Measure.map_apply measurable_snd hB]
    exact hb _
  have hh : π univ ≤ μ Aᶜ + ν (slotNbr R A) :=
    he ▸ (measure_union_le _ _).trans (add_le_add h₁ h₂)
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩) hh).trans_eq
    (ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _))

/-- Alternating cuts give the exact printed (k+1)/(k+2) comparison, using
only actual feasible laws and the matched target masses at the first
k+1 neighborhoods. No optimizer, disintegration, or infinite walk is
assumed. If no short augmenting route reaches an empty slot, the mass
identity hypothesis is obtained by physical slot marginal preservation. -/
theorem alternating_cut_bound (k : ℕ) (R : X → Y → Prop) (f : X → Y ⊕ Unit)
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π : Measure (X × Y)) [IsFiniteMeasure π]
    (hf : Measurable f) (hR : ∀ A, MeasurableSet A → MeasurableSet (slotNbr R A))
    (hπR : ∀ᵐ p ∂π, R p.1 p.2) (ha : π.map Prod.fst ≤ μ) (hb : π.map Prod.snd ≤ ν)
    (hs : ∀ n ≤ k, μ (f ⁻¹' (Sum.inl '' slotNbr R (slotReach R f n))) =
      ν (slotNbr R (slotReach R f n))) :
    let m := μ.real univ - μ.real (slotReach R f 0)
    (π.real univ - m) * ((k : ℝ)+1) ≤ m := by
  let m := μ.real univ - μ.real (slotReach R f 0)
  have hstep (j : ℕ) (hj : j ≤ k) :
      π.real univ - m ≤ μ.real (slotReach R f (j+1)) - μ.real (slotReach R f j) := by
    have hm := measurableSet_slotReach R f hf hR j
    have hc := competing_mass_le_slot_cut R (slotReach R f j) μ ν π hm (hR _ hm) hπR ha hb
    rw [measureReal_compl hm] at hc
    have hM := slotReach_mass_step R f μ ν hf hR j (hs j hj)
    dsimp only [m]
    linarith
  have htel (n : ℕ) (hn : n ≤ k+1) :
      (π.real univ - m) * (n : ℝ) ≤ μ.real (slotReach R f n) - μ.real (slotReach R f 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hprec := ih ((Nat.le_succ n).trans hn)
      have hnext := hstep n (Nat.le_of_succ_le_succ hn)
      rw [Nat.cast_succ]
      linarith
  have hface := htel (k+1) le_rfl
  have hb' := measureReal_mono (μ := μ) (subset_univ (slotReach R f (k+1)))
  dsimp only [m] at *
  rw [Nat.cast_add,Nat.cast_one] at hface
  linarith


theorem measurableSet_slotNbr_of_countable_embeddings {I : Type*} [Countable I]
    (R : X → Y → Prop) (T : I → X → Y) (D : I → Set X)
    (hT : ∀ i, MeasurableEmbedding (T i)) (hD : ∀ i, MeasurableSet (D i))
    (hR : ∀ x y, R x y ↔ ∃ i, x ∈ D i ∧ T i x = y)
    (A : Set X) (hA : MeasurableSet A) :
    MeasurableSet (slotNbr R A) := by
  have he : slotNbr R A = ⋃ i, T i '' (A ∩ D i) := by
    ext y
    constructor
    · rintro ⟨x,hx,hxy⟩
      obtain ⟨i,hi,hy⟩ := (hR x y).mp hxy
      exact mem_iUnion.mpr ⟨i,x,⟨hx,hi⟩,hy⟩
    · intro h
      obtain ⟨i,x,⟨hx,hi⟩,hy⟩ := mem_iUnion.mp h
      exact ⟨x,hx,(hR _ _).mpr ⟨i,hi,hy⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => (hT i).measurableSet_image.mpr (hA.inter (hD i))

/-- One step of the reverse listing of the source vertices of an
alternating path. Once the starting source is fixed, the matched
vertices determine the intermediate destination slots. -/
def slotBack (R : X → Y → Prop) (f : X → Y ⊕ Unit) (later earlier : X) : Prop :=
  ∃ y, R earlier y ∧ f later = .inl y

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- Reachability really produces a vertex-simple source list.
When a new position repeats a previous source, drop the initial
reverse segment ending just before that occurrence. -/
theorem slotReach_has_simple_route (R : X → Y → Prop) (f : X → Y ⊕ Unit)
    (n : ℕ) (x : X) (hx : x ∈ slotReach R f n) :
    ∃ l : List X, l.head? = some x ∧ l.length ≤ n+1 ∧ l.Nodup ∧ l.IsChain (slotBack R f) ∧
      ∃ a, l.getLast? = some a ∧ f a = .inr () := by
  induction n generalizing x with
  | zero =>
    have he : f x = .inr () := hx
    exact ⟨[x],rfl,le_rfl,by simp,List.IsChain.singleton _,x,rfl,he⟩
  | succ n ih =>
    rcases (show f x = .inr () ∨ ∃ y, y ∈ slotNbr R (slotReach R f n) ∧ Sum.inl y = f x from hx) with h0 | ⟨y,⟨z,hz,hzy⟩,hy⟩
    · exact ⟨[x],rfl,by simp,by simp,List.IsChain.singleton _,x,rfl,h0⟩
    · obtain ⟨l,hh,hl,hnod,hch,a,ha,ha'⟩ := ih z hz
      by_cases hm : x ∈ l
      · obtain ⟨a₁,a₂,he⟩ := List.mem_iff_append.mp hm
        have hs : x::a₂ <:+ l := ⟨a₁,he.symm⟩
        have hlen := hs.sublist.length_le
        refine ⟨x::a₂,rfl,hlen.trans (hl.trans (Nat.le_succ _)),hnod.sublist hs.sublist,
          hch.suffix hs,a,?_,ha'⟩
        rw [he,List.getLast?_append_of_ne_nil _ (by simp)] at ha
        exact ha
      · cases l with
        | nil => contradiction
        | cons z' tail =>
          have hz' : z' = z := Option.some.inj hh
          subst z'
          refine ⟨x::z::tail,rfl,?_,List.nodup_cons.mpr ⟨hm,hnod⟩,?_,a,?_,ha'⟩
          · simp only [List.length_cons] at *
            exact Nat.succ_le_succ hl
          · exact List.IsChain.cons_cons ⟨y,hzy,hy.symm⟩ hch
          · simpa using ha


/-- The two directional caps of a reciprocal partial matching force
equality on every already occupied target event. No measure-preservation
of a nonbijective total extension is needed. -/
theorem reciprocal_caps_exact_on_filled_slots
    (μ : Measure X) (ν : Measure Y) (f : X → Y ⊕ Unit) (g : Y → X ⊕ Unit)
    (hf : Measurable f) (hpair : ∀ x y, f x = .inl y ↔ g y = .inl x)
    (hfCap : ∀ (U : Set Y), MeasurableSet U → μ (f ⁻¹' (Sum.inl '' U)) ≤ ν U)
    (hgCap : ∀ (V : Set X), MeasurableSet V → ν (g ⁻¹' (Sum.inl '' V)) ≤ μ V)
    (U : Set Y) (hU : MeasurableSet U) (hfilled : ∀ y ∈ U, ∃ x, g y = .inl x) :
    μ (f ⁻¹' (Sum.inl '' U)) = ν U := by
  let V := f ⁻¹' (Sum.inl '' U)
  have hVm : MeasurableSet V := hf hU.inl_image
  have he : g ⁻¹' (Sum.inl '' V) = U := by
    ext y
    constructor
    · rintro ⟨x,⟨y',hy',h'⟩,hx⟩
      have hh := h'.trans ((hpair x y).mpr hx.symm)
      cases hh
      exact hy'
    · intro hy
      obtain ⟨x,hx⟩ := hfilled y hy
      exact ⟨x,⟨y,hy,((hpair x y).mpr hx).symm⟩,hx.symm⟩
  have hb := hgCap V hVm
  rw [he] at hb
  exact le_antisymm (hfCap U hU) hb

/-- Comparison from the absence of reachable empty slots and the actual
saturating reciprocal caps. This is the Hall-style conclusion used
after eliminating bounded-length augmenting paths. -/
theorem alternating_cut_bound_of_no_reachable_free_slot
    (k : ℕ) (R : X → Y → Prop) (f : X → Y ⊕ Unit) (g : Y → X ⊕ Unit)
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (π : Measure (X × Y)) [IsFiniteMeasure π]
    (hf : Measurable f) (hR : ∀ A, MeasurableSet A → MeasurableSet (slotNbr R A))
    (hπR : ∀ᵐ p ∂π, R p.1 p.2) (ha : π.map Prod.fst ≤ μ) (hb : π.map Prod.snd ≤ ν)
    (hpair : ∀ x y, f x = .inl y ↔ g y = .inl x)
    (hfCap : ∀ (U : Set Y), MeasurableSet U → μ (f ⁻¹' (Sum.inl '' U)) ≤ ν U)
    (hgCap : ∀ (V : Set X), MeasurableSet V → ν (g ⁻¹' (Sum.inl '' V)) ≤ μ V)
    (hnofree : ∀ n ≤ k, ∀ y ∈ slotNbr R (slotReach R f n), ∃ x, g y = .inl x) :
    let m := μ.real univ - μ.real (slotReach R f 0)
    (π.real univ - m) * ((k : ℝ)+1) ≤ m := by
  apply alternating_cut_bound k R f μ ν π hf hR hπR ha hb
  intro n hn
  exact reciprocal_caps_exact_on_filled_slots μ ν f g hf hpair hfCap hgCap _
    (hR _ (measurableSet_slotReach R f hf hR n)) (hnofree n hn)


omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- A reachable free target gives the literal finite type of path needed
by a fair sweep: both ordered lists are injective, all forward edges are
legal and all backward edges are actual partners. -/
theorem reachable_free_slot_yields_path
    (R : X → Y → Prop) (f : X → Y ⊕ Unit) (g : Y → X ⊕ Unit)
    (hpair : ∀ x y, f x = .inl y ↔ g y = .inl x)
    (n : ℕ) (y : Y) (hy : y ∈ slotNbr R (slotReach R f n)) (hfree : g y = .inr ()) :
    ∃ k ≤ n, ∃ (L : Fin (k+1) → X) (Q : Fin (k+1) → Y),
      Function.Injective L ∧ Function.Injective Q ∧
      (∀ i, R (L i) (Q i)) ∧ f (L 0) = .inr () ∧ g (Q (Fin.last k)) = .inr () ∧
      ∀ i : Fin k, f (L i.succ) = .inl (Q i.castSucc) := by
  classical
  obtain ⟨x,hx,hxy⟩ := hy
  obtain ⟨l,hhead,hlen,hnod,hchain,a,hlast,hstart⟩ := slotReach_has_simple_route R f n x hx
  have hRevHead : l.reverse.head? = some a := List.head?_reverse.trans hlast
  have hRevLast : l.reverse.getLast? = some x := List.getLast?_reverse.trans hhead
  have hND : l.reverse.Nodup := List.nodup_reverse.mpr hnod
  have hCH : l.reverse.IsChain (fun a b => slotBack R f b a) :=
    List.isChain_reverse.mpr hchain
  have hLEN : l.reverse.length ≤ n+1 := by simpa using hlen
  rcases he : l.reverse with _ | ⟨a',tail⟩
  · rw [he] at hRevHead; cases hRevHead
  rw [he] at hRevHead hRevLast hND hCH hLEN
  have haa : a' = a := Option.some.inj hRevHead
  subst a'
  let k := tail.length
  have hk : k ≤ n := Nat.le_of_succ_le_succ hLEN
  let L (i : Fin (k+1)) := (a::tail).get i
  have hLinj : Function.Injective L := hND.injective_get
  have hLlast : L (Fin.last k) = x := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hRevLast
    have hh := Option.some.inj hRevLast
    rw [List.getLast_eq_getElem] at hh
    exact hh
  have hstep (i : Fin k) : ∃ z, R (L i.castSucc) z ∧ f (L i.succ) = .inl z :=
    List.isChain_iff_getElem.mp hCH i.val (Nat.succ_lt_succ i.isLt)
  choose q hq using hstep
  let Q : Fin (k+1) → Y := Fin.lastCases y q
  have hQlast : Q (Fin.last k) = y := Fin.lastCases_last
  have hQcast (i : Fin k) : Q i.castSucc = q i := Fin.lastCases_castSucc i
  have hgq (i : Fin k) : g (q i) = .inl (L i.succ) := (hpair _ _).mp (hq i).2
  refine ⟨k,hk,L,Q,hLinj,?_,?_,hstart,hQlast ▸ ?_,?_⟩
  · intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact fun _ => rfl
      | cast j =>
        rw [hQlast,hQcast]
        intro h
        have hh := hgq j
        rw [← h,hfree] at hh
        exact nomatch hh
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [hQcast,hQlast]
        intro h
        have hh := hgq i
        rw [h,hfree] at hh
        exact nomatch hh
      | cast j =>
        rw [hQcast,hQcast]
        intro h
        have hh : Sum.inl (L i.succ) = Sum.inl (L j.succ) := (hgq i).symm.trans ((congrArg g h).trans (hgq j))
        simpa only [Fin.castSucc_inj,Fin.succ_inj] using hLinj (Sum.inl.inj hh)
  · intro i
    induction i using Fin.lastCases with
    | last => rwa [hLlast,hQlast]
    | cast i => rw [hQcast]; exact (hq i).1
  · exact hfree
  · intro i
    rw [hQcast]
    exact (hq i).2

end InvariantsUniversality.Transport.Frontier


open Set MeasureTheory Filter Function
open scoped ENNReal BigOperators

namespace InvariantsUniversality.Transport.Frontier

variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]

/-- The simultaneous actual flip for one path type. The pairwise
disjointness and absence of repeated vertices are expressed by the two
Borel embeddings on the entire position space, not just on one path.
The new maps are pointwise inverses where active. The new domains
are exactly the old domains plus the unmatched first/last positions. -/
theorem simultaneous_augmenting_flip (k : ℕ)
    (L : S × Fin (k+1) → X) (R : S × Fin (k+1) → Y)
    (hL : MeasurableEmbedding L) (hR : MeasurableEmbedding R)
    (f : X → Y ⊕ Unit) (g : Y → X ⊕ Unit)
    (hf : Measurable f) (hg : Measurable g)
    (hpair : ∀ x y, f x = .inl y ↔ g y = .inl x)
    (hfirst : ∀ s, f (L (s, 0)) = .inr ())
    (hlast : ∀ s, g (R (s,Fin.last k)) = .inr ())
    (hback : ∀ s (i : Fin k), f (L (s,i.succ)) = .inl (R (s,i.castSucc))) :
    ∃ F : X → Y ⊕ Unit, ∃ G : Y → X ⊕ Unit,
      Measurable F ∧ Measurable G ∧
      (∀ x y, F x = .inl y ↔ G y = .inl x) ∧
      (∀ p, F (L p) = .inl (R p) ∧ G (R p) = .inl (L p)) ∧
      (∀ x ∉ range L, F x = f x) ∧ (∀ y ∉ range R, G y = g y) ∧
      {x | ∃ y, F x = .inl y} = {x | ∃ y, f x = .inl y} ∪ range (fun s => L (s,0)) ∧
      {y | ∃ x, G y = .inl x} = {y | ∃ x, g y = .inl x} ∪ range (fun s => R (s,Fin.last k)) := by
  classical
  let F := Function.extend L (fun p => Sum.inl (R p)) f
  let G := Function.extend R (fun p => Sum.inl (L p)) g
  have hFf (p : S × Fin (k+1)) : F (L p) = .inl (R p) := hL.injective.extend_apply _ _ _
  have hGg (p : S × Fin (k+1)) : G (R p) = .inl (L p) := hR.injective.extend_apply _ _ _
  have hFc (x : X) (hx : x ∉ range L) : F x = f x := Function.extend_apply' _ _ _ hx
  have hGc (y : Y) (hy : y ∉ range R) : G y = g y := Function.extend_apply' _ _ _ hy
  have hback' (s : S) (i : Fin k) : g (R (s,i.castSucc)) = .inl (L (s,i.succ)) :=
    (hpair _ _).mp (hback s i)
  have hforward (x : X) (y : Y) (h : F x = .inl y) : G y = .inl x := by
    by_cases hx : x ∈ range L
    · obtain ⟨p,rfl⟩ := hx
      rw [hFf] at h
      cases h
      exact hGg p
    · rw [hFc x hx] at h
      have hh := (hpair _ _).mp h
      by_cases hy : y ∈ range R
      · obtain ⟨⟨s,i⟩,rfl⟩ := hy
        induction i using Fin.lastCases with
        | last => rw [hlast] at hh; contradiction
        | cast i =>
          rw [hback'] at hh
          exact (hx ⟨(s,i.succ),by simpa only [Sum.inl.injEq] using hh⟩).elim
      · exact (hGc y hy).trans hh
  have hreverse (x : X) (y : Y) (h : G y = .inl x) : F x = .inl y := by
    by_cases hy : y ∈ range R
    · obtain ⟨p,rfl⟩ := hy
      rw [hGg] at h
      cases h
      exact hFf p
    · rw [hGc y hy] at h
      have hh := (hpair _ _).mpr h
      by_cases hx : x ∈ range L
      · obtain ⟨⟨s,i⟩,rfl⟩ := hx
        induction i using Fin.cases with
        | zero => rw [hfirst] at hh; contradiction
        | succ i =>
          rw [hback] at hh
          exact (hy ⟨(s,i.castSucc),by simpa only [Sum.inl.injEq] using hh⟩).elim
      · exact (hFc x hx).trans hh
  refine ⟨F,G,hL.measurable_extend (measurable_inl.comp hR.measurable) hf,
    hR.measurable_extend (measurable_inl.comp hL.measurable) hg,
    fun x y => ⟨hforward x y,hreverse x y⟩,fun p => ⟨hFf p,hGg p⟩,hFc,hGc,?_,?_⟩
  · ext x
    change (∃ y, F x = .inl y) ↔ (∃ y, f x = .inl y) ∨ x ∈ range (fun s => L (s,0))
    by_cases hx : x ∈ range L
    · obtain ⟨⟨s,i⟩,rfl⟩ := hx
      constructor
      · intro _
        induction i using Fin.cases with
        | zero => exact Or.inr ⟨s,rfl⟩
        | succ i => exact Or.inl ⟨_,hback s i⟩
      · exact fun _ => ⟨_,hFf _⟩
    · rw [hFc x hx]
      exact ⟨Or.inl, fun H => H.elim id (fun ⟨s,hs⟩ => (hx ⟨(s,0),hs⟩).elim)⟩
  · ext y
    change (∃ x, G y = .inl x) ↔ (∃ x, g y = .inl x) ∨ y ∈ range (fun s => R (s,Fin.last k))
    by_cases hy : y ∈ range R
    · obtain ⟨⟨s,i⟩,rfl⟩ := hy
      constructor
      · intro _
        induction i using Fin.lastCases with
        | last => exact Or.inr ⟨s,rfl⟩
        | cast i => exact Or.inl ⟨_,hback' s i⟩
      · exact fun _ => ⟨_,hGg _⟩
    · rw [hGc y hy]
      exact ⟨Or.inl, fun H => H.elim id (fun ⟨s,hs⟩ => (hy ⟨(s,Fin.last k),hs⟩).elim)⟩


/-- The graph measure only on matched source points. The codomain's
extra point is never charged; it lets us use total measurable maps without
inventing a point of the original target. -/
noncomputable def slotGraph (μ : Measure X) (f : X → Y ⊕ Unit) : Measure (X × (Y ⊕ Unit)) :=
  (μ.restrict (f ⁻¹' (Sum.inl '' univ))).map (fun x => (x, f x))

instance slotGraph_finite (μ : Measure X) [IsFiniteMeasure μ] (f : X → Y ⊕ Unit) :
    IsFiniteMeasure (slotGraph μ f) := by
  unfold slotGraph
  infer_instance

theorem slotGraph_add (μ μ' : Measure X) (f : X → Y ⊕ Unit) (hf : Measurable f) :
    slotGraph (μ+μ') f = slotGraph μ f + slotGraph μ' f := by
  have hm : Measurable (fun x : X => (x, f x)) := measurable_id.prodMk hf
  rw [slotGraph,Measure.restrict_add,Measure.map_add _ _ hm]
  rfl

theorem slotGraph_sum {I : Type*} (A : Finset I) (μ : I → Measure X) (f : X → Y ⊕ Unit)
    (hf : Measurable f) :
    slotGraph (∑ i ∈ A, μ i) f = ∑ i ∈ A, slotGraph (μ i) f := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [slotGraph]
  | @insert i A hi ih =>
    simp only [Finset.sum_insert hi, slotGraph_add _ _ _ hf, ih]

theorem slotGraph_congr (μ : Measure X) (f F : X → Y ⊕ Unit) (h : F =ᵐ[μ] f) :
    slotGraph μ F = slotGraph μ f := by
  unfold slotGraph
  rw [Measure.restrict_congr_set (h.preimage _)]
  apply Measure.map_congr
  exact (h.filter_mono ae_restrict_le).mono fun x hx => congrArg (fun y => (x,y)) hx

theorem slotGraph_map_inl (ξ : Measure S) (p : S → X) (q : S → Y) (f : X → Y ⊕ Unit)
    (hp : Measurable p) (hf : Measurable f) (hh : ∀ s, f (p s) = .inl (q s)) :
    slotGraph (ξ.map p) f = ξ.map (fun s => (p s, Sum.inl (q s))) := by
  unfold slotGraph
  have hpre : p ⁻¹' (f ⁻¹' (Sum.inl '' (univ : Set Y))) = univ := by
    ext x
    simp [hh]
  have hm : Measurable (fun x : X => (x, f x)) := measurable_id.prodMk hf
  rw [Measure.restrict_map hp (hf MeasurableSet.univ.inl_image),hpre,Measure.restrict_univ,
    Measure.map_map hm hp]
  exact congrArg (fun h => ξ.map h) (funext (fun x => by simp only [comp_apply,hh]))

theorem slotGraph_map_inr (ξ : Measure S) (p : S → X) (f : X → Y ⊕ Unit)
    (hp : Measurable p) (hf : Measurable f) (hh : ∀ s, f (p s) = .inr ()) :
    slotGraph (ξ.map p) f = 0 := by
  unfold slotGraph
  have hpre : p ⁻¹' (f ⁻¹' (Sum.inl '' (univ : Set Y))) = ∅ := by
    ext x
    simp [hh]
  rw [Measure.restrict_map hp (hf MeasurableSet.univ.inl_image),hpre,Measure.restrict_empty]
  simp only [Measure.map_zero]

/-- Old and new graph laws literally share the same off-path summand.
The book's forward and backward graph-law multiplicities are exact. -/
theorem simultaneous_flip_graph_law (k : ℕ) (μ : Measure X)
    (ξ : Measure S)
    (L : S × Fin (k+1) → X) (R : S × Fin (k+1) → Y)
    (hL : MeasurableEmbedding L)
    (f F : X → Y ⊕ Unit) (hf : Measurable f) (hF : Measurable F)
    (hLlaw : μ.restrict (range L) = ∑ i : Fin (k+1), ξ.map (fun s => L (s,i)))
    (hfirst : ∀ s, f (L (s,0)) = .inr ())
    (hback : ∀ s (i : Fin k), f (L (s,i.succ)) = .inl (R (s,i.castSucc)))
    (hnew : ∀ p, F (L p) = .inl (R p)) (hout : ∀ x ∉ range L, F x = f x) :
    let common := slotGraph (μ.restrict (range L)ᶜ) f
    slotGraph μ f = common + ∑ i : Fin k, ξ.map (fun s => (L (s,i.succ), Sum.inl (R (s,i.castSucc)))) ∧
    slotGraph μ F = common + ∑ i : Fin (k+1), ξ.map (fun s => (L (s,i), Sum.inl (R (s,i)))) := by
  dsimp only
  have hm (i : Fin (k+1)) : Measurable (fun s : S => L (s,i)) :=
    hL.measurable.comp (measurable_id.prodMk measurable_const)
  have hl := μ.restrict_add_restrict_compl hL.measurableSet_range
  have hc : slotGraph (μ.restrict (range L)ᶜ) F = slotGraph (μ.restrict (range L)ᶜ) f := by
    apply slotGraph_congr
    filter_upwards [ae_restrict_mem hL.measurableSet_range.compl] with x hx
    exact hout x hx
  constructor
  · calc
      slotGraph μ f = slotGraph (μ.restrict (range L)) f + slotGraph (μ.restrict (range L)ᶜ) f := by
        conv_lhs => rw [← hl]
        exact slotGraph_add _ _ _ hf
      _ = _ := by
        rw [hLlaw,slotGraph_sum _ _ _ hf,Fin.sum_univ_succ,slotGraph_map_inr ξ _ f (hm 0) hf hfirst,zero_add,add_comm]
        congr 1
        exact Finset.sum_congr rfl (fun i _ => slotGraph_map_inl ξ _ _ f (hm i.succ) hf (fun s => hback s i))
  · calc
      slotGraph μ F = slotGraph (μ.restrict (range L)) F + slotGraph (μ.restrict (range L)ᶜ) F := by
        conv_lhs => rw [← hl]
        exact slotGraph_add _ _ _ hF
      _ = _ := by
        rw [hc,hLlaw,slotGraph_sum _ _ _ hF,add_comm]
        congr 1
        exact Finset.sum_congr rfl (fun i _ => slotGraph_map_inl ξ _ _ F (hm i) hF (fun s => hnew (s,i)))


theorem slot_rewire_variation
    (p q : Measure X) [IsFiniteMeasure p] [IsFiniteMeasure q] :
    (p.toSignedMeasure - q.toSignedMeasure).totalVariation ≤ p+q := by
  rw [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  exact add_le_add Measure.sub_le Measure.sub_le

theorem real_mass_fin_maps {I : Type*} [Fintype I]
    (ξ : Measure S) [IsFiniteMeasure ξ] (P : I → S → X) (hm : ∀ i, Measurable (P i)) :
    (∑ i, ξ.map (P i)).real univ = (Fintype.card I : ℝ) * ξ.real univ := by
  have e (i : I) : ξ.map (P i) univ = ξ univ := by rw [Measure.map_apply (hm i) MeasurableSet.univ,preimage_univ]
  rw [measureReal_def,Measure.finsetSum_apply,ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  simp [e,nsmul_eq_mul,measureReal_def]

/-- Sharp per-flip accounting: count k removed edges and k+1 inserted
edges at each Borel start. This is full Jordan variation, not variation
of a selected test statistic. -/
theorem simultaneous_flip_cost (k : ℕ) (μ : Measure X) [IsFiniteMeasure μ]
    (ξ : Measure S) [IsFiniteMeasure ξ]
    (L : S × Fin (k+1) → X) (R : S × Fin (k+1) → Y)
    (hL : MeasurableEmbedding L) (hR : MeasurableEmbedding R)
    (f F : X → Y ⊕ Unit) (hf : Measurable f) (hF : Measurable F)
    (hLlaw : μ.restrict (range L) = ∑ i : Fin (k+1), ξ.map (fun s => L (s,i)))
    (hfirst : ∀ s, f (L (s,0)) = .inr ())
    (hback : ∀ s (i : Fin k), f (L (s,i.succ)) = .inl (R (s,i.castSucc)))
    (hnew : ∀ p, F (L p) = .inl (R p)) (hout : ∀ x ∉ range L, F x = f x) :
    let π := slotGraph μ f
    let σ := slotGraph μ F
    σ.real univ = π.real univ + ξ.real univ ∧
    (σ.toSignedMeasure - π.toSignedMeasure).totalVariation.real univ ≤ (2*(k : ℝ)+1)*ξ.real univ := by
  dsimp only
  let C := slotGraph (μ.restrict (range L)ᶜ) f
  let U := ∑ i : Fin (k+1), ξ.map (fun s => ((L (s,i), Sum.inl (R (s,i))) : X × (Y ⊕ Unit)))
  let V := ∑ i : Fin k, ξ.map (fun s => ((L (s,i.succ), Sum.inl (R (s,i.castSucc))) : X × (Y ⊕ Unit)))
  have hLr (i : Fin (k+1)) : Measurable (fun s : S => L (s,i)) :=
    hL.measurable.comp (measurable_id.prodMk measurable_const)
  have hRr (i : Fin (k+1)) : Measurable (fun s : S => R (s,i)) :=
    hR.measurable.comp (measurable_id.prodMk measurable_const)
  have hU : U.real univ = ((k : ℝ)+1)*ξ.real univ := by
    simpa [U,Nat.cast_add] using real_mass_fin_maps ξ
      (fun (i : Fin (k+1)) s => ((L (s,i), Sum.inl (R (s,i))) : X × (Y ⊕ Unit)))
      (fun i => (hLr i).prodMk (measurable_inl.comp (hRr i)))
  have hV : V.real univ = (k : ℝ)*ξ.real univ := by
    simpa [V] using real_mass_fin_maps ξ
      (fun (i : Fin k) s => ((L (s,i.succ), Sum.inl (R (s,i.castSucc))) : X × (Y ⊕ Unit)))
      (fun i => (hLr i.succ).prodMk (measurable_inl.comp (hRr i.castSucc)))
  have hLaw : slotGraph μ f = C+V ∧ slotGraph μ F = C+U :=
    simultaneous_flip_graph_law k μ ξ L R hL f F hf hF hLlaw hfirst hback hnew hout
  constructor
  · rw [hLaw.1,hLaw.2,measureReal_add_apply,measureReal_add_apply,hU,hV]
    ring
  · rw [Measure.toSignedMeasure_congr hLaw.1,Measure.toSignedMeasure_congr hLaw.2,
      Measure.toSignedMeasure_add,Measure.toSignedMeasure_add]
    have he : (C.toSignedMeasure + U.toSignedMeasure) - (C.toSignedMeasure + V.toSignedMeasure) =
        U.toSignedMeasure - V.toSignedMeasure := by abel
    rw [he]
    calc
      _ ≤ (U+V).real univ := ENNReal.toReal_mono (measure_ne_top _ _) (slot_rewire_variation U V univ)
      _ = _ := by rw [measureReal_add_apply,hU,hV]; ring

/-- The actual target gluing step: the changed positions fill exactly
the target region of the paths, and the untouched part remains feasible
on its complement. -/
theorem simultaneous_flip_target_cap (k : ℕ) (μ : Measure X) (ν : Measure Y) (ξ : Measure S)
    (L : S × Fin (k+1) → X) (R : S × Fin (k+1) → Y)
    (hL : MeasurableEmbedding L) (hR : MeasurableEmbedding R)
    (f F : X → Y ⊕ Unit) (g : Y → X ⊕ Unit)
    (hf : Measurable f) (hF : Measurable F)
    (hLlaw : μ.restrict (range L) = ∑ i : Fin (k+1), ξ.map (fun s => L (s,i)))
    (hRlaw : ν.restrict (range R) = ∑ i : Fin (k+1), ξ.map (fun s => R (s,i)))
    (hpair : ∀ x y, f x = .inl y ↔ g y = .inl x)
    (hfirst : ∀ s, f (L (s,0)) = .inr ()) (hlast : ∀ s, g (R (s,Fin.last k)) = .inr ())
    (hback : ∀ s (i : Fin k), f (L (s,i.succ)) = .inl (R (s,i.castSucc)))
    (hnew : ∀ p, F (L p) = .inl (R p)) (hout : ∀ x ∉ range L, F x = f x)
    (hcap : (slotGraph μ f).map Prod.snd ≤ ν.map Sum.inl) :
    (slotGraph μ F).map Prod.snd ≤ ν.map Sum.inl := by
  let K : Set (Y ⊕ Unit) := Sum.inl '' range R
  have hK : MeasurableSet K := hR.measurableSet_range.inl_image
  let C := slotGraph (μ.restrict (range L)ᶜ) f
  let U := ∑ i : Fin (k+1), ξ.map (fun s => ((L (s,i), Sum.inl (R (s,i))) : X × (Y ⊕ Unit)))
  let V := ∑ i : Fin k, ξ.map (fun s => ((L (s,i.succ), Sum.inl (R (s,i.castSucc))) : X × (Y ⊕ Unit)))
  have hLaw : slotGraph μ f = C+V ∧ slotGraph μ F = C+U :=
    simultaneous_flip_graph_law k μ ξ L R hL f F hf hF hLlaw hfirst hback hnew hout
  have hCp : C.map Prod.snd ≤ ν.map Sum.inl := by
    rw [hLaw.1,Measure.map_add _ _ measurable_snd] at hcap
    exact (Measure.le_add_right (le_refl _)).trans hcap
  have hC0 : C.map Prod.snd K = 0 := by
    have hfG : Measurable (fun x : X => (x, f x)) := measurable_id.prodMk hf
    unfold C slotGraph
    rw [Measure.map_map measurable_snd hfG]
    change ((μ.restrict (range L)ᶜ).restrict (f ⁻¹' (Sum.inl '' univ))).map f K = 0
    rw [Measure.map_apply hf hK,Measure.restrict_apply (hf hK),
      Measure.restrict_apply ((hf hK).inter (hf MeasurableSet.univ.inl_image))]
    suffices he : (f ⁻¹' K ∩ f ⁻¹' (Sum.inl '' univ)) ∩ (range L)ᶜ = ∅ by rw [he,measure_empty]
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨⟨y,⟨⟨s,i⟩,rfl⟩,hxy⟩,_⟩,hx⟩
    have hh := (hpair _ _).mp hxy.symm
    induction i using Fin.lastCases with
    | last => rw [hlast] at hh; contradiction
    | cast i =>
      rw [(hpair _ _).mp (hback s i)] at hh
      exact hx ⟨(s,i.succ),by simpa only [Sum.inl.injEq] using hh⟩
  have hCr : C.map Prod.snd ≤ (ν.map Sum.inl).restrict Kᶜ := by
    have hh : ∀ᵐ z ∂(C.map Prod.snd), z ∈ Kᶜ := by
      rw [ae_iff]
      have he : {z | z ∉ Kᶜ} = K := by ext z; simp
      rw [he,hC0]
    rw [← Measure.restrict_eq_self_of_ae_mem hh]
    exact Measure.restrict_mono_measure hCp _
  have hU : U.map Prod.snd = (ν.map Sum.inl).restrict K := by
    rw [Measure.restrict_map measurable_inl hK]
    have he : Sum.inl ⁻¹' K = range R := Sum.inl_injective.preimage_image (range R)
    rw [he,hRlaw]

    dsimp only [U]
    rw [← Measure.mapₗ_apply_of_measurable measurable_snd,
      ← Measure.mapₗ_apply_of_measurable measurable_inl,map_sum,map_sum]
    simp only [Measure.mapₗ_apply_of_measurable measurable_snd,Measure.mapₗ_apply_of_measurable measurable_inl]
    apply Finset.sum_congr rfl
    intro i _
    have hLi : Measurable (fun s : S => L (s,i)) :=
      hL.measurable.comp (measurable_id.prodMk measurable_const)
    have hRi : Measurable (fun s : S => R (s,i)) :=
      hR.measurable.comp (measurable_id.prodMk measurable_const)
    have hLR : Measurable (fun s : S => ((L (s,i), Sum.inl (R (s,i))) : X × (Y ⊕ Unit))) :=
      hLi.prodMk (measurable_inl.comp hRi)
    rw [Measure.map_map measurable_snd hLR,Measure.map_map measurable_inl hRi]
    rfl
  rw [hLaw.2,Measure.map_add _ _ measurable_snd,hU]
  exact (add_le_add hCr (le_refl _)).trans_eq ((ν.map Sum.inl).restrict_compl_add_restrict hK)

end InvariantsUniversality.Transport.Frontier


open Set Function MeasureTheory
open scoped BigOperators ENNReal

namespace InvariantsUniversality.Transport.Frontier

variable {S X I : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace I]

theorem finite_position_measurable [Countable I] [MeasurableSingletonClass I]
    (p : I → S → X) (hp : ∀ i, Measurable (p i)) :
    Measurable (fun z : S × I => p z.2 z.1) := by
  intro U hU
  have he : (fun z : S × I => p z.2 z.1) ⁻¹' U =
      ⋃ i : I, (p i ⁻¹' U) ×ˢ ({i} : Set I) := by
    ext x
    constructor
    · exact fun hx => mem_iUnion.mpr ⟨x.2,⟨hx,rfl⟩⟩
    · intro hx
      obtain ⟨i,hi,hei⟩ := mem_iUnion.mp hx
      have hi' : x.2 = i := hei
      change p x.2 x.1 ∈ U
      rwa [hi']
  rw [he]
  exact MeasurableSet.iUnion (fun i => ((hp i) hU).prod (measurableSet_singleton i))

/-- All positions of all starts in one path type form a single Borel
embedding, precisely when their position images are pairwise disjoint. -/
theorem disjoint_position_embedding [Countable I] [MeasurableSingletonClass I]
    (p : I → S → X) (hp : ∀ i, MeasurableEmbedding (p i))
    (hsep : Pairwise (Disjoint on fun i => range (p i))) :
    MeasurableEmbedding (fun z : S × I => p z.2 z.1) := by
  refine ⟨?_,finite_position_measurable p (fun i => (hp i).measurable),?_⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩ h
    change p i x = p j y at h
    have he : i = j := by
      by_contra hne
      exact (Set.disjoint_left.mp (hsep hne)) ⟨x,rfl⟩ ⟨y,h.symm⟩
    subst j
    cases (hp i).injective h
    rfl
  · intro U hU
    have he : (fun z : S × I => p z.2 z.1) '' U = ⋃ i : I, p i '' ((fun s : S => (s,i)) ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨⟨s,i⟩,hsi,rfl⟩
        exact mem_iUnion.mpr ⟨i,s,hsi,rfl⟩
      · intro hx
        obtain ⟨i,s,hs,he⟩ := mem_iUnion.mp hx
        exact ⟨(s,i),hs,he⟩
    rw [he]
    exact MeasurableSet.iUnion (fun i => (hp i).measurableSet_image.mpr ((measurable_id.prodMk measurable_const) hU))

omit [MeasurableSpace I] in
/-- When each position reads the same physical start measure, disjoint
position ranges give the exact finite sum, not a mere domination. -/
theorem disjoint_position_restrict_sum [Fintype I]
    (μ : Measure X) (ξ : Measure S) (p : I → S → X)
    (hp : ∀ i, MeasurableEmbedding (p i)) (hsep : Pairwise (Disjoint on fun i => range (p i)))
    (hlaw : ∀ i, μ.restrict (range (p i)) = ξ.map (p i)) :
    μ.restrict (range (fun z : S × I => p z.2 z.1)) = ∑ i, ξ.map (p i) := by
  classical
  have he : range (fun z : S × I => p z.2 z.1) = ⋃ i : I, range (p i) := by
    ext x
    constructor
    · rintro ⟨⟨s,i⟩,rfl⟩
      exact mem_iUnion.mpr ⟨i,s,rfl⟩
    · intro hx
      obtain ⟨i,s,hs⟩ := mem_iUnion.mp hx
      exact ⟨(s,i),hs⟩
  rw [he,Measure.restrict_iUnion hsep (fun i => (hp i).measurableSet_range),Measure.sum_fintype]
  simp only [hlaw]

/-- A measurable group translator restricted to any Borel set
preserves exactly the sublaw on its actual image. -/
theorem restricted_embedding_map_eq (μ : Measure X) (ν : Measure S)
    (p : X → S) (hp : MeasurableEmbedding p) (hpres : μ.map p = ν)
    (A : Set X) (hA : MeasurableSet A) :
    (μ.restrict A).map p = ν.restrict (p '' A) := by
  rw [← hpres,Measure.restrict_map hp.measurable (hp.measurableSet_image.mpr hA),
    hp.injective.preimage_image]

end InvariantsUniversality.Transport.Frontier


open Set Function MeasureTheory Filter
open scoped BigOperators ENNReal
namespace InvariantsUniversality.Transport.Frontier
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]

/-- Preserve the reverse cap by applying the exact same target-law
argument to the reversed path, not by a reversibility assumption on
the ambient relation. -/
theorem simultaneous_flip_reverse_cap (k : ℕ) (μ : Measure X) (ν : Measure Y) (ξ : Measure S)
    (L : S × Fin (k+1) → X) (R : S × Fin (k+1) → Y)
    (hL : MeasurableEmbedding L) (hR : MeasurableEmbedding R)
    (f : X → Y ⊕ Unit) (g G : Y → X ⊕ Unit)
    (hg : Measurable g) (hG : Measurable G)
    (hLlaw : μ.restrict (range L) = ∑ i : Fin (k+1), ξ.map (fun s => L (s,i)))
    (hRlaw : ν.restrict (range R) = ∑ i : Fin (k+1), ξ.map (fun s => R (s,i)))
    (hpair : ∀ x y, f x = .inl y ↔ g y = .inl x)
    (hfirst : ∀ s, f (L (s,0)) = .inr ()) (hlast : ∀ s, g (R (s,Fin.last k)) = .inr ())
    (hback : ∀ s (i : Fin k), f (L (s,i.succ)) = .inl (R (s,i.castSucc)))
    (hnew : ∀ p, G (R p) = .inl (L p)) (hout : ∀ y ∉ range R, G y = g y)
    (hcap : (slotGraph ν g).map Prod.snd ≤ μ.map Sum.inl) :
    (slotGraph ν G).map Prod.snd ≤ μ.map Sum.inl := by
  let e0 : Fin (k+1) ≃ᵐ Fin (k+1) :=
    ⟨Fin.revPerm,measurable_of_finite _,measurable_of_finite _⟩
  let e := (MeasurableEquiv.refl S).prodCongr e0
  let p := R ∘ e
  let q := L ∘ e
  have hp : MeasurableEmbedding p := hR.comp e.measurableEmbedding
  have hq : MeasurableEmbedding q := hL.comp e.measurableEmbedding
  have hpr : range p = range R := e.surjective.range_comp R
  have hqr : range q = range L := e.surjective.range_comp L
  have hpl : ν.restrict (range p) = ∑ i : Fin (k+1), ξ.map (fun s => p (s,i)) := by
    rw [hpr,hRlaw]
    exact (Equiv.sum_comp Fin.revPerm (fun i : Fin (k+1) => ξ.map (fun s => R (s,i)))).symm
  have hql : μ.restrict (range q) = ∑ i : Fin (k+1), ξ.map (fun s => q (s,i)) := by
    rw [hqr,hLlaw]
    exact (Equiv.sum_comp Fin.revPerm (fun i : Fin (k+1) => ξ.map (fun s => L (s,i)))).symm
  apply simultaneous_flip_target_cap k ν μ ξ p q hp hq g G f hg hG hpl hql
    (fun y x => (hpair x y).symm) ?_ ?_ ?_ ?_ ?_ hcap
  · intro s
    change g (R (s,(0 : Fin (k+1)).rev)) = .inr ()
    rw [Fin.rev_zero]
    exact hlast s
  · intro s
    change f (L (s,(Fin.last k).rev)) = .inr ()
    rw [Fin.rev_last]
    exact hfirst s
  · intro s i
    change g (R (s,i.succ.rev)) = .inl (L (s,i.castSucc.rev))
    rw [Fin.rev_succ,Fin.rev_castSucc]
    exact (hpair _ _).mp (hback s i.rev)
  · exact fun z => hnew (e z)
  · rw [hpr]
    exact hout

/-- Each side changes on at most k+1 copies of the start law.
This pays the Borel–Cantelli stabilization, distinct from graph TV. -/
theorem simultaneous_flip_change_budget (k : ℕ) (μ : Measure X) [IsFiniteMeasure μ]
    (ξ : Measure S) [IsFiniteMeasure ξ]
    (p : S × Fin (k+1) → X) (hp : MeasurableEmbedding p)
    (hLaw : μ.restrict (range p) = ∑ i : Fin (k+1), ξ.map (fun s => p (s,i)))
    {Z : Type*} (f F : X → Z) (hout : ∀ x ∉ range p, F x = f x) :
    μ.real {x | F x ≠ f x} ≤ ((k : ℝ)+1)*ξ.real univ := by
  apply (measureReal_mono (fun x hx => by
    by_contra hx'
    exact hx (hout x hx'))).trans_eq
  have h2 := congrArg (fun P : Measure X => P.real univ) hLaw
  rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter] at h2
  refine h2.trans ?_
  have hm (i : Fin (k+1)) : Measurable (fun s : S => p (s,i)) :=
    hp.measurable.comp (measurable_id.prodMk measurable_const)
  simpa using real_mass_fin_maps ξ _ hm

end InvariantsUniversality.Transport.Frontier


open Set Function MeasureTheory
open scoped BigOperators ENNReal

namespace InvariantsUniversality.Transport.Frontier

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Starts in a fixed disjoint path type that are currently augmenting.
The set is recomputed from the current two partner maps at each visit. -/
def currentPathStarts (k : ℕ) (D : Set X) (L : Fin (k+1) → X → X) (R : Fin (k+1) → X → Y)
    (f : X → Y ⊕ Unit) (g : Y → X ⊕ Unit) : Set X :=
  {x | x ∈ D ∧ f (L 0 x) = .inr () ∧ g (R (Fin.last k) x) = .inr () ∧
    ∀ i : Fin k, f (L i.succ x) = .inl (R i.castSucc x)}

theorem measurableSet_currentPathStarts [MeasurableEq (X ⊕ Unit)] [MeasurableEq (Y ⊕ Unit)]
    (k : ℕ) (D : Set X) (hD : MeasurableSet D) (L : Fin (k+1) → X → X) (R : Fin (k+1) → X → Y)
    (hL : ∀ i, Measurable (L i)) (hR : ∀ i, Measurable (R i))
    (f : X → Y ⊕ Unit) (g : Y → X ⊕ Unit) (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet (currentPathStarts k D L R f g) := by
  have he : currentPathStarts k D L R f g =
      D ∩ {x | f (L 0 x) = .inr ()} ∩ {x | g (R (Fin.last k) x) = .inr ()} ∩
        ⋂ i : Fin k, {x | f (L i.succ x) = .inl (R i.castSucc x)} := by
    ext x
    simp only [currentPathStarts,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    constructor
    · rintro ⟨h₁,h₂,h₃,h₄⟩
      exact ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
    · rintro ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
      exact ⟨h₁,h₂,h₃,h₄⟩
  rw [he]
  exact ((hD.inter (measurableSet_eq_fun (hf.comp (hL 0)) measurable_const)).inter
    (measurableSet_eq_fun (hg.comp (hR (Fin.last k))) measurable_const)).inter
    (MeasurableSet.iInter fun i => measurableSet_eq_fun (hf.comp (hL i.succ)) (measurable_inl.comp (hR i.castSucc)))

/-- All starts of a given disjoint Borel type flip in one measurable
operation. The local laws are ordinary restrictions of fixed budgets;
they are not fresh control distributions chosen for the flip. -/
theorem one_disjoint_path_type_two_sided [MeasurableEq (X ⊕ Unit)] [MeasurableEq (Y ⊕ Unit)]
    (k : ℕ) (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : Set X) (hD : MeasurableSet D) (L : Fin (k+1) → X → X) (R : Fin (k+1) → X → Y)
    (hL : ∀ i, MeasurableEmbedding (L i)) (hR : ∀ i, MeasurableEmbedding (R i))
    (hLsep : Pairwise (Disjoint on fun i => L i '' D)) (hRsep : Pairwise (Disjoint on fun i => R i '' D))
    (hLlaw : ∀ i A, MeasurableSet A → A ⊆ D → μ.restrict (L i '' A) = (μ.restrict A).map (L i))
    (hRlaw : ∀ i A, MeasurableSet A → A ⊆ D → ν.restrict (R i '' A) = (μ.restrict A).map (R i))
    (f : X → Y ⊕ Unit) (g : Y → X ⊕ Unit) (hf : Measurable f) (hg : Measurable g)
    (hpair : ∀ x y, f x = .inl y ↔ g y = .inl x)
    (hcap : (slotGraph μ f).map Prod.snd ≤ ν.map Sum.inl)
    (hrev : (slotGraph ν g).map Prod.snd ≤ μ.map Sum.inl) :
    let A := currentPathStarts k D L R f g
    ∃ F : X → Y ⊕ Unit, ∃ G : Y → X ⊕ Unit,
      Measurable F ∧ Measurable G ∧
      (∀ x y, F x = .inl y ↔ G y = .inl x) ∧
      (∀ x ∈ A, ∀ i, F (L i x) = .inl (R i x) ∧ G (R i x) = .inl (L i x)) ∧
      (∀ x ∉ (⋃ i, L i '' A), F x = f x) ∧ (∀ y ∉ (⋃ i, R i '' A), G y = g y) ∧
      {x | ∃ y, F x = .inl y} = {x | ∃ y, f x = .inl y} ∪ (L 0 '' A) ∧
      (slotGraph μ F).map Prod.snd ≤ ν.map Sum.inl ∧
      (slotGraph ν G).map Prod.snd ≤ μ.map Sum.inl ∧
      μ.real {x | F x ≠ f x} ≤ ((k : ℝ)+1)*μ.real A ∧
      ν.real {y | G y ≠ g y} ≤ ((k : ℝ)+1)*μ.real A ∧
      (slotGraph μ F).real univ = (slotGraph μ f).real univ + μ.real A ∧
      ((slotGraph μ F).toSignedMeasure-(slotGraph μ f).toSignedMeasure).totalVariation.real univ
        ≤ (2*(k : ℝ)+1)*μ.real A := by
  let A := currentPathStarts k D L R f g
  have hA := measurableSet_currentPathStarts k D hD L R (fun i => (hL i).measurable) (fun i => (hR i).measurable) f g hf hg
  have hAD : A ⊆ D := fun _ hx => hx.1
  let ξ : Measure A := μ.comap ((↑) : A → X)
  let _ : IsFiniteMeasure ξ := ⟨by
    rw [show ξ = μ.comap ((↑) : A → X) from rfl,comap_subtype_coe_apply hA]
    exact measure_lt_top _ _⟩
  have hξ : ξ.map ((↑) : A → X) = μ.restrict A := map_comap_subtype_coe hA μ
  let p (i : Fin (k+1)) (x : A) := L i x.val
  let q (i : Fin (k+1)) (x : A) := R i x.val
  let P (z : A × Fin (k+1)) := p z.2 z.1
  let Q (z : A × Fin (k+1)) := q z.2 z.1
  have hp (i : Fin (k+1)) : MeasurableEmbedding (p i) := (hL i).comp (MeasurableEmbedding.subtype_coe hA)
  have hq (i : Fin (k+1)) : MeasurableEmbedding (q i) := (hR i).comp (MeasurableEmbedding.subtype_coe hA)
  have hpr (i : Fin (k+1)) : range (p i) = L i '' A := by
    ext x
    exact ⟨fun ⟨s,hs⟩ => ⟨s.val,s.property,hs⟩,fun ⟨s,hs,he⟩ => ⟨⟨s,hs⟩,he⟩⟩
  have hqr (i : Fin (k+1)) : range (q i) = R i '' A := by
    ext x
    exact ⟨fun ⟨s,hs⟩ => ⟨s.val,s.property,hs⟩,fun ⟨s,hs,he⟩ => ⟨⟨s,hs⟩,he⟩⟩
  have hps : Pairwise (Disjoint on fun i => range (p i)) := by
    intro i j hij
    change Disjoint (range (p i)) (range (p j))
    rw [hpr,hpr]
    exact (hLsep hij).mono (image_mono hAD) (image_mono hAD)
  have hqs : Pairwise (Disjoint on fun i => range (q i)) := by
    intro i j hij
    change Disjoint (range (q i)) (range (q j))
    rw [hqr,hqr]
    exact (hRsep hij).mono (image_mono hAD) (image_mono hAD)
  have hPm : MeasurableEmbedding P := disjoint_position_embedding p hp hps
  have hQm : MeasurableEmbedding Q := disjoint_position_embedding q hq hqs
  have hPl : μ.restrict (range P) = ∑ i, ξ.map (p i) := by
    apply disjoint_position_restrict_sum μ ξ p hp hps
    intro i
    rw [hpr,hLlaw i A hA hAD,← hξ,Measure.map_map (hL i).measurable measurable_subtype_coe]
    rfl
  have hQl : ν.restrict (range Q) = ∑ i, ξ.map (q i) := by
    apply disjoint_position_restrict_sum ν ξ q hq hqs
    intro i
    rw [hqr,hRlaw i A hA hAD,← hξ,Measure.map_map (hR i).measurable measurable_subtype_coe]
    rfl
  have hfirst (a : A) : f (P (a,0)) = .inr () := a.2.2.1
  have hlast (a : A) : g (Q (a,Fin.last k)) = .inr () := a.2.2.2.1
  have hback (a : A) (i : Fin k) : f (P (a,i.succ)) = .inl (Q (a,i.castSucc)) := a.2.2.2.2 i
  obtain ⟨F,G,hF,hG,hrecip,hnew,hFout,hGout,hFactive,_⟩ :=
    simultaneous_augmenting_flip k P Q hPm hQm f g hf hg hpair hfirst hlast hback
  have hbudget := simultaneous_flip_target_cap k μ ν ξ P Q hPm hQm f F g hf hF
    hPl hQl hpair hfirst hlast hback (fun z => (hnew z).1) hFout hcap
  have hreverse := simultaneous_flip_reverse_cap k μ ν ξ P Q hPm hQm f g G hg hG
    hPl hQl hpair hfirst hlast hback (fun z => (hnew z).2) hGout hrev
  have hleftChange := simultaneous_flip_change_budget k μ ξ P hPm hPl f F hFout
  have hrightChange := simultaneous_flip_change_budget k ν ξ Q hQm hQl g G hGout
  have hcost := simultaneous_flip_cost k μ ξ P Q hPm hQm f F hf hF hPl hfirst hback
    (fun z => (hnew z).1) hFout
  have hξA : ξ.real univ = μ.real A := by
    have he := congrArg (fun η : Measure X => η.real univ) hξ
    rwa [map_measureReal_apply measurable_subtype_coe MeasurableSet.univ,preimage_univ,
      measureReal_restrict_apply MeasurableSet.univ,univ_inter] at he
  refine ⟨F,G,hF,hG,hrecip,fun x hx i => hnew (⟨x,hx⟩,i),?_,?_,?_,hbudget,hreverse,?_,?_,?_,?_⟩
  · intro x hx
    apply hFout
    rintro ⟨⟨s,i⟩,rfl⟩
    exact hx (mem_iUnion.mpr ⟨i,s.val,s.property,rfl⟩)
  · intro y hy
    apply hGout
    rintro ⟨⟨s,i⟩,rfl⟩
    exact hy (mem_iUnion.mpr ⟨i,s.val,s.property,rfl⟩)
  · simpa only [show range (fun s : A => P (s,0)) = L 0 '' A from hpr 0] using hFactive
  · exact hleftChange.trans_eq (congrArg (fun r => ((k : ℝ)+1)*r) hξA)
  · exact hrightChange.trans_eq (congrArg (fun r => ((k : ℝ)+1)*r) hξA)
  · exact hcost.1.trans (congrArg (fun r => (slotGraph μ f).real univ+r) hξA)
  · exact hcost.2.trans_eq (congrArg (fun r => (2*(k : ℝ)+1)*r) hξA)

end InvariantsUniversality.Transport.Frontier

open Set MeasureTheory Filter Function
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.Frontier
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Half-variation lives in the least positive measure compensating a
difference. The equality can be read from Jordan decomposition, even
when neither of the input measures dominates the other. -/
theorem finite_measure_le_sub_add (p q : Measure X) [IsFiniteMeasure p] [IsFiniteMeasure q] :
    p ≤ (p-q)+q := by
  let _ : IsFiniteMeasure (p-q) := isFiniteMeasure_of_le p Measure.sub_le
  let _ : IsFiniteMeasure (q-p) := isFiniteMeasure_of_le q Measure.sub_le
  have he : p+(q-p) = (p-q)+q := by
    apply Measure.toSignedMeasure_eq_toSignedMeasure_iff.mp
    rw [Measure.toSignedMeasure_add,Measure.toSignedMeasure_add]
    exact sub_eq_sub_iff_add_eq_add.mp (Measure.sub_toSignedMeasure_eq_toSignedMeasure_sub (μ := p) (ν := q))
  exact Measure.le_add_right (le_refl _) |>.trans_eq he

theorem slot_full_variation_triangle (p q r : Measure X)
    [IsFiniteMeasure p] [IsFiniteMeasure q] [IsFiniteMeasure r] :
    (p.toSignedMeasure-r.toSignedMeasure).totalVariation ≤
      (p.toSignedMeasure-q.toSignedMeasure).totalVariation + (q.toSignedMeasure-r.toSignedMeasure).totalVariation := by
  simp only [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  have step (a b c : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] :
      a-c ≤ (a-b)+(b-c) := by
    apply Measure.sub_le_of_le_add
    calc
      a ≤ (a-b)+b := finite_measure_le_sub_add a b
      _ ≤ (a-b)+((b-c)+c) := add_le_add (le_refl _) (finite_measure_le_sub_add b c)
      _ = _ := (add_assoc _ _ _).symm
  have he : ((p-q)+(q-r))+((r-q)+(q-p)) = (p-q+(q-p))+(q-r+(r-q)) := by ac_rfl
  rw [← he]
  exact add_le_add (step p q r) (step r q p)

theorem slotGraph_real_mass_le (μ : Measure X) [IsFiniteMeasure μ] (f : X → Y ⊕ Unit) (hf : Measurable f) :
    (slotGraph μ f).real univ ≤ μ.real univ := by
  have hm : Measurable (fun x : X => (x, f x)) := measurable_id.prodMk hf
  rw [slotGraph,map_measureReal_apply hm MeasurableSet.univ,preimage_univ]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self univ)

theorem slotGraph_TV_le_two_bad (μ : Measure X) [IsFiniteMeasure μ]
    (A : Set X) (hA : MeasurableSet A) (f F : X → Y ⊕ Unit)
    (hf : Measurable f) (hF : Measurable F) (hEq : F =ᵐ[μ.restrict Aᶜ] f) :
    ((slotGraph μ F).toSignedMeasure-(slotGraph μ f).toSignedMeasure).totalVariation.real univ
      ≤ 2*μ.real A := by
  have hfD : slotGraph μ f = slotGraph (μ.restrict A) f + slotGraph (μ.restrict Aᶜ) f := by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl hA (μ := μ)]
    exact slotGraph_add _ _ _ hf
  have hFD : slotGraph μ F = slotGraph (μ.restrict A) F + slotGraph (μ.restrict Aᶜ) f := by
    conv_lhs => rw [← Measure.restrict_add_restrict_compl hA (μ := μ)]
    rw [slotGraph_add _ _ _ hF,slotGraph_congr _ _ _ hEq]
  rw [Measure.toSignedMeasure_congr hfD,Measure.toSignedMeasure_congr hFD,
    Measure.toSignedMeasure_add,Measure.toSignedMeasure_add]
  have he :
      ((slotGraph (μ.restrict A) F).toSignedMeasure + (slotGraph (μ.restrict Aᶜ) f).toSignedMeasure) -
        ((slotGraph (μ.restrict A) f).toSignedMeasure + (slotGraph (μ.restrict Aᶜ) f).toSignedMeasure) =
      (slotGraph (μ.restrict A) F).toSignedMeasure - (slotGraph (μ.restrict A) f).toSignedMeasure := by abel
  rw [he]
  let U := slotGraph (μ.restrict A) F
  let V := slotGraph (μ.restrict A) f
  change (U.toSignedMeasure - V.toSignedMeasure).totalVariation.real univ ≤ _
  have hu := slotGraph_real_mass_le (μ.restrict A) F hF
  have hv := slotGraph_real_mass_le (μ.restrict A) f hf
  have hCalc := ENNReal.toReal_mono (measure_ne_top (U+V) univ) (slot_rewire_variation U V univ)
  change (U.toSignedMeasure - V.toSignedMeasure).totalVariation.real univ ≤ (U+V).real univ at hCalc
  rw [measureReal_add_apply] at hCalc
  rw [measureReal_restrict_apply MeasurableSet.univ,univ_inter] at hu hv
  change U.real univ ≤ _ at hu
  change V.real univ ≤ _ at hv
  linarith


theorem slotGraph_real_mass
    (μ : Measure X) (f : X → Y ⊕ Unit) (hf : Measurable f) :
    (slotGraph μ f).real univ = μ.real (f ⁻¹' (Sum.inl '' univ)) := by
  have hm : Measurable (fun x : X => (x, f x)) := measurable_id.prodMk hf
  rw [slotGraph,map_measureReal_apply hm MeasurableSet.univ,preimage_univ,
    measureReal_restrict_apply MeasurableSet.univ,univ_inter]

/-- The exact path price survives an infinite Borel sweep. No coordinate
topology or probabilistic coupling limit is asserted: eventual equality
handles total variation of the actual transported graph laws. -/
theorem stable_sweep_graph_price
    (μ : Measure X) [IsFiniteMeasure μ] (f : ℕ → X → Y ⊕ Unit) (F : X → Y ⊕ Unit)
    (hf : ∀ n, Measurable (f n)) (hF : Measurable F)
    (hstep : ∀ n, MeasurableSet {x | f (n+1) x ≠ f n x})
    (hdom : ∀ n x, (∃ y, f n x = .inl y) → ∃ y, f (n+1) x = .inl y)
    (hstab : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, f n x = F x)
    (L : ℝ) (hL : 0 ≤ L)
    (hcost : ∀ n,
      ((slotGraph μ (f (n+1))).toSignedMeasure-(slotGraph μ (f n)).toSignedMeasure).totalVariation.real univ
        ≤ L*((slotGraph μ (f (n+1))).real univ-(slotGraph μ (f n)).real univ)) :
    ((slotGraph μ F).toSignedMeasure-(slotGraph μ (f 0)).toSignedMeasure).totalVariation.real univ
      ≤ L*((slotGraph μ F).real univ-(slotGraph μ (f 0)).real univ) := by
  classical
  let C (n : ℕ) : Set X := {x | f (n+1) x ≠ f n x}
  let D (n : ℕ) : Set X := ⋃ j : ℕ, if n ≤ j then C j else ∅
  have hD (n : ℕ) : MeasurableSet (D n) := MeasurableSet.iUnion (fun i => by
    by_cases hi : n ≤ i <;> simp [hi,C,hstep])
  have hanti : Antitone D := by
    intro n m hnm x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    by_cases hmi : m ≤ i
    · exact mem_iUnion.mpr ⟨i,by simpa [hmi,hnm.trans hmi] using hi⟩
    · simp [hmi] at hi
  have hD0 : μ (⋂ n, D n) = 0 := by
    have he : ∀ᵐ x ∂μ, x ∉ ⋂ n, D n := by
      filter_upwards [hstab] with x hx
      obtain ⟨n,hn⟩ := eventually_atTop.mp hx
      intro hall
      obtain ⟨i,hi⟩ := mem_iUnion.mp (mem_iInter.mp hall n)
      by_cases hni : n ≤ i
      · have hneq : f (i+1) x ≠ f i x := by simpa [hni,C] using hi
        exact hneq ((hn (i+1) (hni.trans (Nat.le_succ i))).trans (hn i hni).symm)
      · simp [hni] at hi
    have hzero := ae_iff.mp he
    have hsame : {x | ¬(x ∉ (⋂ n, D n))} = ⋂ n, D n := by ext x; exact not_not
    rwa [hsame] at hzero
  have hSmall (ε : ℝ) (he : 0 < ε) : ∃ n, μ.real (D n) < ε := by
    have hInf := hanti.measure_iInter (fun i => (hD i).nullMeasurableSet) ⟨0,measure_ne_top μ (D 0)⟩
    rw [hD0] at hInf
    by_contra! h
    have hp : ENNReal.ofReal ε ≤ ⨅ n, μ (D n) := by
      apply le_iInf
      intro i
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr (h i)
    rw [← hInf] at hp
    exact (not_le_of_gt (ENNReal.ofReal_pos.mpr he)) hp
  have hEq (n : ℕ) : F =ᵐ[μ.restrict (D n)ᶜ] f n := by
    rw [Filter.EventuallyEq,ae_restrict_iff' (hD n).compl]
    filter_upwards [hstab] with x hx hxD
    have hsame (m : ℕ) (hm : n ≤ m) : f (m+1) x = f m x := by
      by_contra hneq
      exact hxD (mem_iUnion.mpr ⟨m,by simpa [hm,C] using hneq⟩)
    obtain ⟨j,hj⟩ := eventually_atTop.mp hx
    have hlast : f (max j n) x = f n x :=
      Nat.le_induction rfl (fun m hm he => (hsame m hm).trans he) _ (le_max_right _ _)
    exact (hj _ (le_max_left _ _)).symm.trans hlast
  have hm (n : ℕ) : (slotGraph μ (f n)).real univ ≤ (slotGraph μ F).real univ := by
    rw [slotGraph_real_mass μ _ (hf n),slotGraph_real_mass μ _ hF]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hstab] with x hx hxmem
    obtain ⟨y,_,hy⟩ := hxmem
    obtain ⟨j,hj⟩ := eventually_atTop.mp hx
    have hp : ∃ y, f (max j n) x = .inl y :=
      Nat.le_induction ⟨y,hy.symm⟩ (fun i _ he => hdom i x he) _ (le_max_right _ _)
    obtain ⟨y',hy'⟩ := hp
    exact ⟨y',mem_univ _,hy'.symm.trans (hj _ (le_max_left _ _))⟩
  have ht (n : ℕ) : ((slotGraph μ (f n)).toSignedMeasure-(slotGraph μ (f 0)).toSignedMeasure).totalVariation.real univ
      ≤ L*((slotGraph μ (f n)).real univ-(slotGraph μ (f 0)).real univ) := by
    induction n with
    | zero => simp [SignedMeasure.totalVariation_zero]
    | succ n ih =>
      have hp := slot_full_variation_triangle (slotGraph μ (f (n+1))) (slotGraph μ (f n)) (slotGraph μ (f 0)) univ
      have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩) hp
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hr
      exact hr.trans (by
        have hc := hcost n
        dsimp only [measureReal_def] at ih hc ⊢
        linarith)
  let b := L*((slotGraph μ F).real univ-(slotGraph μ (f 0)).real univ)
  let v := ((slotGraph μ F).toSignedMeasure-(slotGraph μ (f 0)).toSignedMeasure).totalVariation.real univ
  change v ≤ b
  by_contra! h
  obtain ⟨n,hn⟩ := hSmall ((v-b)/2) (by linarith)
  have hnear := slotGraph_TV_le_two_bad μ (D n) (hD n) (f n) F (hf n) hF (hEq n)
  have hp := slot_full_variation_triangle (slotGraph μ F) (slotGraph μ (f n)) (slotGraph μ (f 0)) univ
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩) hp
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hr
  have hb : L*((slotGraph μ (f n)).real univ-(slotGraph μ (f 0)).real univ) ≤ b :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (hm n) _) hL
  have hh := (ht n).trans hb
  change v ≤ _ at hr
  dsimp only [measureReal_def] at hnear hh hn
  linarith


/-- Forgetting an integer slot cannot increase the full variation
charged for changing the underlying physical map. -/
theorem slot_graph_projection_contracts_full_variation
    (p q : Measure X) [IsFiniteMeasure p] [IsFiniteMeasure q] (F : X → Y) (hF : Measurable F) :
    ((p.map F).toSignedMeasure-(q.map F).toSignedMeasure).totalVariation.real univ ≤
      (p.toSignedMeasure-q.toSignedMeasure).totalVariation.real univ := by
  simp only [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  have step (a b : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b] :
      a.map F-b.map F ≤ (a-b).map F := by
    apply Measure.sub_le_of_le_add
    rw [← Measure.map_add _ _ hF]
    exact Measure.map_mono (finite_measure_le_sub_add a b) hF
  have he : (p-q).map F + (q-p).map F = (p-q+(q-p)).map F := (Measure.map_add _ _ hF).symm
  have hh := add_le_add (step p q) (step q p) univ
  rw [he,Measure.map_apply hF MeasurableSet.univ,preimage_univ] at hh
  let _ : IsFiniteMeasure (p-q) := isFiniteMeasure_of_le p Measure.sub_le
  let _ : IsFiniteMeasure (q-p) := isFiniteMeasure_of_le q Measure.sub_le
  exact ENNReal.toReal_mono (measure_ne_top _ _) hh

end InvariantsUniversality.Transport.Frontier


open Set Function MeasureTheory
open scoped ENNReal BigOperators

namespace InvariantsUniversality.Transport.Frontier

variable {X : Type*} [MeasurableSpace X]

/-- Genuine integer slot measure: one copy of the source reference
measure at each active label j<r(x), with no mass elsewhere. -/
noncomputable def integerSlotMeasure (μ : Measure X) (r : X → ℕ) : Measure (X × ℕ) :=
  (μ.prod Measure.count).restrict {p | p.2 < r p.1}

theorem measurableSet_integerSlots (r : X → ℕ) (hr : Measurable r) :
    MeasurableSet {p : X × ℕ | p.2 < r p.1} := by
  have he : {p : X × ℕ | p.2 < r p.1} = ⋃ j : ℕ, (r ⁻¹' Set.Ioi j) ×ˢ ({j} : Set ℕ) := by
    ext p
    simp only [mem_ofPred_eq,mem_iUnion,mem_prod,mem_preimage,mem_Ioi,mem_singleton_iff]
    exact ⟨fun h => ⟨p.2,h,rfl⟩,fun ⟨j,h,he⟩ => he ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun j => (hr (Set.Ioi j : Set ℕ).to_countable.measurableSet).prod (measurableSet_singleton j)

/-- Every fixed slot copy of a genuine measure-preserving translator has
the exact restricted image law on all starts that select active slots. -/
theorem integerSlotMeasure_local_image (μ : Measure X) [SFinite μ] (r : X → ℕ)
    (p : X → X) (hp : MeasurableEmbedding p) (hpres : μ.map p = μ)
    (j : ℕ) (A : Set X) (hA : MeasurableSet A) (hactive : ∀ x ∈ A, j < r (p x)) :
    (integerSlotMeasure μ r).restrict ((fun x => (p x,j)) '' A) =
      (μ.restrict A).map (fun x => (p x,j)) := by
  have hImg : (fun x => (p x,j)) '' A = (p '' A) ×ˢ ({j} : Set ℕ) := by
    ext yz
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,rfl⟩
    · rintro ⟨⟨x,hx,hp'⟩,hy⟩
      have he : yz.2 = j := hy
      exact ⟨x,hx,Prod.ext hp' he.symm⟩
  have hIm : MeasurableSet ((p '' A) ×ˢ ({j} : Set ℕ)) :=
    ((hp.measurableSet_image).mpr hA).prod (measurableSet_singleton j)
  have hs : (p '' A) ×ˢ ({j} : Set ℕ) ⊆ {u : X × ℕ | u.2 < r u.1} := by
    rintro yz ⟨⟨x,hx,hp'⟩,hj⟩
    have he : yz.2 = j := hj
    change yz.2 < r yz.1
    rw [he,← hp']
    exact hactive x hx
  have hpLaw : μ.restrict (p '' A) = (μ.restrict A).map p := by
    conv_lhs => rw [← hpres,Measure.restrict_map hp.measurable (hp.measurableSet_image.mpr hA),
      hp.injective.preimage_image]
  have hm : Measurable (fun x : X => (x,j)) := measurable_id.prodMk measurable_const
  rw [integerSlotMeasure,hImg,Measure.restrict_restrict hIm,inter_eq_left.mpr hs,← Measure.prod_restrict,
    Measure.restrict_singleton,Measure.count_singleton,one_smul,Measure.prod_dirac,hpLaw,
    Measure.map_map hm hp.measurable]
  rfl

theorem integerSlotMeasure_total (μ : Measure X) (r : X → ℕ) (hr : Measurable r) :
    integerSlotMeasure μ r univ = ∫⁻ x, (r x : ℝ≥0∞) ∂μ := by
  rw [integerSlotMeasure,Measure.restrict_apply_univ,Measure.prod_apply (measurableSet_integerSlots r hr)]
  apply lintegral_congr
  intro x
  have he : Prod.mk x ⁻¹' {p : X × ℕ | p.2 < r p.1} = (Finset.range (r x) : Set ℕ) := by
    ext j
    exact Finset.mem_range.symm
  rw [he,Measure.count_apply_finset,Finset.card_range]


theorem slot_withDensity_map_pullback {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure A) (f : A → B) (w : B → ℝ≥0∞) (hf : Measurable f) (hw : Measurable w) :
    (P.withDensity (w ∘ f)).map f = (P.map f).withDensity w := by
  ext U hU
  rw [Measure.map_apply hf hU,withDensity_apply _ (hf hU),withDensity_apply _ hU,
    Measure.restrict_map hf hU,lintegral_map hw hf]
  rfl

theorem slot_withDensity_domination {A : Type*} [MeasurableSpace A] (P Q : Measure A)
    (h : P ≤ Q) (w : A → ℝ≥0∞) : P.withDensity w ≤ Q.withDensity w := by
  apply Measure.le_iff.mpr
  intro U hU
  rw [withDensity_apply _ hU,withDensity_apply _ hU]
  exact lintegral_mono' (Measure.restrict_mono_measure h _) (le_refl _)

/-- Conditional weight for retaining the original fractional mass while
splitting among the active integer slots. Zero capacities have weight
zero, without an infinite density on any active or inactive point. -/
noncomputable def slotSplitWeight (r : X → ℕ) (p : X × ℕ) : ℝ≥0∞ :=
  ({u : X × ℕ | u.2 < r u.1} : Set (X × ℕ)).indicator (fun u => ((r u.1 : ℝ≥0∞)⁻¹)) p

theorem measurable_slotSplitWeight (r : X → ℕ) (hr : Measurable r) :
    Measurable (slotSplitWeight r) := by
  apply Measurable.indicator _ (measurableSet_integerSlots _ hr)
  exact (measurable_of_countable (fun k : ℕ => ((k : ℝ≥0∞)⁻¹))).comp (hr.comp measurable_fst)

omit [MeasurableSpace X] in
theorem slotSplitWeight_count_integral (r : X → ℕ) (x : X) (hx : r x ≠ 0) :
    ∫⁻ j, slotSplitWeight r (x,j) ∂(Measure.count : Measure ℕ) = 1 := by
  have he : (fun j => slotSplitWeight r (x,j)) =
      (Finset.range (r x) : Set ℕ).indicator (fun _ => ((r x : ℝ≥0∞)⁻¹)) := by
    funext j
    by_cases h : j < r x <;> simp [slotSplitWeight,h]
  rw [he,lintegral_indicator_const (Finset.finite_toSet (Finset.range (r x))).measurableSet,
    Measure.count_apply_finset,Finset.card_range]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hx) (ENNReal.natCast_ne_top _)

omit [MeasurableSpace X] in
theorem slotSplitWeight_times_capacity (r : X → ℕ) :
    (fun p : X × ℕ => (r p.1 : ℝ≥0∞)*slotSplitWeight r p) =
      {u : X × ℕ | u.2 < r u.1}.indicator (fun _ => (1 : ℝ≥0∞)) := by
  funext p
  by_cases h : p.2 < r p.1
  · have hr : r p.1 ≠ 0 := Nat.ne_of_gt ((Nat.zero_le p.2).trans_lt h)
    simp only [slotSplitWeight,Set.indicator_of_mem (show p ∈ {u : X × ℕ | u.2 < r u.1} from h)]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast hr) (ENNReal.natCast_ne_top _)
  · simp [slotSplitWeight,h]

/-- Uniform splitting is an exact lifting of each actual fractional
competitor; it preserves its entire original pair law and fits the
genuine counting-slot target budget. -/
theorem integer_slot_uniform_fractional_lift
    (μ : Measure X) (π : Measure (X × X)) [IsFiniteMeasure π] (r : X → ℕ) (hr : Measurable r)
    (hcap : π.map Prod.snd ≤ μ.withDensity (fun x => (r x : ℝ≥0∞))) :
    ∃ κ : Measure (X × (X × ℕ)),
      κ.map (fun p => (p.1,p.2.1)) = π ∧ κ.map Prod.snd ≤ integerSlotMeasure μ r := by
  let down : (X × X) × ℕ → X × ℕ := fun z => (z.1.2,z.2)
  let w := slotSplitWeight r
  let P := (π.prod (Measure.count : Measure ℕ)).withDensity (w ∘ down)
  let up : (X × X) × ℕ → X × (X × ℕ) := fun z => (z.1.1,z.1.2,z.2)
  have hdown : Measurable down := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hup : Measurable up := (measurable_fst.comp measurable_fst).prodMk hdown
  have hw : Measurable w := measurable_slotSplitWeight r hr
  have hrN : Measurable (fun x => (r x : ℝ≥0∞)) := (measurable_of_countable _).comp hr
  have horig : P.map Prod.fst = π := by
    ext U hU
    have hpU : Prod.fst ⁻¹' U = U ×ˢ (univ : Set ℕ) := by ext p; simp
    dsimp only [P]
    rw [Measure.map_apply measurable_fst hU,withDensity_apply _ (measurable_fst hU),
      hpU,← Measure.prod_restrict,Measure.restrict_univ,lintegral_prod _ (hw.comp hdown).aemeasurable]
    have hz : ∀ᵐ x ∂π, r x.2 ≠ 0 := by
      have hζ : MeasurableSet {x | r x = 0} := hr (measurableSet_singleton (0 : ℕ))
      have h0 : (μ.withDensity (fun x => (r x : ℝ≥0∞))) {x | r x = 0} = 0 := by
        rw [withDensity_apply _ hζ]
        have he : (fun x => (r x : ℝ≥0∞)) =ᵐ[μ.restrict {x | r x = 0}] (fun _ => 0) := by
          apply ae_restrict_of_forall_mem hζ
          intro x hx
          have hh : r x = 0 := hx
          simp [hh]
        rw [lintegral_congr_ae he,lintegral_zero]
      have h₀ : π (Prod.snd ⁻¹' {x | r x = 0}) = 0 := by
        rw [← Measure.map_apply measurable_snd hζ]
        exact nonpos_iff_eq_zero.mp ((Measure.le_iff.mp hcap _ hζ).trans_eq h0)
      apply ae_iff.mpr
      have he : {x : X × X | ¬r x.2 ≠ 0} = Prod.snd ⁻¹' {x | r x = 0} := by ext x; exact not_not
      rwa [he]
    have e : (fun x : X × X => ∫⁻ j, (w ∘ down) (x,j) ∂(Measure.count : Measure ℕ)) =ᵐ[π.restrict U] 1 := by
      filter_upwards [hz.filter_mono ae_restrict_le] with x hx
      exact slotSplitWeight_count_integral r x.2 hx
    rw [lintegral_congr_ae e]
    change (∫⁻ _ in U, (1 : ℝ≥0∞) ∂π) = π U
    rw [lintegral_one,Measure.restrict_apply_univ]
  have htarget : P.map down ≤ integerSlotMeasure μ r := by
    dsimp only [P]
    rw [slot_withDensity_map_pullback _ _ _ hdown hw]
    have hd : (π.prod (Measure.count : Measure ℕ)).map down = (π.map Prod.snd).prod Measure.count := by
      change (π.prod Measure.count).map (Prod.map Prod.snd id) = _
      rw [← Measure.map_prod_map π Measure.count measurable_snd measurable_id]
      exact congrArg (fun η => (π.map Prod.snd).prod η) Measure.map_id
    rw [hd]
    apply (slot_withDensity_domination _ _ (Measure.prod_mono hcap (le_refl _)) w).trans
    have hR : Measurable (fun z : X × ℕ => (r z.1 : ℝ≥0∞)) := hrN.comp measurable_fst
    rw [prod_withDensity_left hrN,← withDensity_mul _ hR hw,
      show (fun z : X × ℕ => (r z.1 : ℝ≥0∞))*w =
        {u : X × ℕ | u.2 < r u.1}.indicator (fun _ => (1 : ℝ≥0∞)) from slotSplitWeight_times_capacity r]
    change (μ.prod Measure.count).withDensity
      ({u : X × ℕ | u.2 < r u.1}.indicator (1 : X × ℕ → ℝ≥0∞)) ≤ integerSlotMeasure μ r
    rw [withDensity_indicator_one (measurableSet_integerSlots r hr)]
    exact le_refl _
  refine ⟨P.map up,?_,?_⟩
  · have hf : Measurable (fun p : X × (X × ℕ) => (p.1,p.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    rwa [Measure.map_map hf hup]
  · rwa [Measure.map_map measurable_snd hup]


/-- The support predicate, source budget, and whole original graph law
are preserved simultaneously by physical fractional slotting. -/
theorem integer_slot_lift_supported
    (μ a : Measure X) (π : Measure (X × X)) [IsFiniteMeasure π]
    (r : X → ℕ) (hr : Measurable r) (R : X → X → Prop)
    (hR : ∀ᵐ p ∂π, R p.1 p.2) (ha : π.map Prod.fst ≤ a)
    (hcap : π.map Prod.snd ≤ μ.withDensity (fun x => (r x : ℝ≥0∞))) :
    ∃ κ : Measure (X × (X × ℕ)), IsFiniteMeasure κ ∧
      κ.map (fun p => (p.1,p.2.1)) = π ∧ κ.map Prod.fst ≤ a ∧
      κ.map Prod.snd ≤ integerSlotMeasure μ r ∧
      ∀ᵐ p ∂κ, R p.1 p.2.1 ∧ p.2.2 < r p.2.1 := by
  obtain ⟨κ,hproj,hκ⟩ := integer_slot_uniform_fractional_lift μ π r hr hcap
  let q : X × (X × ℕ) → X × X := fun p => (p.1,p.2.1)
  have hq : Measurable q := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hqcap : κ.map Prod.fst ≤ a := by
    rw [← hproj,Measure.map_map measurable_fst hq] at ha
    exact ha
  have hFin : IsFiniteMeasure κ := ⟨by
    rw [← preimage_univ (f := q),← Measure.map_apply hq MeasurableSet.univ]
    exact hproj ▸ measure_lt_top _ _⟩
  have hR' : ∀ᵐ p ∂κ, R p.1 p.2.1 := by
    rw [← hproj] at hR
    exact ae_of_ae_map hq.aemeasurable hR
  have hAct : ∀ᵐ p ∂integerSlotMeasure μ r, p.2 < r p.1 :=
    ae_restrict_mem (measurableSet_integerSlots r hr)
  have hA' : ∀ᵐ p ∂κ, p.2.2 < r p.2.1 :=
    ae_of_ae_map measurable_snd.aemeasurable (hAct.filter_mono ((Measure.absolutelyContinuous_of_le hκ).ae_le))
  exact ⟨κ,hFin,hproj,hqcap,hκ,hR'.and hA'⟩

end InvariantsUniversality.Transport.Frontier


open Set Filter Function

namespace InvariantsUniversality.Transport.Frontier

variable {X : Type*}

/-- An address is a finite sequence of truth values in a fixed
countable separating algebra. -/
noncomputable def prefixAddress (B : ℕ → Set X) (n : ℕ) (x : X) : Fin n → Bool :=
  open Classical in fun i => if x ∈ B i.val then true else false

/-- A single sufficiently long prefix separates every pair in a finite
injective list. No topological compatibility of the input law is used. -/
theorem finite_positions_separated_by_prefix (B : ℕ → Set X)
    (hsep : ∀ x y : X, x ≠ y → ∃ i, ¬ (x ∈ B i ↔ y ∈ B i))
    {I : Type*} [Finite I] (p : I → X) (hp : Function.Injective p) :
    ∃ n, Function.Injective (fun i => prefixAddress B n (p i)) := by
  classical
  have bound (i j : I) : ∀ᶠ n in atTop, i ≠ j → prefixAddress B n (p i) ≠ prefixAddress B n (p j) := by
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ hn => (hn hij).elim)
    · obtain ⟨m,hm⟩ := hsep (p i) (p j) (fun h => hij (hp h))
      apply eventually_atTop.mpr
      refine ⟨m+1, fun n hn _ hEq => hm ?_⟩
      have h := congrFun hEq ⟨m,lt_of_lt_of_le (Nat.lt_succ_self _) hn⟩
      unfold prefixAddress at h
      by_cases hi : p i ∈ B m <;> by_cases hj : p j ∈ B m <;> simp [hi,hj] at h ⊢
  have he : ∀ᶠ n in atTop, ∀ i j : I, i ≠ j → prefixAddress B n (p i) ≠ prefixAddress B n (p j) :=
    eventually_all.mpr (fun i => eventually_all.mpr (bound i))
  obtain ⟨n,hn⟩ := eventually_atTop.mp he
  exact ⟨n, fun i j h => of_not_not (fun hne => hn n le_rfl i j hne h)⟩

noncomputable def prefixAddressCell {n : ℕ} (B : ℕ → Set X) (v : Fin n → Bool) : Set X :=
  {x | prefixAddress B n x = v}

theorem measurableSet_prefixAddressCell [MeasurableSpace X]
    {n : ℕ} (B : ℕ → Set X) (hB : ∀ i, MeasurableSet (B i)) (v : Fin n → Bool) :
    MeasurableSet (prefixAddressCell B v) := by
  have he : prefixAddressCell B v = ⋂ i : Fin n, if v i then B i.val else (B i.val)ᶜ := by
    ext x
    rw [mem_iInter]
    change (prefixAddress B n x = v) ↔ _
    rw [funext_iff]
    apply forall_congr'
    intro i
    cases v i <;> by_cases hx : x ∈ B i.val <;> simp [prefixAddress,hx]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  by_cases hv : v i = true
  · rw [ite_eq_left hv]; exact hB _
  · rw [ite_eq_right hv]; exact (hB _).compl

theorem different_addresses_disjoint {n : ℕ} (B : ℕ → Set X) :
    Pairwise (Disjoint on (prefixAddressCell (n := n) B)) := by
  intro a b hab
  change Disjoint (prefixAddressCell B a) (prefixAddressCell B b)
  rw [Set.disjoint_left]
  exact fun _ h₁ h₂ => hab (h₁.symm.trans h₂)

end InvariantsUniversality.Transport.Frontier


open Set Function MeasureTheory
open scoped BigOperators ENNReal

namespace InvariantsUniversality.Transport.Frontier

variable {X : Type*} [MeasurableSpace X]

/-- Target multiplicity of the actual first-translator decomposition:
each source slice contributes one copy of the reference on its image. -/
theorem countable_translator_pushforward_density
    (μ : Measure X) (T : X → X) (hT : Measurable T)
    (D : ℕ → Set X) (hD : ∀ i, MeasurableSet (D i)) (hd : Pairwise (Disjoint on D))
    (p : ℕ → X → X) (hp : ∀ i, MeasurableEmbedding (p i))
    (hpres : ∀ i, μ.map (p i) = μ) (hagree : ∀ i x, x ∈ D i → T x = p i x) :
    (μ.restrict (⋃ i, D i)).map T =
      μ.withDensity (∑' i, (p i '' D i).indicator (1 : X → ℝ≥0∞)) := by
  have hν (i : ℕ) : MeasurableSet (p i '' D i) := (hp i).measurableSet_image.mpr (hD i)
  have hmn (i : ℕ) : Measurable ((p i '' D i).indicator (1 : X → ℝ≥0∞)) :=
    measurable_const.indicator (hν i)
  rw [Measure.restrict_iUnion hd hD,Measure.map_sum hT.aemeasurable,withDensity_tsum hmn]
  congr 1
  funext i
  rw [withDensity_indicator_one (hν i)]
  have he : T =ᵐ[μ.restrict (D i)] p i := by
    rw [Filter.EventuallyEq,ae_restrict_iff' (hD i)]
    exact Filter.Eventually.of_forall (hagree i)
  rw [Measure.map_congr he]
  conv_rhs => rw [← hpres i]
  rw [Measure.restrict_map (hp i).measurable (hν i),(hp i).injective.preimage_image]

/-- On a conull set the deterministic multiplicity is bounded by the
integer slot budget whenever the original pushed sublaw was feasible. -/
theorem translator_density_le_slot_budget
    (μ : Measure X) [SigmaFinite μ] (D : ℕ → Set X) (hD : ∀ i, MeasurableSet (D i))
    (r : X → ℕ)
    (hc : μ.withDensity (∑' i, (D i).indicator (1 : X → ℝ≥0∞)) ≤ μ.withDensity (fun x => (r x : ℝ≥0∞))) :
    ∀ᵐ x ∂μ, (∑' i, (D i).indicator (1 : X → ℝ≥0∞) x) ≤ (r x : ℝ≥0∞) := by
  have hm (i : ℕ) : Measurable ((D i).indicator (1 : X → ℝ≥0∞)) := measurable_const.indicator (hD i)
  have he : (∑' i, (D i).indicator (1 : X → ℝ≥0∞)) =
      fun x => ∑' i, (D i).indicator (1 : X → ℝ≥0∞) x :=
    funext (fun x => Pi.tsum_apply (Pi.summable.2 (fun _ => ENNReal.summable)))
  have hMs : Measurable (∑' i, (D i).indicator (1 : X → ℝ≥0∞)) := he ▸ Measurable.tsum hm
  have hA : ∀ᵐ x ∂μ, (∑' i, (D i).indicator (1 : X → ℝ≥0∞)) x ≤ (r x : ℝ≥0∞) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hMs
    intro U hU _
    rw [← withDensity_apply _ hU,← withDensity_apply _ hU]
    exact hc U
  simpa only [Pi.tsum_apply (Pi.summable.2 (fun _ => ENNReal.summable))] using hA

/-- The chosen slot is exactly the number of earlier incoming translators. -/
noncomputable def translatorSlot (D : ℕ → Set X) (i : ℕ) (x : X) : ℕ :=
  open Classical in ((Finset.range i).filter (fun j => x ∈ D j)).card

omit [MeasurableSpace X] in
theorem translatorSlot_strict (D : ℕ → Set X) {i j : ℕ} (hij : i < j) {x : X} (hi : x ∈ D i) :
    translatorSlot D i x < translatorSlot D j x := by
  classical
  unfold translatorSlot
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro a ha
    rw [Finset.mem_filter,Finset.mem_range] at ha ⊢
    exact ⟨ha.1.trans hij,ha.2⟩
  · intro h
    have hh : i ∈ (Finset.range j).filter (fun a => x ∈ D a) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hij,hi⟩
    rw [← h,Finset.mem_filter,Finset.mem_range] at hh
    exact (lt_irrefl _ hh.1)

omit [MeasurableSpace X] in
theorem translatorSlot_active (D : ℕ → Set X) (r : X → ℕ) (i : ℕ) (x : X)
    (hi : x ∈ D i) (hbound : (∑' j, (D j).indicator (1 : X → ℝ≥0∞) x) ≤ (r x : ℝ≥0∞)) :
    translatorSlot D i x < r x := by
  classical
  let F := (Finset.range i).filter (fun j => x ∈ D j)
  have hni : i ∉ F := by simp [F]
  have hsum : (∑ j ∈ insert i F, (D j).indicator (1 : X → ℝ≥0∞) x) =
      ((translatorSlot D i x+1 : ℕ) : ℝ≥0∞) := by
    have he : ∀ j ∈ F, (D j).indicator (1 : X → ℝ≥0∞) x = 1 := by
      intro j hj
      exact indicator_of_mem (Finset.mem_filter.mp hj).2 _
    rw [Finset.sum_insert hni,indicator_of_mem hi,Finset.sum_congr rfl he]
    simp only [Finset.sum_const,nsmul_one,Nat.cast_add,Nat.cast_one]
    rw [add_comm]
    rfl
  have hh := (ENNReal.sum_le_tsum (s := insert i F)).trans hbound
  rw [hsum] at hh
  exact Nat.lt_of_succ_le (by exact_mod_cast hh)


/-- Feasibility against a target with an arbitrary singular component
still bounds the actual translator count by its absolutely continuous
density. The amount of the singular component is not silently used. -/
theorem translator_density_le_rnDeriv
    (μ ν : Measure X) [SigmaFinite μ] [IsFiniteMeasure ν]
    (D : ℕ → Set X) (hD : ∀ i, MeasurableSet (D i))
    (hc : μ.withDensity (∑' i, (D i).indicator (1 : X → ℝ≥0∞)) ≤ ν) :
    ∀ᵐ x ∂μ, (∑' i, (D i).indicator (1 : X → ℝ≥0∞) x) ≤ ν.rnDeriv μ x := by
  let d := ∑' i, (D i).indicator (1 : X → ℝ≥0∞)
  let ξ := μ.withDensity d
  have hm (i : ℕ) : Measurable ((D i).indicator (1 : X → ℝ≥0∞)) := measurable_const.indicator (hD i)
  have he : d = fun x => ∑' i, (D i).indicator (1 : X → ℝ≥0∞) x :=
    funext (fun x => Pi.tsum_apply (Pi.summable.2 (fun _ => ENNReal.summable)))
  have hMs : Measurable d := he ▸ Measurable.tsum hm
  let _ : IsFiniteMeasure ξ := isFiniteMeasure_of_le ν hc
  let _ : IsFiniteMeasure (ν-ξ) := isFiniteMeasure_of_le ν Measure.sub_le
  have hind := Measure.rnDeriv_add ξ (ν-ξ) μ
  have hw := Measure.rnDeriv_withDensity μ hMs
  have hξ : ξ+(ν-ξ) = ν := by
    rw [add_comm,Measure.sub_add_cancel_of_le hc]
  rw [hξ] at hind
  filter_upwards [hind,hw] with x ha hx
  have hh : ξ.rnDeriv μ x = d x := hx
  change ν.rnDeriv μ x = ξ.rnDeriv μ x + (ν-ξ).rnDeriv μ x at ha
  rw [ha,hh,he]
  exact le_self_add

/-- The integer rank is strictly below the floor of the physical target
density, at almost every destination and for every incoming translator. -/
theorem translatorSlot_active_floor
    (μ ν : Measure X) [SigmaFinite μ] [IsFiniteMeasure ν]
    (D : ℕ → Set X) (hD : ∀ i, MeasurableSet (D i))
    (hc : μ.withDensity (∑' i, (D i).indicator (1 : X → ℝ≥0∞)) ≤ ν) :
    ∀ᵐ x ∂μ, ∀ i, x ∈ D i → translatorSlot D i x < ⌊(ν.rnDeriv μ x).toReal⌋₊ := by
  filter_upwards [translator_density_le_rnDeriv μ ν D hD hc,Measure.rnDeriv_lt_top ν μ] with x hx htop
  intro i hi
  classical
  let F := (Finset.range i).filter (fun j => x ∈ D j)
  have hni : i ∉ F := by simp [F]
  have hsum : (∑ j ∈ insert i F, (D j).indicator (1 : X → ℝ≥0∞) x) =
      ((translatorSlot D i x+1 : ℕ) : ℝ≥0∞) := by
    have he : ∀ j ∈ F, (D j).indicator (1 : X → ℝ≥0∞) x = 1 := by
      intro j hj
      exact indicator_of_mem (Finset.mem_filter.mp hj).2 _
    rw [Finset.sum_insert hni,indicator_of_mem hi,Finset.sum_congr rfl he]
    simp only [Finset.sum_const,nsmul_one,Nat.cast_add,Nat.cast_one]
    rw [add_comm]
    rfl
  have hh := (ENNReal.sum_le_tsum (s := insert i F)).trans hx
  rw [hsum] at hh
  apply Nat.lt_of_succ_le
  apply Nat.le_floor
  simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono htop.ne hh


theorem measurable_translatorSlot (D : ℕ → Set X) (hD : ∀ i, MeasurableSet (D i)) (i : ℕ) :
    Measurable (translatorSlot D i) := by
  classical
  induction i with
  | zero =>
    have he : translatorSlot D 0 = fun _ => (0 : ℕ) := by funext x; simp [translatorSlot]
    rw [he]
    exact measurable_const
  | succ i ih =>
    have he : translatorSlot D (i+1) =
      fun x => if x ∈ D i then translatorSlot D i x + 1 else translatorSlot D i x := by
      funext x
      unfold translatorSlot
      rw [Finset.range_add_one,Finset.filter_insert]
      split
      · rw [Finset.card_insert_of_notMem]
        simp
      · rfl
    rw [he]
    exact Measurable.ite (hD i) ((measurable_of_countable (·+1)).comp ih) ih

/-- The translator decomposition is selected by first occurrence,
so stabilizers or repeated members in the given list never duplicate
a source point in the slot accounting. -/
theorem first_translator_partition [MeasurableEq X]
    (T : X → X) (hT : Measurable T) (A : Set X) (hA : MeasurableSet A)
    (p : ℕ → X → X) (hp : ∀ i, Measurable (p i))
    (hcover : ∀ x ∈ A, ∃ i, T x = p i x) :
    ∃ D : ℕ → Set X, (∀ i, MeasurableSet (D i)) ∧ Pairwise (Disjoint on D) ∧
      (⋃ i, D i) = A ∧ ∀ i x, x ∈ D i → T x = p i x := by
  classical
  let D (i : ℕ) := (A ∩ {x | T x = p i x}) \ ⋃ j : Fin i, {x | T x = p j.val x}
  refine ⟨D,fun i => (hA.inter (measurableSet_eq_fun hT (hp i))).diff
    (MeasurableSet.iUnion fun j => measurableSet_eq_fun hT (hp j.val)),?_,?_,fun i x hx => hx.1.2⟩
  · intro i j hij
    change Disjoint (D i) (D j)
    rw [Set.disjoint_left]
    intro x hi hj
    rcases lt_or_gt_of_ne hij with hh | hh
    · exact hj.2 (mem_iUnion.mpr ⟨⟨i,hh⟩,hi.1.2⟩)
    · exact hi.2 (mem_iUnion.mpr ⟨⟨j,hh⟩,hj.1.2⟩)
  · ext x
    constructor
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact hi.1.1
    · intro hx
      let h := hcover x hx
      apply mem_iUnion.mpr
      refine ⟨Nat.find h, ⟨hx,Nat.find_spec h⟩,?_⟩
      intro he
      obtain ⟨j,hj⟩ := mem_iUnion.mp he
      exact not_le_of_gt j.isLt (Nat.find_min' h hj)

end InvariantsUniversality.Transport.Frontier


open Set Function MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Frontier

variable {X Y Z I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

theorem measurable_disjoint_piecewise_with_default [Countable I] [Nonempty I]
    (D : I → Set X) (hD : ∀ i, MeasurableSet (D i)) (hsep : Pairwise (Disjoint on D))
    (t : I → X → Z) (ht : ∀ i, Measurable (t i)) (z : Z) :
    ∃ f : X → Z, Measurable f ∧
      (∀ i x, x ∈ D i → f x = t i x) ∧ (∀ x ∉ ⋃ i, D i, f x = z) := by
  classical
  have he : Pairwise fun i j => EqOn (t i) (t j) (D i ∩ D j) := by
    intro i j hij x hx
    exact (Set.disjoint_left.mp (hsep hij) hx.1 hx.2).elim
  obtain ⟨f,hf,hOn⟩ := exists_measurable_piecewise D hD t ht he
  let F : X → Z := (⋃ i, D i).piecewise f (fun _ => z)
  refine ⟨F,hf.piecewise (MeasurableSet.iUnion hD) measurable_const,?_,?_⟩
  · intro i x hx
    exact (piecewise_eq_of_mem (⋃ j, D j) f _ (mem_iUnion.mpr ⟨i,hx⟩)).trans (hOn i hx)
  · intro x hx
    exact piecewise_eq_of_notMem (⋃ j, D j) f _ hx

/-- Disjoint Borel physical partial charts can be assembled into a
reciprocal matching, including actual source and target capacities.
The prescribed measure law belongs to the charts, not a chosen
optimizer. -/
theorem countable_disjoint_physical_slot_matching [Countable I] [Nonempty I]
    (μ : Measure X) (ν : Measure Y)
    (D : I → Set X) (hD : ∀ i, MeasurableSet (D i)) (hDsep : Pairwise (Disjoint on D))
    (t : I → X → Y) (ht : ∀ i, MeasurableEmbedding (t i))
    (hCsep : Pairwise (Disjoint on fun i => t i '' D i))
    (hMeasure : ∀ i, (μ.restrict (D i)).map (t i) = ν.restrict (t i '' D i)) :
    ∃ f : X → Y ⊕ Unit, ∃ g : Y → X ⊕ Unit,
      Measurable f ∧ Measurable g ∧ (∀ x y, f x = .inl y ↔ g y = .inl x) ∧
      (∀ x y, f x = .inl y ↔ ∃ i, x ∈ D i ∧ t i x = y) ∧
      (∀ U : Set Y, MeasurableSet U → μ (f ⁻¹' (Sum.inl '' U)) ≤ ν U) ∧
      (∀ V : Set X, MeasurableSet V → ν (g ⁻¹' (Sum.inl '' V)) ≤ μ V) := by
  classical
  let C (i : I) := t i '' D i
  let inv (i : I) : Y → X ⊕ Unit := extend (t i) Sum.inl (fun _ => Sum.inr ())
  have hinv (i : I) : Measurable (inv i) := (ht i).measurable_extend measurable_inl measurable_const
  have hi (i : I) (x : X) : inv i (t i x) = .inl x := (ht i).injective.extend_apply _ _ _
  have hC (i : I) : MeasurableSet (C i) := (ht i).measurableSet_image.mpr (hD i)
  obtain ⟨f,hf,hfOn,hfOut⟩ := measurable_disjoint_piecewise_with_default D hD hDsep
    (fun i x => Sum.inl (t i x)) (fun i => measurable_inl.comp (ht i).measurable) (Sum.inr ())
  obtain ⟨g,hg,hgOn,hgOut⟩ := measurable_disjoint_piecewise_with_default C hC hCsep inv hinv (Sum.inr ())
  have hfg (x : X) (y : Y) : f x = .inl y ↔ ∃ i, x ∈ D i ∧ t i x = y := by
    constructor
    · intro h
      by_cases hx : x ∈ ⋃ i, D i
      · obtain ⟨i,hi'⟩ := mem_iUnion.mp hx
        rw [hfOn i x hi'] at h
        exact ⟨i,hi',Sum.inl.inj h⟩
      · rw [hfOut x hx] at h
        contradiction
    · rintro ⟨i,hi',rfl⟩
      exact hfOn i x hi'
  have hgg (x : X) (y : Y) : g y = .inl x ↔ ∃ i, x ∈ D i ∧ t i x = y := by
    constructor
    · intro h
      by_cases hy : y ∈ ⋃ i, C i
      · obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hy
        rw [hgOn i _ ⟨z,hz,rfl⟩,hi] at h
        cases h
        exact ⟨i,hz,rfl⟩
      · rw [hgOut y hy] at h
        contradiction
    · rintro ⟨i,hi',rfl⟩
      exact (hgOn i _ ⟨x,hi',rfl⟩).trans (hi i x)
  refine ⟨f,g,hf,hg,fun x y => (hfg x y).trans (hgg x y).symm,hfg,?_,?_⟩
  · intro U hU
    have h₁ : f ⁻¹' (Sum.inl '' U) = ⋃ i, D i ∩ t i ⁻¹' U := by
      ext x
      constructor
      · rintro ⟨y,hy,he⟩
        obtain ⟨i,hxi,hh⟩ := (hfg x y).mp he.symm
        exact mem_iUnion.mpr ⟨i,hxi,show t i x ∈ U by rwa [hh]⟩
      · intro hx
        obtain ⟨i,hxi,hy⟩ := mem_iUnion.mp hx
        exact ⟨t i x,hy,((hfg x _).mpr ⟨i,hxi,rfl⟩).symm⟩
    have hd : Pairwise (Disjoint on fun i => D i ∩ t i ⁻¹' U) :=
      fun i j hij => (hDsep hij).mono inter_subset_left inter_subset_left
    rw [h₁,measure_iUnion hd (fun i => (hD i).inter ((ht i).measurable hU))]
    calc
      _ = ∑' i, ν (U ∩ C i) := tsum_congr fun i => by
        rw [inter_comm,← Measure.restrict_apply ((ht i).measurable hU),
          ← Measure.map_apply (ht i).measurable hU, hMeasure, Measure.restrict_apply hU]
      _ = ν (⋃ i, U ∩ C i) := (measure_iUnion
        (fun i j hij => (hCsep hij).mono inter_subset_right inter_subset_right) (fun i => hU.inter (hC i))).symm
      _ ≤ _ := measure_mono (iUnion_subset fun _ => inter_subset_left)
  · intro V hV
    have h₁ : g ⁻¹' (Sum.inl '' V) = ⋃ i, t i '' (D i ∩ V) := by
      ext y
      constructor
      · rintro ⟨x,hx,he⟩
        obtain ⟨i,hxi,hh⟩ := (hgg x y).mp he.symm
        exact mem_iUnion.mpr ⟨i,x,⟨hxi,hx⟩,hh⟩
      · intro hy
        obtain ⟨i,x,⟨hxi,hx⟩,hh⟩ := mem_iUnion.mp hy
        exact ⟨x,hx,((hgg x _).mpr ⟨i,hxi,hh⟩).symm⟩
    have hd : Pairwise (Disjoint on fun i => t i '' (D i ∩ V)) :=
      fun i j hij => (hCsep hij).mono (image_mono inter_subset_left) (image_mono inter_subset_left)
    rw [h₁,measure_iUnion hd (fun i => (ht i).measurableSet_image.mpr ((hD i).inter hV))]
    calc
      _ = ∑' i, μ (D i ∩ V) := tsum_congr fun i => by
        have he := congrArg (fun m : Measure Y => m (t i '' (D i ∩ V))) (hMeasure i)
        rw [Measure.map_apply (ht i).measurable ((ht i).measurableSet_image.mpr ((hD i).inter hV)),
          (ht i).injective.preimage_image, Measure.restrict_apply ((hD i).inter hV),
          Measure.restrict_eq_self ν (image_mono inter_subset_left)] at he
        convert he.symm using 2
        exact (inter_eq_left.mpr inter_subset_left).symm
      _ = μ (⋃ i, D i ∩ V) := (measure_iUnion
        (fun i j hij => (hDsep hij).mono inter_subset_left inter_subset_left) (fun i => (hD i).inter hV)).symm
      _ ≤ _ := measure_mono (iUnion_subset fun _ => inter_subset_right)

end InvariantsUniversality.Transport.Frontier


open Set Function MeasureTheory
open scoped ENNReal BigOperators

namespace InvariantsUniversality.Transport.Frontier

variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]

/-- Exact initial slot encoding for a feasible partial map which has
countably many physical translators. The original map is retained
almost everywhere on its domain, even against a target with a singular
part. Null trimming is explicit in the conclusion. -/
theorem countable_translator_map_initial_slots
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (A : Set X) (hA : MeasurableSet A) (T : X → X) (hT : Measurable T)
    (p : ℕ → X → X) (hp : ∀ i, MeasurableEmbedding (p i)) (hpres : ∀ i, μ.map (p i) = μ)
    (hcovered : ∀ x ∈ A, ∃ i, T x = p i x) (hcap : (μ.restrict A).map T ≤ ν) :
    let r := fun x => ⌊(ν.rnDeriv μ x).toReal⌋₊
    let τ := integerSlotMeasure μ r
    ∃ f : X → (X × ℕ) ⊕ Unit, ∃ g : X × ℕ → X ⊕ Unit,
      Measurable f ∧ Measurable g ∧
      (∀ x y, f x = .inl y ↔ g y = .inl x) ∧
      (∀ x y, f x = .inl y → x ∈ A ∧ y.1 = T x ∧ y.2 < r y.1) ∧
      (∀ᵐ x ∂μ, x ∈ A → ∃ j, f x = .inl (T x,j)) ∧
      (∀ U : Set (X × ℕ), MeasurableSet U → μ (f ⁻¹' (Sum.inl '' U)) ≤ τ U) ∧
      (∀ V : Set X, MeasurableSet V → τ (g ⁻¹' (Sum.inl '' V)) ≤ μ V) := by
  classical
  let r := fun x => ⌊(ν.rnDeriv μ x).toReal⌋₊
  let τ := integerSlotMeasure μ r
  obtain ⟨D,hD,hDs,hDU,hDT⟩ := first_translator_partition T hT A hA p (fun i => (hp i).measurable) hcovered
  let B (i : ℕ) := p i '' D i
  have hB (i : ℕ) : MeasurableSet (B i) := (hp i).measurableSet_image.mpr (hD i)
  have hν : μ.withDensity (∑' i, (B i).indicator (1 : X → ℝ≥0∞)) ≤ ν := by
    rw [← countable_translator_pushforward_density μ T hT D hD hDs p hp hpres hDT,hDU]
    exact hcap
  have hslot (i : ℕ) : ∀ᵐ x ∂μ, ∀ i', p i x ∈ B i' → translatorSlot B i' (p i x) < r (p i x) := by
    have he : ∀ᵐ y ∂μ.map (p i), ∀ j, y ∈ B j → translatorSlot B j y < r y := by
      rw [hpres i]
      exact translatorSlot_active_floor μ ν B hB hν
    exact ae_of_ae_map (hp i).measurable.aemeasurable he
  have hGood : ∀ᵐ x ∂μ, ∀ i, x ∈ D i → translatorSlot B i (p i x) < r (p i x) := by
    filter_upwards [ae_all_iff.mpr hslot] with x hx i hi
    exact hx i i ⟨x,hi,rfl⟩
  have hr : Measurable r := by
    apply measurable_to_countable
    intro z
    let n := r z
    have he : r ⁻¹' ({n} : Set ℕ) =
        {x | (n : ℝ) ≤ (ν.rnDeriv μ x).toReal} ∩ {x | (ν.rnDeriv μ x).toReal < (n : ℝ)+1} := by
      ext x
      exact Nat.floor_eq_iff ENNReal.toReal_nonneg
    change MeasurableSet (r ⁻¹' ({n} : Set ℕ))
    rw [he]
    exact (measurableSet_le measurable_const (ν.measurable_rnDeriv μ).ennreal_toReal).inter
      (measurableSet_lt (ν.measurable_rnDeriv μ).ennreal_toReal measurable_const)
  let C (v : ℕ × ℕ) : Set X := D v.1 ∩ {x | translatorSlot B v.1 (p v.1 x) = v.2} ∩ {x | v.2 < r (p v.1 x)}
  let q (v : ℕ × ℕ) (x : X) := (p v.1 x,v.2)
  have hCm (v : ℕ × ℕ) : MeasurableSet (C v) :=
    ((hD v.1).inter (measurableSet_eq_fun ((measurable_translatorSlot B hB v.1).comp (hp v.1).measurable)
      measurable_const)).inter (measurableSet_lt measurable_const (hr.comp (hp v.1).measurable))
  have hqm (v : ℕ × ℕ) : MeasurableEmbedding (q v) := (hp v.1).prodMk_right v.2
  have hCs : Pairwise (Disjoint on C) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ hd
    change Disjoint (C (i,j)) (C (i',j'))
    rw [Set.disjoint_left]
    intro x hx hx'
    by_cases h : i = i'
    · subst i'
      exact hd (Prod.ext rfl (hx.1.2.symm.trans hx'.1.2))
    · exact Set.disjoint_left.mp (hDs h) hx.1.1 hx'.1.1
  have hqs : Pairwise (Disjoint on fun i => q i '' C i) := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ hd
    change Disjoint (q (i,j) '' C (i,j)) (q (i',j') '' C (i',j'))
    rw [Set.disjoint_left]
    rintro y ⟨x,hx,he⟩ ⟨x',hx',he'⟩
    have hval : (p i x,j) = (p i' x',j') := he.trans he'.symm
    have hbase : p i x = p i' x' := congrArg Prod.fst hval
    have hindex : j = j' := congrArg Prod.snd hval
    have hxB : p i x ∈ B i := ⟨x,hx.1.1,rfl⟩
    have hxB' : p i' x' ∈ B i' := ⟨x',hx'.1.1,rfl⟩
    have htr' : translatorSlot B i' (p i' x') = j' := hx'.1.2
    rw [← hbase] at htr'
    have htr : translatorSlot B i (p i x) = j := hx.1.2
    have hEq := htr.trans (hindex.trans htr'.symm)
    rcases lt_trichotomy i i' with hl | heq | hg
    · exact (translatorSlot_strict B hl hxB).ne hEq
    · exact hd (Prod.ext heq hindex)
    · exact (translatorSlot_strict B hg (hbase.symm ▸ hxB')).ne hEq.symm
  have hcl (v : ℕ × ℕ) : (μ.restrict (C v)).map (q v) = τ.restrict (q v '' C v) :=
    (integerSlotMeasure_local_image μ r (p v.1) (hp v.1) (hpres v.1) v.2 (C v)
      (hCm v) (fun x hx => hx.2)).symm
  obtain ⟨f,g,hf,hg,hpair,hcode,hfc,hgc⟩ := countable_disjoint_physical_slot_matching μ τ C hCm hCs q hqm hqs hcl
  refine ⟨f,g,hf,hg,hpair,?_,?_,hfc,hgc⟩
  · intro x y hxy
    obtain ⟨⟨i,j⟩,hx,hh⟩ := (hcode x y).mp hxy
    have ha : x ∈ A := by
      rw [← hDU]
      exact mem_iUnion.mpr ⟨i,hx.1.1⟩
    have hAct : (q (i,j) x).2 < r (q (i,j) x).1 := hx.2
    rw [hh] at hAct
    exact ⟨ha,(congrArg Prod.fst hh).symm.trans (hDT i x hx.1.1).symm,hAct⟩
  · filter_upwards [hGood] with x hx hAx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hDU.symm ▸ hAx)
    let j := translatorSlot B i (p i x)
    have hC : x ∈ C (i,j) := ⟨⟨hi,rfl⟩,hx i hi⟩
    exact ⟨j,(hcode x _).mpr ⟨(i,j),hC,Prod.ext (hDT i x hi).symm rfl⟩⟩

end InvariantsUniversality.Transport.Frontier


open Set MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Frontier

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Countable I]

/-- Countable physical edge charts permit simultaneous deletion of
exceptional null vertices on both sides. The remaining two vertex sets
are invariant along every allowed edge, not just along an old matching. -/
theorem countable_edge_charts_conull_core
    (μ : Measure X) (ν : Measure Y)
    (T : I → X → Y) (D : I → Set X) (hT : ∀ i, MeasurableEmbedding (T i))
    (hD : ∀ i, MeasurableSet (D i))
    (hLaw : ∀ i, (μ.restrict (D i)).map (T i) = ν.restrict (T i '' D i))
    (U : Set X) (V : Set Y) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hμ : ∀ᵐ x ∂μ, x ∈ U) (hν : ∀ᵐ y ∂ν, y ∈ V) :
    ∃ U' : Set X, ∃ V' : Set Y,
      MeasurableSet U' ∧ MeasurableSet V' ∧
      (∀ᵐ x ∂μ, x ∈ U') ∧ (∀ᵐ y ∂ν, y ∈ V') ∧ U' ⊆ U ∧ V' ⊆ V ∧
      ∀ i x, x ∈ D i → (x ∈ U' ↔ T i x ∈ V') := by
  have backward_null (V₀ : Set Y) (hV₀ : MeasurableSet V₀) (hz : ν V₀ = 0) (i : I) :
      μ (D i ∩ T i ⁻¹' V₀) = 0 := by
    have h := congrArg (fun m : Measure Y => m V₀) (hLaw i)
    rw [Measure.map_apply (hT i).measurable hV₀, Measure.restrict_apply ((hT i).measurable hV₀),
      Measure.restrict_apply hV₀] at h
    rw [inter_comm,h]
    exact measure_mono_null inter_subset_left hz
  have forward_null (U₀ : Set X) (hU₀ : MeasurableSet U₀) (hz : μ U₀ = 0) (i : I) :
      ν (T i '' (D i ∩ U₀)) = 0 := by
    have hUm : MeasurableSet (T i '' (D i ∩ U₀)) := (hT i).measurableSet_image.mpr ((hD i).inter hU₀)
    have h := congrArg (fun m : Measure Y => m (T i '' (D i ∩ U₀))) (hLaw i)
    rw [Measure.map_apply (hT i).measurable hUm,(hT i).injective.preimage_image,
      Measure.restrict_apply ((hD i).inter hU₀),
      Measure.restrict_eq_self ν (image_mono inter_subset_left)] at h
    rw [← h]
    exact measure_mono_null (inter_subset_left.trans inter_subset_right) hz
  let next (P : Set X × Set Y) : Set X × Set Y :=
    (P.1 ∪ ⋃ i, D i ∩ T i ⁻¹' P.2, P.2 ∪ ⋃ i, T i '' (D i ∩ P.1))
  let bad : ℕ → Set X × Set Y := Nat.rec (Uᶜ,Vᶜ) (fun _ P => next P)
  have hB (n : ℕ) : MeasurableSet (bad n).1 ∧ MeasurableSet (bad n).2 ∧
      μ (bad n).1 = 0 ∧ ν (bad n).2 = 0 := by
    induction n with
    | zero => exact ⟨hU.compl,hV.compl,ae_iff.mp hμ,ae_iff.mp hν⟩
    | succ n ih =>
      change MeasurableSet ((bad n).1 ∪ ⋃ i, D i ∩ T i ⁻¹' (bad n).2) ∧
        MeasurableSet ((bad n).2 ∪ ⋃ i, T i '' (D i ∩ (bad n).1)) ∧
        μ ((bad n).1 ∪ ⋃ i, D i ∩ T i ⁻¹' (bad n).2) = 0 ∧
        ν ((bad n).2 ∪ ⋃ i, T i '' (D i ∩ (bad n).1)) = 0
      exact ⟨ih.1.union (MeasurableSet.iUnion (fun i => (hD i).inter ((hT i).measurable ih.2.1))),
        ih.2.1.union (MeasurableSet.iUnion (fun i => (hT i).measurableSet_image.mpr ((hD i).inter ih.1))),
        measure_union_null ih.2.2.1 (measure_iUnion_null (fun i => backward_null _ ih.2.1 ih.2.2.2 i)),
        measure_union_null ih.2.2.2 (measure_iUnion_null (fun i => forward_null _ ih.1 ih.2.2.1 i))⟩
  let A := ⋃ n : ℕ, (bad n).1
  let B := ⋃ n : ℕ, (bad n).2
  have hAn : μ A = 0 := measure_iUnion_null fun n => (hB n).2.2.1
  have hBn : ν B = 0 := measure_iUnion_null fun n => (hB n).2.2.2
  refine ⟨Aᶜ,Bᶜ,(MeasurableSet.iUnion (fun i => (hB i).1)).compl,
    (MeasurableSet.iUnion (fun i => (hB i).2.1)).compl,?_,?_,?_,?_,?_⟩
  · exact ae_iff.mpr (show μ {x | x ∉ Aᶜ} = 0 by simpa using hAn)
  · exact ae_iff.mpr (show ν {y | y ∉ Bᶜ} = 0 by simpa using hBn)
  · apply compl_subset_comm.mp
    exact subset_iUnion (fun n => (bad n).1) 0
  · apply compl_subset_comm.mp
    exact subset_iUnion (fun n => (bad n).2) 0
  · intro i x hx
    constructor
    · intro hxA hxB
      obtain ⟨n,hn⟩ := mem_iUnion.mp hxB
      apply hxA
      exact mem_iUnion.mpr ⟨n+1,Or.inr (mem_iUnion.mpr ⟨i,hx,hn⟩)⟩
    · intro hxB hxA
      obtain ⟨n,hn⟩ := mem_iUnion.mp hxA
      apply hxB
      exact mem_iUnion.mpr ⟨n+1,Or.inr (mem_iUnion.mpr ⟨i,x,⟨hx,hn⟩,rfl⟩)⟩

end InvariantsUniversality.Transport.Frontier

#print axioms InvariantsUniversality.Transport.Frontier.stable_sweep_from_bounded_gain
#print axioms InvariantsUniversality.Transport.Frontier.stable_sweep_partial_bijection
#print axioms InvariantsUniversality.Transport.Frontier.no_stable_short_augmenting_path
#print axioms InvariantsUniversality.Transport.Frontier.orbit_invariant_conull_core
#print axioms InvariantsUniversality.Transport.Frontier.alternating_cut_bound_of_no_reachable_free_slot
#print axioms InvariantsUniversality.Transport.Frontier.reachable_free_slot_yields_path
#print axioms InvariantsUniversality.Transport.Frontier.simultaneous_augmenting_flip
#print axioms InvariantsUniversality.Transport.Frontier.simultaneous_flip_cost
#print axioms InvariantsUniversality.Transport.Frontier.simultaneous_flip_target_cap
#print axioms InvariantsUniversality.Transport.Frontier.simultaneous_flip_reverse_cap
#print axioms InvariantsUniversality.Transport.Frontier.one_disjoint_path_type_two_sided
#print axioms InvariantsUniversality.Transport.Frontier.stable_sweep_graph_price
#print axioms InvariantsUniversality.Transport.Frontier.slot_graph_projection_contracts_full_variation
#print axioms InvariantsUniversality.Transport.Frontier.integerSlotMeasure_local_image
#print axioms InvariantsUniversality.Transport.Frontier.integerSlotMeasure_total
#print axioms InvariantsUniversality.Transport.Frontier.integer_slot_lift_supported
#print axioms InvariantsUniversality.Transport.Frontier.finite_positions_separated_by_prefix
#print axioms InvariantsUniversality.Transport.Frontier.translatorSlot_active_floor
#print axioms InvariantsUniversality.Transport.Frontier.countable_disjoint_physical_slot_matching
#print axioms InvariantsUniversality.Transport.Frontier.countable_translator_map_initial_slots
#print axioms InvariantsUniversality.Transport.Frontier.countable_edge_charts_conull_core



open Set MeasureTheory Filter Function
open scoped ENNReal BigOperators

namespace InvariantsUniversality.Transport.Frontier

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem slotGraph_target_apply (μ : Measure X) (f : X → Y ⊕ Unit) (hf : Measurable f)
    (U : Set (Y ⊕ Unit)) (hU : MeasurableSet U) :
    (slotGraph μ f).map Prod.snd U = μ (f ⁻¹' (U ∩ (Sum.inl '' univ))) := by
  have hm : Measurable (fun x : X => (x,f x)) := measurable_id.prodMk hf
  rw [slotGraph,Measure.map_map measurable_snd hm]
  change ((μ.restrict (f ⁻¹' (Sum.inl '' univ))).map f) U = _
  rw [Measure.map_apply hf hU,Measure.restrict_apply (hf hU),preimage_inter]

theorem slotGraph_target_cap_iff (μ : Measure X) (ν : Measure Y) (f : X → Y ⊕ Unit) (hf : Measurable f) :
    (slotGraph μ f).map Prod.snd ≤ ν.map Sum.inl ↔
      ∀ U : Set Y, MeasurableSet U → μ (f ⁻¹' (Sum.inl '' U)) ≤ ν U := by
  constructor
  · intro h U hU
    have hh := h (Sum.inl '' U)
    rw [slotGraph_target_apply μ f hf _ hU.inl_image,
      inter_eq_left.mpr (image_mono (subset_univ U)),Measure.map_apply measurable_inl hU.inl_image,
      Sum.inl_injective.preimage_image] at hh
    exact hh
  · intro h
    apply Measure.le_iff.mpr
    intro V hV
    rw [slotGraph_target_apply μ f hf V hV,Measure.map_apply measurable_inl hV,
      image_univ,← image_preimage_eq_inter_range]
    exact h _ (measurable_inl hV)

structure SlotMatchState (μ : Measure X) (ν : Measure Y) (Allowed : X → Y → Prop) where
  left : X → Y ⊕ Unit
  right : Y → X ⊕ Unit
  leftM : Measurable left
  rightM : Measurable right
  reciprocal : ∀ x y, left x = .inl y ↔ right y = .inl x
  safe : ∀ x y, left x = .inl y → Allowed x y
  leftCap : (slotGraph μ left).map Prod.snd ≤ ν.map Sum.inl
  rightCap : (slotGraph ν right).map Prod.snd ≤ μ.map Sum.inl

noncomputable def SlotMatchState.mass {μ : Measure X} {ν : Measure Y} {Allowed : X → Y → Prop}
    (M : SlotMatchState μ ν Allowed) : ℝ := (slotGraph μ M.left).real univ

structure SlotPathType (μ : Measure X) (ν : Measure Y) (Allowed : X → Y → Prop) (K : ℕ) where
  order : ℕ
  sizeBound : order ≤ K
  D : Set X
  Dm : MeasurableSet D
  L : Fin (order+1) → X → X
  R : Fin (order+1) → X → Y
  Lm : ∀ i, MeasurableEmbedding (L i)
  Rm : ∀ i, MeasurableEmbedding (R i)
  Lsep : Pairwise (Disjoint on fun i => L i '' D)
  Rsep : Pairwise (Disjoint on fun i => R i '' D)
  Llaw : ∀ i A, MeasurableSet A → A ⊆ D → μ.restrict (L i '' A) = (μ.restrict A).map (L i)
  Rlaw : ∀ i A, MeasurableSet A → A ⊆ D → ν.restrict (R i '' A) = (μ.restrict A).map (R i)
  legal : ∀ x ∈ D, ∀ i, Allowed (L i x) (R i x)

def SlotPathType.starts {μ : Measure X} {ν : Measure Y} {Allowed : X → Y → Prop} {K : ℕ}
    (q : SlotPathType μ ν Allowed K) (M : SlotMatchState μ ν Allowed) : Set X :=
  currentPathStarts q.order q.D q.L q.R M.left M.right

structure SlotStep {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {Allowed : X → Y → Prop} {K : ℕ}
    (q : SlotPathType μ ν Allowed K) (M N : SlotMatchState μ ν Allowed) : Prop where
  gain : N.mass = M.mass + μ.real (q.starts M)
  expands : ∀ x, (∃ y, M.left x = .inl y) → ∃ y, N.left x = .inl y
  fills : ∀ x ∈ q.starts M, ∀ i, N.left (q.L i x) = .inl (q.R i x)
  leftChange : μ.real {x | N.left x ≠ M.left x} ≤ ((K : ℝ)+1)*(N.mass-M.mass)
  rightChange : ν.real {y | N.right y ≠ M.right y} ≤ ((K : ℝ)+1)*(N.mass-M.mass)
  price : ((slotGraph μ N.left).toSignedMeasure-(slotGraph μ M.left).toSignedMeasure).totalVariation.real univ
    ≤ (2*(K : ℝ)+1)*(N.mass-M.mass)

theorem exists_physical_slot_step [MeasurableEq (X ⊕ Unit)] [MeasurableEq (Y ⊕ Unit)]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {Allowed : X → Y → Prop} {K : ℕ} (q : SlotPathType μ ν Allowed K) (M : SlotMatchState μ ν Allowed) :
    ∃ N : SlotMatchState μ ν Allowed, SlotStep q M N := by
  obtain ⟨F,G,hF,hG,hpair,hnew,hFout,_,hdom,hcap,hrev,hCL,hCR,hgain,hcost⟩ :=
    one_disjoint_path_type_two_sided q.order μ ν q.D q.Dm q.L q.R q.Lm q.Rm q.Lsep q.Rsep
      q.Llaw q.Rlaw M.left M.right M.leftM M.rightM M.reciprocal M.leftCap M.rightCap
  let A := q.starts M
  have hsafe (x : X) (y : Y) (h : F x = .inl y) : Allowed x y := by
    by_cases hx : x ∈ ⋃ i, q.L i '' A
    · obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hx
      rw [(hnew z hz i).1] at h
      cases h
      exact q.legal z hz.1 i
    · rw [hFout x hx] at h
      exact M.safe x y h
  let N : SlotMatchState μ ν Allowed := ⟨F,G,hF,hG,hpair,hsafe,hcap,hrev⟩
  have hGain : N.mass = M.mass + μ.real A := hgain
  have hδ : N.mass-M.mass = μ.real A := by linarith
  have ha : 0 ≤ μ.real A := ENNReal.toReal_nonneg
  have hk : (q.order : ℝ) ≤ K := by exact_mod_cast q.sizeBound
  refine ⟨N,⟨hGain,?_,fun x hx i => (hnew x hx i).1,?_,?_,?_⟩⟩
  · intro x hx
    have he : x ∈ {x | ∃ y, F x = .inl y} := by
      rw [hdom]
      exact Or.inl hx
    exact he
  · rw [hδ]
    exact hCL.trans (mul_le_mul_of_nonneg_right (by linarith) ha)
  · rw [hδ]
    exact hCR.trans (mul_le_mul_of_nonneg_right (by linarith) ha)
  · rw [hδ]
    exact hcost.trans (mul_le_mul_of_nonneg_right (by linarith) ha)

noncomputable def runPhysicalSlotSweep [MeasurableEq (X ⊕ Unit)] [MeasurableEq (Y ⊕ Unit)]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {Allowed : X → Y → Prop} {K : ℕ} (bank : ℕ → SlotPathType μ ν Allowed K)
    (seed : SlotMatchState μ ν Allowed) : ℕ → SlotMatchState μ ν Allowed
  | 0 => seed
  | n+1 => Classical.choose (exists_physical_slot_step (bank (slotSweepType n)) (runPhysicalSlotSweep bank seed n))

theorem runPhysicalSlotSweep_step [MeasurableEq (X ⊕ Unit)] [MeasurableEq (Y ⊕ Unit)]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {Allowed : X → Y → Prop} {K : ℕ} (bank : ℕ → SlotPathType μ ν Allowed K)
    (seed : SlotMatchState μ ν Allowed) (n : ℕ) :
    SlotStep (bank (slotSweepType n)) (runPhysicalSlotSweep bank seed n) (runPhysicalSlotSweep bank seed (n+1)) :=
  Classical.choose_spec (exists_physical_slot_step _ _)

end InvariantsUniversality.Transport.Frontier


open Set MeasureTheory Filter Function
open scoped ENNReal BigOperators

namespace InvariantsUniversality.Transport.Frontier

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Completeness means every actual finite injective legal path is
read on one type, at one actual start. All members of the bank have
physical image laws; this is not a family of arbitrary classifiers. -/
def SlotPathBankComplete {μ : Measure X} {ν : Measure Y} {Allowed : X → Y → Prop} {K : ℕ}
    (bank : ℕ → SlotPathType μ ν Allowed K) : Prop :=
  ∀ k ≤ K, ∀ (L : Fin (k+1) → X) (R : Fin (k+1) → Y),
    Injective L → Injective R → (∀ i, Allowed (L i) (R i)) →
    (∀ i : Fin k, Allowed (L i.succ) (R i.castSucc)) →
    ∃ t : ℕ, ∃ h : (bank t).order = k, ∃ x ∈ (bank t).D,
      (∀ i, (bank t).L i x = L (Fin.cast (congrArg (·+1) h) i)) ∧
      (∀ i, (bank t).R i x = R (Fin.cast (congrArg (·+1) h) i))

theorem measurable_conull_subpredicate (μ : Measure X) (P : X → Prop) (hP : ∀ᵐ x ∂μ, P x) :
    ∃ S : Set X, MeasurableSet S ∧ (∀ᵐ x ∂μ, x ∈ S) ∧ ∀ x ∈ S, P x := by
  classical
  let A := {x | ¬ P x}
  let S := (toMeasurable μ A)ᶜ
  refine ⟨S,(measurableSet_toMeasurable μ A).compl,?_,?_⟩
  · apply ae_iff.mpr
    have hE : {x | x ∉ S} = toMeasurable μ A := by ext x; simp [S]
    rw [hE,measure_toMeasurable]
    exact ae_iff.mp hP
  · intro x hx
    by_contra h
    exact hx (subset_toMeasurable μ A h)

/-- The actual countable-type matching frontier. Fixed physical
chart laws and a complete type bank are the only structural inputs.
All fractional competitors are compared at once after one sweep. -/
theorem physical_countable_slot_frontier [MeasurableEq (X ⊕ Unit)] [MeasurableEq (Y ⊕ Unit)]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (Allowed : X → Y → Prop) (K : ℕ)
    (T : ℕ → X → Y) (D : ℕ → Set X) (hT : ∀ i, MeasurableEmbedding (T i))
    (hD : ∀ i, MeasurableSet (D i))
    (hLaw : ∀ i, (μ.restrict (D i)).map (T i) = ν.restrict (T i '' D i))
    (hAllowed : ∀ x y, Allowed x y ↔ ∃ i, x ∈ D i ∧ T i x = y)
    (bank : ℕ → SlotPathType μ ν Allowed K) (complete : SlotPathBankComplete bank)
    (seed : SlotMatchState μ ν Allowed) :
    ∃ M : SlotMatchState μ ν Allowed,
      seed.mass ≤ M.mass ∧
      (∀ᵐ x ∂μ, (∃ y, seed.left x = .inl y) → ∃ y, M.left x = .inl y) ∧
      ((slotGraph μ M.left).toSignedMeasure-(slotGraph μ seed.left).toSignedMeasure).totalVariation.real univ
        ≤ (2*(K : ℝ)+1)*(M.mass-seed.mass) ∧
      ∀ (π : Measure (X × Y)) [IsFiniteMeasure π],
        (∀ᵐ p ∂π, Allowed p.1 p.2) → π.map Prod.fst ≤ μ → π.map Prod.snd ≤ ν →
        (π.real univ-M.mass)*((K : ℝ)+1) ≤ M.mass := by
  classical
  let S := runPhysicalSlotSweep bank seed
  let f (n : ℕ) := (S n).left
  let g (n : ℕ) := (S n).right
  have hSM (n : ℕ) : SlotStep (bank (slotSweepType n)) (S n) (S (n+1)) := runPhysicalSlotSweep_step bank seed n
  have hf (n : ℕ) : Measurable (f n) := (S n).leftM
  have hg (n : ℕ) : Measurable (g n) := (S n).rightM
  have hfs (n : ℕ) : MeasurableSet {x | f (n+1) x ≠ f n x} := (measurableSet_eq_fun (hf (n+1)) (hf n)).compl
  have hgs (n : ℕ) : MeasurableSet {y | g (n+1) y ≠ g n y} := (measurableSet_eq_fun (hg (n+1)) (hg n)).compl
  have hfCap (n : ℕ) := (slotGraph_target_cap_iff μ ν (f n) (hf n)).mp (S n).leftCap
  have hgCap (n : ℕ) := (slotGraph_target_cap_iff ν μ (g n) (hg n)).mp (S n).rightCap
  have hMass (n : ℕ) : (S n).mass ≤ μ.real univ := slotGraph_real_mass_le μ (f n) (hf n)
  have hsL := sum_changed_regions_le_gain μ (fun n => {x | f (n+1) x ≠ f n x})
    (fun n => (S n).mass) (μ.real univ) ((K : ℝ)+1) hMass (by positivity) (fun n => (hSM n).leftChange)
  have hsR := sum_changed_regions_le_gain ν (fun n => {y | g (n+1) y ≠ g n y})
    (fun n => (S n).mass) (μ.real univ) ((K : ℝ)+1) hMass (by positivity) (fun n => (hSM n).rightChange)
  obtain ⟨F,G,hF,hG,hPair,hFa,hGa,hFC,hGC⟩ := stable_sweep_partial_bijection μ ν f g hf hg hfs hgs
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsL) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsR)
    (fun n => (S n).reciprocal) hfCap hgCap
  have hAEsafe : ∀ᵐ x ∂μ, ∀ y, F x = .inl y → Allowed x y :=
    stable_sweep_retains_pointwise_tests μ f F (fun x r => ∀ y, r = .inl y → Allowed x y) hFa
      (fun n => Eventually.of_forall (S n).safe)
  obtain ⟨U₀,hU₀,hU₀ae,hU₀good⟩ := measurable_conull_subpredicate μ _ (hFa.and hAEsafe)
  obtain ⟨V₀,hV₀,hV₀ae,hV₀good⟩ := measurable_conull_subpredicate ν _ hGa
  obtain ⟨U,V,hU,hV,hUae,hVae,hUU₀,hVV₀,hinv⟩ :=
    countable_edge_charts_conull_core μ ν T D hT hD hLaw U₀ V₀ hU₀ hV₀ hU₀ae hV₀ae
  let F' := trimSlots U V F
  let G' := trimSlots V U G
  have hFm : Measurable F' := measurable_trimSlots U V F hU hV hF
  have hGm : Measurable G' := measurable_trimSlots V U G hV hU hG
  have hF' : F' =ᵐ[μ] F := ae_trimSlots_eq μ ν U V F hV hUae hVae hFC
  have hG' : G' =ᵐ[ν] G := ae_trimSlots_eq ν μ V U G hU hVae hUae hGC
  have hFa' : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, f n x = F' x := by
    filter_upwards [hFa,hF'] with x hx he
    exact hx.mono fun _ h => h.trans he.symm
  have hGa' : ∀ᵐ y ∂ν, ∀ᶠ n in atTop, g n y = G' y := by
    filter_upwards [hGa,hG'] with y hy he
    exact hy.mono fun _ h => h.trans he.symm
  have hPair' (x : X) (y : Y) : F' x = .inl y ↔ G' y = .inl x := by
    dsimp only [F',G']
    rw [trimSlots_inl,trimSlots_inl]
    exact ⟨fun ⟨hx,hy,h⟩ => ⟨hy,hx,(hPair x y).mp h⟩, fun ⟨hy,hx,h⟩ => ⟨hx,hy,(hPair x y).mpr h⟩⟩
  have hSaf' (x : X) (y : Y) (h : F' x = .inl y) : Allowed x y := by
    obtain ⟨hxu,_,hh⟩ := (trimSlots_inl U V F x y).mp h
    exact (hU₀good x (hUU₀ hxu)).2 y hh
  have hFC' (W : Set Y) (hW : MeasurableSet W) : μ (F' ⁻¹' (Sum.inl '' W)) ≤ ν W :=
    stable_sweep_preserves_test_cap μ f F' hf hFm hFa' _ hW.inl_image _ (fun n => hfCap n W hW)
  have hGC' (W : Set X) (hW : MeasurableSet W) : ν (G' ⁻¹' (Sum.inl '' W)) ≤ μ W :=
    stable_sweep_preserves_test_cap ν g G' hg hGm hGa' _ hW.inl_image _ (fun n => hgCap n W hW)
  let M : SlotMatchState μ ν Allowed :=
    ⟨F',G',hFm,hGm,hPair',hSaf',(slotGraph_target_cap_iff μ ν F' hFm).mpr hFC',
      (slotGraph_target_cap_iff ν μ G' hGm).mpr hGC'⟩
  have hDom : ∀ᵐ x ∂μ, (∃ y, seed.left x = .inl y) → ∃ y, M.left x = .inl y := by
    filter_upwards [hFa'] with x hx hseed
    obtain ⟨n,hn⟩ := eventually_atTop.mp hx
    have hp : ∃ y, f n x = .inl y := Nat.rec hseed (fun m h => (hSM m).expands x h) n
    obtain ⟨y,hy⟩ := hp
    exact ⟨y,(hn n le_rfl).symm.trans hy⟩
  have hLe : seed.mass ≤ M.mass := by
    change (slotGraph μ seed.left).real univ ≤ (slotGraph μ F').real univ
    rw [slotGraph_real_mass μ seed.left seed.leftM,slotGraph_real_mass μ F' hFm]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [hDom] with x hx he
    obtain ⟨y,_,hy⟩ := he
    obtain ⟨z,hz⟩ := hx ⟨y,hy.symm⟩
    exact ⟨z,mem_univ _,hz.symm⟩
  have hPrice := stable_sweep_graph_price μ f F' hf hFm hfs
    (fun n => (hSM n).expands) hFa' (2*(K : ℝ)+1) (by positivity) (fun n => (hSM n).price)
  refine ⟨M,hLe,hDom,hPrice,?_⟩
  intro π _ hπ hπX hπY
  let Arel (x : X) (y : Y) := x ∈ U ∧ y ∈ V ∧ Allowed x y
  have hπU : ∀ᵐ p ∂π, p.1 ∈ U :=
    ae_of_ae_map measurable_fst.aemeasurable (hUae.filter_mono (Measure.absolutelyContinuous_of_le hπX).ae_le)
  have hπV : ∀ᵐ p ∂π, p.2 ∈ V :=
    ae_of_ae_map measurable_snd.aemeasurable (hVae.filter_mono (Measure.absolutelyContinuous_of_le hπY).ae_le)
  have hπr : ∀ᵐ p ∂π, Arel p.1 p.2 := hπU.and (hπV.and hπ)
  have hBR (A : Set X) (hA : MeasurableSet A) : MeasurableSet (slotNbr Arel A) := by
    have he : slotNbr Arel A = V ∩ slotNbr Allowed (A ∩ U) := by
      ext y
      constructor
      · rintro ⟨x,hx,hu,hv,hxy⟩
        exact ⟨hv,x,⟨hx,hu⟩,hxy⟩
      · rintro ⟨hv,x,⟨hx,hu⟩,hxy⟩
        exact ⟨x,hx,hu,hv,hxy⟩
    rw [he]
    exact hV.inter (measurableSet_slotNbr_of_countable_embeddings Allowed T D hT hD hAllowed (A ∩ U) (hA.inter hU))
  have hNo (n : ℕ) (hn : n ≤ K) (y : Y) (hy : y ∈ slotNbr Arel (slotReach Arel F' n)) : ∃ x, G' y = .inl x := by
    by_contra hno
    have hy0 : G' y = .inr () := by
      cases h : G' y with
      | inl z => exact False.elim (hno ⟨z,h⟩)
      | inr u => cases u; rfl
    obtain ⟨k,hkn,L,Q,hLi,hQi,hforward,h0,hLast,hBack⟩ :=
      reachable_free_slot_yields_path Arel F' G' hPair' n y hy hy0
    have hBackward (i : Fin k) : Allowed (L i.succ) (Q i.castSucc) := hSaf' _ _ (hBack i)
    obtain ⟨t,he,x,hx,hL,hQ⟩ := complete k (hkn.trans hn) L Q hLi hQi
      (fun i => (hforward i).2.2) hBackward
    subst k
    simp only [Fin.cast_eq_self] at hL hQ
    have hLu (i : Fin ((bank t).order+1)) : L i ∈ U := (hforward i).1
    have hQv (i : Fin ((bank t).order+1)) : Q i ∈ V := (hforward i).2.1
    have hStableL (i : Fin ((bank t).order+1)) : ∀ᶠ n' in atTop, f n' (L i) = F' (L i) := by
      have hS := (hU₀good (L i) (hUU₀ (hLu i))).1
      -- Every original partner of a point of the invariant core lies in
      -- its opposite core. Thus this point is not changed by trimming.
      have heq : F' (L i) = F (L i) := by
        rcases h : F (L i) with z | u
        · have hLeg := (hU₀good (L i) (hUU₀ (hLu i))).2 z h
          obtain ⟨j,hj,rfl⟩ := (hAllowed _ _).mp hLeg
          exact (trimSlots_inl _ _ F _ _).mpr ⟨hLu i,(hinv j _ hj).mp (hLu i),h⟩
        · cases u
          change (if L i ∈ U ∧ F (L i) ∈ Sum.inl '' V then F (L i) else Sum.inr ()) = _
          simp [h]
      exact hS.mono fun _ h => h.trans heq.symm
    have hStableQ (i : Fin ((bank t).order+1)) : ∀ᶠ n' in atTop, g n' (Q i) = G' (Q i) := by
      have hS := hV₀good (Q i) (hVV₀ (hQv i))
      have heq : G' (Q i) = G (Q i) := by
        rcases h : G (Q i) with z | u
        · have hz : F z = .inl (Q i) := (hPair z (Q i)).mpr h
          -- A reciprocally occupied target in the core cannot have a
          -- source outside it: eventual partners at both good vertices
          -- give the allowed edge from the actual finite stage.
          obtain ⟨j,hj⟩ := eventually_atTop.mp hS
          have hLeg := (S j).safe z (Q i) ((S j).reciprocal z _ |>.mpr ((hj j le_rfl).trans h))
          obtain ⟨a,ha,haa⟩ := (hAllowed _ _).mp hLeg
          have ha' : T a z ∈ V := haa.symm ▸ hQv i
          have hzu : z ∈ U := (hinv a z ha).mpr ha'
          exact (trimSlots_inl _ _ G _ _).mpr ⟨hQv i,hzu,h⟩
        · cases u
          change (if Q i ∈ V ∧ G (Q i) ∈ Sum.inl '' U then G (Q i) else Sum.inr ()) = _
          simp [h]
      exact hS.mono fun _ h => h.trans heq.symm
    have hAll : ∀ᶠ s in atTop, (∀ i, f s (L i) = F' (L i)) ∧ (∀ i, g s (Q i) = G' (Q i)) :=
      (eventually_all.mpr hStableL).and (eventually_all.mpr hStableQ)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hAll
    obtain ⟨j,hj,ht⟩ := slotSweepType_fair t N
    have hsel : x ∈ (bank t).starts (S j) := by
      obtain ⟨hL',hQ'⟩ := hN j hj
      refine ⟨hx,?_,?_,?_⟩
      · change f j ((bank t).L 0 x) = .inr ()
        rw [hL,hL',h0]
      · change g j ((bank t).R (Fin.last (bank t).order) x) = .inr ()
        rw [hQ,hQ',hLast]
      · intro i
        change f j ((bank t).L i.succ x) = .inl ((bank t).R i.castSucc x)
        rw [hL,hQ,hL',hBack]
    have hnow := hSM j
    rw [ht] at hnow
    have hfilling := hnow.fills x hsel 0
    change f (j+1) ((bank t).L 0 x) = .inl ((bank t).R 0 x) at hfilling
    rw [hL,hQ,(hN (j+1) (hj.trans (Nat.le_succ j))).1,h0] at hfilling
    contradiction
  have hBound := alternating_cut_bound_of_no_reachable_free_slot K Arel F' G' μ ν π hFm hBR hπr hπX hπY hPair' hFC' hGC' hNo
  have he : F' ⁻¹' (Sum.inl '' (univ : Set Y)) = (slotReach Arel F' 0)ᶜ := by
    ext x
    cases h : F' x with
    | inl z =>
      constructor
      · intro _
        change F' x ≠ .inr ()
        rw [h]
        exact Sum.inl_ne_inr
      · exact fun _ => ⟨z,mem_univ _,h.symm⟩
    | inr u =>
      cases u
      constructor
      · rintro ⟨z,_,hz⟩
        rw [h] at hz
        contradiction
      · intro hz
        exact (hz h).elim
  have hm : M.mass = μ.real univ - μ.real (slotReach Arel F' 0) := by
    change (slotGraph μ F').real univ = _
    rw [slotGraph_real_mass μ F' hFm,he,measureReal_compl (measurableSet_slotReach Arel F' hFm hBR 0)]
  simpa only [hm] using hBound

end InvariantsUniversality.Transport.Frontier

#print axioms InvariantsUniversality.Transport.Frontier.physical_countable_slot_frontier



open Set MeasureTheory Filter Function
open scoped ENNReal BigOperators

namespace InvariantsUniversality.Transport.Frontier

structure OrbitSlotAddresses (Γ : Type*) (n : ℕ) where
  a : Fin (n+1) → Γ
  b : Fin (n+1) → Γ
  j : Fin (n+1) → ℕ
  dX : ℕ
  dY : ℕ
  xAddress : Fin (n+1) → Fin dX → Bool
  yAddress : Fin (n+1) → Fin dY → Bool
  xInj : Injective xAddress
  yInj : Injective yAddress

instance {Γ : Type*} [Countable Γ] (n : ℕ) : Countable (OrbitSlotAddresses Γ n) :=
  Function.Injective.countable (f := fun (s : OrbitSlotAddresses Γ n) =>
    ((s.a,s.b,s.j,⟨s.dX,s.xAddress⟩,⟨s.dY,s.yAddress⟩) :
      (Fin (n+1) → Γ) × (Fin (n+1) → Γ) × (Fin (n+1) → ℕ) ×
      (Σ d : ℕ, Fin (n+1) → Fin d → Bool) × (Σ d : ℕ, Fin (n+1) → Fin d → Bool))) (by
        rintro ⟨a,b,j,dx,dy,x,y,hx,hy⟩ ⟨a',b',j',dx',dy',x',y',hx',hy'⟩ h
        cases h
        rfl)

variable {X Γ : Type*} [MeasurableSpace X] [Group Γ] [Countable Γ] [MulAction Γ X]

def orbitSlotAllowed (D : Γ × ℕ → Set X) (x : X) (y : X × ℕ) : Prop :=
  ∃ a : Γ, x ∈ D (a,y.2) ∧ a • x = y.1

omit [Countable Γ] in
theorem orbitTranslator_measurableEmbedding (hm : ∀ a : Γ, Measurable (fun x : X => a • x)) (a : Γ) :
    MeasurableEmbedding (fun x : X => a • x) := by
  let e : X ≃ᵐ X := ⟨MulAction.toPerm a,hm a,hm a⁻¹⟩
  exact e.measurableEmbedding

theorem measurableSet_orbitSlotAllowed [MeasurableEq X]
    (D : Γ × ℕ → Set X) (hD : ∀ i, MeasurableSet (D i))
    (hm : ∀ a : Γ, Measurable (fun x : X => a • x)) :
    MeasurableSet {p : X × (X × ℕ) | orbitSlotAllowed D p.1 p.2} := by
  have he : {p : X × (X × ℕ) | orbitSlotAllowed D p.1 p.2} =
      ⋃ i : Γ × ℕ, (Prod.fst ⁻¹' D i) ∩ {p | p.2.2 = i.2} ∩ {p | i.1 • p.1 = p.2.1} := by
    ext p
    constructor
    · rintro ⟨a,ha,hp⟩
      exact mem_iUnion.mpr ⟨(a,p.2.2),⟨ha,rfl⟩,hp⟩
    · intro hp
      obtain ⟨⟨a,j⟩,⟨ha,hj⟩,he⟩ := mem_iUnion.mp hp
      have hh : p.2.2 = j := hj
      exact ⟨a,hh.symm ▸ ha,he⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  exact ((measurable_fst (hD i)).inter (measurableSet_eq_fun
    (measurable_snd.comp measurable_snd) measurable_const)).inter
    (measurableSet_eq_fun ((hm i.1).comp measurable_fst) (measurable_fst.comp measurable_snd))

noncomputable def makeOrbitSlotPath [MeasurableEq X]
    (μ : Measure X) [IsFiniteMeasure μ] (r : X → ℕ) (D : Γ × ℕ → Set X)
    (hD : ∀ i, MeasurableSet (D i)) (hlegal : ∀ i x, x ∈ D i → i.2 < r (i.1 • x))
    (hm : ∀ a : Γ, Measurable (fun x : X => a • x)) (hp : ∀ a : Γ, μ.map (fun x : X => a • x) = μ)
    (BX : ℕ → Set X) (BY : ℕ → Set (X × ℕ))
    (hBX : ∀ n, MeasurableSet (BX n)) (hBY : ∀ n, MeasurableSet (BY n))
    (K n : ℕ) (hn : n ≤ K) (p : OrbitSlotAddresses Γ n) :
    SlotPathType μ (integerSlotMeasure μ r) (orbitSlotAllowed D) K := by
  let L (i : Fin (n+1)) (x : X) := p.a i • x
  let R (i : Fin (n+1)) (x : X) := (p.b i • x,p.j i)
  let C := ⋂ i : Fin (n+1), L i ⁻¹' prefixAddressCell BX (p.xAddress i) ∩
    R i ⁻¹' prefixAddressCell BY (p.yAddress i) ∩ {x | orbitSlotAllowed D (L i x) (R i x)}
  have hLm (i : Fin (n+1)) : MeasurableEmbedding (L i) := orbitTranslator_measurableEmbedding hm (p.a i)
  have hRm (i : Fin (n+1)) : MeasurableEmbedding (R i) :=
    (orbitTranslator_measurableEmbedding hm (p.b i)).prodMk_right _
  have hCm : MeasurableSet C := by
    apply MeasurableSet.iInter
    intro i
    exact (((hLm i).measurable (measurableSet_prefixAddressCell BX hBX _)).inter
      ((hRm i).measurable (measurableSet_prefixAddressCell BY hBY _))).inter
      (((hLm i).measurable.prodMk (hRm i).measurable) (measurableSet_orbitSlotAllowed D hD hm))
  have hCL (i : Fin (n+1)) (x : X) (hx : x ∈ C) : L i x ∈ prefixAddressCell BX (p.xAddress i) :=
    (mem_iInter.mp hx i).1.1
  have hCR (i : Fin (n+1)) (x : X) (hx : x ∈ C) : R i x ∈ prefixAddressCell BY (p.yAddress i) :=
    (mem_iInter.mp hx i).1.2
  have hF (i : Fin (n+1)) (x : X) (hx : x ∈ C) : orbitSlotAllowed D (L i x) (R i x) :=
    (mem_iInter.mp hx i).2
  refine ⟨n,hn,C,hCm,L,R,hLm,hRm,?_,?_,?_,?_,fun x hx i => hF i x hx⟩
  · intro i j hij
    change Disjoint (L i '' C) (L j '' C)
    exact (different_addresses_disjoint BX (fun he => hij (p.xInj he))).mono
      (fun _ ⟨x,hx,he⟩ => he ▸ hCL i x hx) (fun _ ⟨x,hx,he⟩ => he ▸ hCL j x hx)
  · intro i j hij
    change Disjoint (R i '' C) (R j '' C)
    exact (different_addresses_disjoint BY (fun he => hij (p.yInj he))).mono
      (fun _ ⟨x,hx,he⟩ => he ▸ hCR i x hx) (fun _ ⟨x,hx,he⟩ => he ▸ hCR j x hx)
  · intro i A hA _
    exact (restricted_embedding_map_eq μ μ (L i) (hLm i) (hp (p.a i)) A hA).symm
  · intro i A hA hAC
    apply integerSlotMeasure_local_image μ r (fun x => p.b i • x)
      (orbitTranslator_measurableEmbedding hm (p.b i)) (hp (p.b i)) (p.j i) A hA
    intro x hx
    obtain ⟨a,ha,he⟩ := hF i x (hAC hx)
    have h := hlegal (a,p.j i) (L i x) ha
    change p.j i < r (p.b i • x)
    change p.j i < r (a • L i x) at h
    change a • L i x = p.b i • x at he
    rwa [he] at h

/-- Every finite legal route in the given countable action lies in one
countable static type, with both source and target vertices separated
by actual finite Borel addresses. -/
theorem exists_complete_orbit_slot_bank [MeasurableEq X]
    (μ : Measure X) [IsFiniteMeasure μ] (r : X → ℕ)
    (D : Γ × ℕ → Set X) (hD : ∀ i, MeasurableSet (D i))
    (hlegal : ∀ i x, x ∈ D i → i.2 < r (i.1 • x))
    (hm : ∀ a : Γ, Measurable (fun x : X => a • x))
    (hp : ∀ a : Γ, μ.map (fun x : X => a • x) = μ)
    (BX : ℕ → Set X) (BY : ℕ → Set (X × ℕ))
    (hBX : ∀ n, MeasurableSet (BX n)) (hBY : ∀ n, MeasurableSet (BY n))
    (hSepX : ∀ x y, x ≠ y → ∃ i, ¬(x ∈ BX i ↔ y ∈ BX i))
    (hSepY : ∀ x y, x ≠ y → ∃ i, ¬(x ∈ BY i ↔ y ∈ BY i))
    (K : ℕ) :
    ∃ bank : ℕ → SlotPathType μ (integerSlotMeasure μ r) (orbitSlotAllowed D) K,
      SlotPathBankComplete bank := by
  classical
  let Data := Σ k : Fin (K+1), OrbitSlotAddresses Γ k.val
  let p0 : OrbitSlotAddresses Γ 0 :=
    ⟨fun _ => 1,fun _ => 1,fun _ => 0,0,0,fun _ _ => false,fun _ _ => false,
      fun i j _ => Fin.ext (by omega),fun i j _ => Fin.ext (by omega)⟩
  let default : Data := ⟨⟨0,Nat.succ_pos K⟩,p0⟩
  let _ : Encodable Data := Encodable.ofCountable Data
  let decode (n : ℕ) : Data := (Encodable.decode (α := Data) n).getD default
  have hDec (d : Data) : decode (Encodable.encode d) = d := by
    simp [decode,Encodable.encodek]
  let b (d : Data) := makeOrbitSlotPath μ r D hD hlegal hm hp BX BY hBX hBY K d.1.val
    (Nat.le_of_lt_succ d.1.isLt) d.2
  refine ⟨fun n => b (decode n),?_⟩
  intro k hk L R hLi hRi hF hB
  choose a ha ha' using hF
  choose c hc hc' using hB
  let u (m : ℕ) : Γ := Nat.rec 1
    (fun i prev => if hh : i < k then (c ⟨i,hh⟩)⁻¹ * a ⟨i,Nat.lt_succ_of_lt hh⟩ * prev else prev) m
  have hLu (i : Fin (k+1)) : u i.val • L 0 = L i := by
    induction i using Fin.induction with
    | zero => exact one_smul _ _
    | succ i ih =>
      have he : u i.succ.val = (c i)⁻¹ * a i.castSucc * u i.val := by
        change (if hh : i.val < k then (c ⟨i.val,hh⟩)⁻¹ * a ⟨i.val,Nat.lt_succ_of_lt hh⟩ * u i.val else u i.val) = _
        rw [dite_eq_left i.isLt]
        rfl
      change u i.val • L 0 = L i.castSucc at ih
      rw [he,mul_smul,mul_smul,ih,ha' i.castSucc,← hc' i,inv_smul_smul]
  obtain ⟨m,hBXm⟩ := finite_positions_separated_by_prefix BX hSepX L hLi
  obtain ⟨v,hBYv⟩ := finite_positions_separated_by_prefix BY hSepY R hRi
  let p : OrbitSlotAddresses Γ k := ⟨fun i => u i.val,fun i => a i * u i.val,fun i => (R i).2,
    m,v,fun i => prefixAddress BX m (L i),fun i => prefixAddress BY v (R i),hBXm,hBYv⟩
  let c' : Data := ⟨⟨k,Nat.lt_succ_of_le hk⟩,p⟩
  refine ⟨Encodable.encode c',?_⟩
  let W (v : SlotPathType μ (integerSlotMeasure μ r) (orbitSlotAllowed D) K) :=
    ∃ h : v.order = k, ∃ x ∈ v.D,
      (∀ i, v.L i x = L (Fin.cast (congrArg Nat.succ h) i)) ∧
      (∀ i, v.R i x = R (Fin.cast (congrArg Nat.succ h) i))
  change W (b (decode (Encodable.encode c')))
  rw [hDec]
  have hL' (i : Fin (k+1)) : p.a i • L 0 = L i := hLu i
  have hR' (i : Fin (k+1)) : (p.b i • L 0,p.j i) = R i := by
    apply Prod.ext
    · change (a i * u i.val) • L 0 = (R i).1
      rw [mul_smul,hLu,ha']
    · rfl
  refine ⟨rfl,L 0,?_,hL',hR'⟩
  apply mem_iInter.mpr
  intro i
  change ((p.a i • L 0 ∈ prefixAddressCell BX (p.xAddress i)) ∧
      ((p.b i • L 0,p.j i) ∈ prefixAddressCell BY (p.yAddress i))) ∧
    orbitSlotAllowed D (p.a i • L 0) (p.b i • L 0,p.j i)
  rw [hL',hR']
  exact ⟨⟨rfl,rfl⟩,⟨a i,ha i,ha' i⟩⟩

end InvariantsUniversality.Transport.Frontier

#print axioms InvariantsUniversality.Transport.Frontier.exists_complete_orbit_slot_bank


open Set MeasureTheory Filter Function
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.Frontier
variable {X : Type*} [MeasurableSpace X]

theorem integerSlotMeasure_project (μ : Measure X) (r : X → ℕ) (hr : Measurable r)
    [SFinite μ] :
    (integerSlotMeasure μ r).map Prod.fst = μ.withDensity (fun x => (r x : ℝ≥0∞)) := by
  ext U hU
  rw [Measure.map_apply measurable_fst hU,integerSlotMeasure,Measure.restrict_apply (measurable_fst hU),
    withDensity_apply _ hU]
  have hE : Prod.fst ⁻¹' U = U ×ˢ (univ : Set ℕ) := by ext p; simp
  rw [hE,inter_comm,← Measure.restrict_apply (measurableSet_integerSlots r hr),← Measure.prod_restrict,
    Measure.restrict_univ]
  have he := integerSlotMeasure_total (μ.restrict U) r hr
  rw [integerSlotMeasure,Measure.restrict_apply_univ] at he
  exact he

theorem measurable_rnDeriv_floor (μ ν : Measure X) :
    Measurable (fun x => ⌊(ν.rnDeriv μ x).toReal⌋₊) := by
  let r := fun x => ⌊(ν.rnDeriv μ x).toReal⌋₊
  change Measurable r
  apply measurable_to_countable
  intro z
  let n := r z
  have he : r ⁻¹' ({n} : Set ℕ) =
      {x | (n : ℝ) ≤ (ν.rnDeriv μ x).toReal} ∩ {x | (ν.rnDeriv μ x).toReal < (n : ℝ)+1} := by
    ext x
    exact Nat.floor_eq_iff ENNReal.toReal_nonneg
  change MeasurableSet (r ⁻¹' ({n} : Set ℕ))
  rw [he]
  exact (measurableSet_le measurable_const (ν.measurable_rnDeriv μ).ennreal_toReal).inter
    (measurableSet_lt (ν.measurable_rnDeriv μ).ennreal_toReal measurable_const)

theorem rnDeriv_floor_capacity_le (μ ν : Measure X) :
    μ.withDensity (fun x => (⌊(ν.rnDeriv μ x).toReal⌋₊ : ℝ≥0∞)) ≤ ν := by
  refine (withDensity_mono (Filter.Eventually.of_forall fun x => ?_)).trans (Measure.withDensity_rnDeriv_le _ _)
  have h := ENNReal.ofReal_le_ofReal (Nat.floor_le (ENNReal.toReal_nonneg (a := ν.rnDeriv μ x)))
  rw [ENNReal.ofReal_natCast] at h
  exact h.trans ENNReal.ofReal_toReal_le

theorem rnDeriv_floor_slot_finite (μ ν : Measure X) [IsFiniteMeasure ν] :
    IsFiniteMeasure (integerSlotMeasure μ (fun x => ⌊(ν.rnDeriv μ x).toReal⌋₊)) := by
  refine ⟨?_⟩
  rw [integerSlotMeasure_total _ _ (measurable_rnDeriv_floor μ ν)]
  have he := (rnDeriv_floor_capacity_le μ ν) univ
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at he
  exact he.trans_lt (measure_lt_top ν _)

end InvariantsUniversality.Transport.Frontier

#print axioms InvariantsUniversality.Transport.Frontier.integerSlotMeasure_project
#print axioms InvariantsUniversality.Transport.Frontier.rnDeriv_floor_slot_finite


open Set MeasureTheory Filter Function
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.Frontier
variable {X Γ : Type*} [MeasurableSpace X] [Group Γ] [Countable Γ] [MulAction Γ X]

theorem slotSumUnitMeasurableEq (W : Type*) [MeasurableSpace W] [MeasurableEq W] :
    MeasurableEq (W ⊕ Unit) := by
  let e : W → W ⊕ Unit := Sum.inl
  have hm : MeasurableEmbedding e := ⟨Sum.inl_injective,measurable_inl,fun _ h => h.inl_image⟩
  let q : W × W → (W ⊕ Unit) × (W ⊕ Unit) := Prod.map e e
  have hq : MeasurableEmbedding q := hm.prodMap hm
  have he : diagonal (W ⊕ Unit) =
      (q '' diagonal W) ∪ {((Sum.inr () : W ⊕ Unit),Sum.inr ())} := by
    ext ⟨a,b⟩
    constructor
    · intro hab
      change a = b at hab
      subst b
      cases a with
      | inl x => exact Or.inl ⟨(x,x),rfl,rfl⟩
      | inr u => cases u; exact Or.inr rfl
    · rintro (⟨⟨x,y⟩,hxy,he⟩ | he)
      · have hh : x = y := hxy
        subst y
        have h₁ := congrArg Prod.fst he
        have h₂ := congrArg Prod.snd he
        exact h₁.symm.trans h₂
      · have h₁ : a = Sum.inr () := congrArg Prod.fst he
        have h₂ : b = Sum.inr () := congrArg Prod.snd he
        exact h₁.trans h₂.symm
  refine ⟨?_⟩
  rw [he]
  have hSingle : MeasurableSet ({(Sum.inr () : W ⊕ Unit)} : Set (W ⊕ Unit)) := by
    simp [measurableSet_sum_iff,preimage]
  have hP : ({((Sum.inr () : W ⊕ Unit),Sum.inr ())} : Set ((W ⊕ Unit) × (W ⊕ Unit))) =
      ({(Sum.inr () : W ⊕ Unit)} : Set (W ⊕ Unit)) ×ˢ {(Sum.inr () : W ⊕ Unit)} := by
    ext p
    simp [Prod.ext_iff]
  exact (hq.measurableSet_image.mpr measurableSet_diagonal).union (hP.symm ▸ hSingle.prod hSingle)

theorem countablySeparated_prefix_family (W : Type*) [MeasurableSpace W]
    [MeasurableSpace.CountablySeparated W] :
    ∃ B : ℕ → Set W, (∀ n, MeasurableSet (B n)) ∧
      ∀ x y, x ≠ y → ∃ i, ¬(x ∈ B i ↔ y ∈ B i) := by
  classical
  obtain ⟨e,he,eInj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated W
  let B (n : ℕ) := {x : W | e x n = true}
  refine ⟨B,?_ ,?_⟩
  · intro n
    exact ((measurable_pi_apply n).comp he) (measurableSet_singleton true)
  · intro x y h
    by_contra! h'
    apply h
    apply eInj
    funext i
    have hh := h' i
    change (e x i = true ↔ e y i = true) at hh
    cases hx : e x i <;> cases hy : e y i <;> simp_all

def forgetSlotValue : (X × ℕ) ⊕ Unit → X ⊕ Unit := Sum.map Prod.fst id

theorem forgetSlotValue_measurable : Measurable (forgetSlotValue : (X × ℕ) ⊕ Unit → X ⊕ Unit) :=
  measurable_fst.sumMap measurable_id

omit [MeasurableSpace X] in
theorem forgetSlotValue_preimage (U : Set X) :
    (forgetSlotValue : (X × ℕ) ⊕ Unit → X ⊕ Unit) ⁻¹' (Sum.inl '' U) =
      Sum.inl '' (Prod.fst ⁻¹' U : Set (X × ℕ)) := by
  ext z
  cases z with
  | inl p => simp [forgetSlotValue]
  | inr u => simp [forgetSlotValue]

theorem slotGraph_forgetSlotValue (μ : Measure X) (f : X → (X × ℕ) ⊕ Unit) (hf : Measurable f) :
    slotGraph μ (forgetSlotValue ∘ f) =
      (slotGraph μ f).map (fun p => (p.1,forgetSlotValue p.2)) := by
  have hG : Measurable (fun x : X => (x, f x)) := measurable_id.prodMk hf
  have hQ : Measurable (fun p : X × ((X × ℕ) ⊕ Unit) => (p.1,forgetSlotValue p.2)) :=
    measurable_fst.prodMk (forgetSlotValue_measurable.comp measurable_snd)
  unfold slotGraph
  rw [preimage_comp,forgetSlotValue_preimage,preimage_univ,Measure.map_map hQ hG]
  rfl

/-- The complete deterministic countable-action branch, over its actual
Borel translator data. The final map is compared with every fractional
competitor under the floored Radon–Nikodym budget. -/
theorem countable_pmp_action_deterministic_frontier [StandardBorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : Γ → Set X) (hD : ∀ a, MeasurableSet (D a))
    (hm : ∀ a : Γ, Measurable (fun x : X => a • x))
    (hp : ∀ a : Γ, μ.map (fun x : X => a • x) = μ)
    (A : Set X) (hA : MeasurableSet A) (T : X → X) (hT : Measurable T)
    (hSafe : ∀ x ∈ A, ∃ a : Γ, x ∈ D a ∧ a • x = T x)
    (hCap : (μ.restrict A).map T ≤ ν) (K : ℕ) :
    let f₀ : X → X ⊕ Unit := open Classical in fun x => if x ∈ A then .inl (T x) else .inr ()
    ∃ F : X → X ⊕ Unit, Measurable F ∧
      (∀ x y, F x = .inl y → ∃ a : Γ, x ∈ D a ∧ a • x = y) ∧
      (∀ U : Set X, MeasurableSet U → μ (F ⁻¹' (Sum.inl '' U)) ≤ ν U) ∧
      (∀ᵐ x ∂μ, x ∈ A → ∃ y, F x = .inl y) ∧
      (slotGraph μ f₀).real univ ≤ (slotGraph μ F).real univ ∧
      ((slotGraph μ F).toSignedMeasure-(slotGraph μ f₀).toSignedMeasure).totalVariation.real univ
        ≤ (2*(K : ℝ)+1)*((slotGraph μ F).real univ-(slotGraph μ f₀).real univ) ∧
      ∀ (π : Measure (X × X)) [IsFiniteMeasure π],
        (∀ᵐ p ∂π, ∃ a : Γ, p.1 ∈ D a ∧ a • p.1 = p.2) →
        π.map Prod.fst ≤ μ →
        π.map Prod.snd ≤ μ.withDensity (fun x => (⌊(ν.rnDeriv μ x).toReal⌋₊ : ℝ≥0∞)) →
        (π.real univ-(slotGraph μ F).real univ)*((K : ℝ)+1) ≤ (slotGraph μ F).real univ := by
  classical
  let f₀ : X → X ⊕ Unit := fun x => if x ∈ A then .inl (T x) else .inr ()
  let r := fun x => ⌊(ν.rnDeriv μ x).toReal⌋₊
  let τ := integerSlotMeasure μ r
  let _ : IsFiniteMeasure τ := rnDeriv_floor_slot_finite μ ν
  have hr : Measurable r := measurable_rnDeriv_floor μ ν
  let D' (a : Γ × ℕ) : Set X := D a.1 ∩ {x | a.2 < r (a.1 • x)}
  have hD' (a : Γ × ℕ) : MeasurableSet (D' a) :=
    (hD a.1).inter (measurableSet_lt measurable_const (hr.comp (hm a.1)))
  let _ : Encodable Γ := Encodable.ofCountable Γ
  let enum (n : ℕ) : Γ := (Encodable.decode (α := Γ) n).getD 1
  have hEnum (a : Γ) : enum (Encodable.encode a) = a := by simp [enum,Encodable.encodek]
  obtain ⟨f,g,hf,hg,hpair,hsafe,hcover,hfc,hgc⟩ :=
    countable_translator_map_initial_slots μ ν A hA T hT (fun i x => enum i • x)
      (fun i => orbitTranslator_measurableEmbedding hm (enum i)) (fun i => hp (enum i))
      (fun x hx => by
        obtain ⟨a,_,ha⟩ := hSafe x hx
        exact ⟨Encodable.encode a,by rw [hEnum,ha]⟩) hCap
  obtain ⟨BX,hBX,hSepX⟩ := countablySeparated_prefix_family X
  obtain ⟨BY,hBY,hSepY⟩ := countablySeparated_prefix_family (X × ℕ)
  obtain ⟨bank,hbank⟩ := exists_complete_orbit_slot_bank μ r D' hD' (fun _ _ hx => hx.2)
    hm hp BX BY hBX hBY hSepX hSepY K
  let E (v : Γ × ℕ) (x : X) := (v.1 • x,v.2)
  let charts (n : ℕ) : Γ × ℕ := Prod.map enum id n.unpair
  have hChart (a : Γ) (j : ℕ) : charts (Nat.pair (Encodable.encode a) j) = (a,j) := by
    simp [charts,Nat.unpair_pair,hEnum]
  let _ : MeasurableEq (X ⊕ Unit) := slotSumUnitMeasurableEq X
  let _ : MeasurableEq ((X × ℕ) ⊕ Unit) := slotSumUnitMeasurableEq (X × ℕ)
  let seed : SlotMatchState μ τ (orbitSlotAllowed D') := ⟨f,g,hf,hg,hpair,by
    intro x y hxy
    obtain ⟨hx,hy,hj⟩ := hsafe x y hxy
    obtain ⟨a,ha,hx'⟩ := hSafe x hx
    have he := hx'.trans hy.symm
    exact ⟨a,⟨ha,show y.2 < r (a • x) by rwa [he]⟩,he⟩,
    (slotGraph_target_cap_iff μ τ f hf).mpr hfc,(slotGraph_target_cap_iff τ μ g hg).mpr hgc⟩
  obtain ⟨M,hM,hGrow,hPrice,hVal⟩ := physical_countable_slot_frontier μ τ (orbitSlotAllowed D') K
    (fun n => E (charts n)) (fun n => D' (charts n))
    (fun n => (orbitTranslator_measurableEmbedding hm (charts n).1).prodMk_right (charts n).2)
    (fun n => hD' (charts n))
    (fun n => (integerSlotMeasure_local_image μ r (fun x => (charts n).1 • x)
      (orbitTranslator_measurableEmbedding hm (charts n).1) (hp (charts n).1) (charts n).2
      (D' (charts n)) (hD' (charts n)) (fun _ hx => hx.2)).symm)
    (by
      intro x y
      constructor
      · rintro ⟨a,ha,h⟩
        exact ⟨Nat.pair (Encodable.encode a) y.2,by rw [hChart]; exact ha,
          by rw [hChart]; exact Prod.ext h rfl⟩
      · rintro ⟨n,hn,he⟩
        have hi : (charts n).2 = y.2 := congrArg Prod.snd he
        have ha : x ∈ D' ((charts n).1,y.2) := hi ▸ hn
        exact ⟨(charts n).1,ha,congrArg Prod.fst he⟩)
    bank hbank seed
  let F := forgetSlotValue ∘ M.left
  have hF : Measurable F := forgetSlotValue_measurable.comp M.leftM
  have hEq : forgetSlotValue ∘ f =ᵐ[μ] f₀ := by
    filter_upwards [hcover] with x hx
    by_cases ha : x ∈ A
    · obtain ⟨j,hj⟩ := hx ha
      change forgetSlotValue (f x) = _
      simp [hj,f₀,ha,forgetSlotValue]
    · cases h : f x with
      | inl z => exact False.elim (ha (hsafe x z h).1)
      | inr u => cases u; simp [f₀,ha,comp_apply,h,forgetSlotValue]
  have hGm : (slotGraph μ F).real univ = M.mass := by
    dsimp only [F]
    rw [slotGraph_forgetSlotValue μ M.left M.leftM]
    exact map_measureReal_apply (measurable_fst.prodMk (forgetSlotValue_measurable.comp measurable_snd)) MeasurableSet.univ
  have hseedEq : slotGraph μ f₀ =
      (slotGraph μ f).map (fun p => (p.1,forgetSlotValue p.2)) := by
    rw [← slotGraph_forgetSlotValue μ f hf]
    exact (slotGraph_congr μ f₀ _ hEq).symm
  have hSeedM : (slotGraph μ f₀).real univ = seed.mass := by
    rw [hseedEq]
    exact map_measureReal_apply (measurable_fst.prodMk (forgetSlotValue_measurable.comp measurable_snd)) MeasurableSet.univ
  refine ⟨F,hF,?_,?_,?_,by rwa [hGm,hSeedM],?_,?_⟩
  · intro x y he
    cases h : M.left x with
    | inl z =>
      change forgetSlotValue (M.left x) = .inl y at he
      rw [h] at he
      have hz : z.1 = y := Sum.inl.inj he
      obtain ⟨a,ha,he'⟩ := M.safe x z h
      exact ⟨a,ha.1,he'.trans hz⟩
    | inr u =>
      change forgetSlotValue (M.left x) = .inl y at he
      rw [h] at he
      contradiction
  · intro U hU
    have hc := (slotGraph_target_cap_iff μ τ M.left M.leftM).mp M.leftCap (Prod.fst ⁻¹' U) (measurable_fst hU)
    change μ ((forgetSlotValue ∘ M.left) ⁻¹' (Sum.inl '' U)) ≤ ν U
    rw [preimage_comp,forgetSlotValue_preimage]
    exact hc.trans (by
      rw [← Measure.map_apply measurable_fst hU,integerSlotMeasure_project μ r hr]
      exact rnDeriv_floor_capacity_le μ ν U)
  · filter_upwards [hcover,hGrow] with x hx hGrow' ha
    obtain ⟨j,hj⟩ := hx ha
    obtain ⟨z,hz⟩ := hGrow' ⟨_,hj⟩
    exact ⟨z.1,by change forgetSlotValue (M.left x) = _; rw [hz]; rfl⟩
  · rw [hGm,hSeedM]
    have hMEq : slotGraph μ F =
        (slotGraph μ M.left).map (fun p => (p.1,forgetSlotValue p.2)) :=
      slotGraph_forgetSlotValue μ M.left M.leftM
    rw [Measure.toSignedMeasure_congr hseedEq,Measure.toSignedMeasure_congr hMEq]
    exact (slot_graph_projection_contracts_full_variation (slotGraph μ M.left) (slotGraph μ f) _
      (measurable_fst.prodMk (forgetSlotValue_measurable.comp measurable_snd))).trans hPrice
  · intro π _ hπ hπμ hπν
    obtain ⟨κ,hκ,hProj,hκμ,hκτ,hκsafe⟩ :=
      integer_slot_lift_supported μ μ π r hr (fun x y => ∃ a : Γ, x ∈ D a ∧ a • x = y) hπ hπμ hπν
    have hR : ∀ᵐ z ∂κ, orbitSlotAllowed D' z.1 z.2 := by
      filter_upwards [hκsafe] with z hz
      obtain ⟨⟨a,ha,he⟩,hj⟩ := hz
      exact ⟨a,⟨ha,show z.2.2 < r (a • z.1) by rwa [he]⟩,he⟩
    have hκm : κ.real univ = π.real univ := by
      have hh : Measurable (fun p : X × (X × ℕ) => (p.1,p.2.1)) :=
        measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      have h := congrArg (fun η : Measure (X × X) => η.real univ) hProj
      rwa [map_measureReal_apply hh MeasurableSet.univ,preimage_univ] at h
    rw [hGm,← hκm]
    exact hVal κ hR hκμ hκτ


/-- The physical fractional masses for the actual floored target law. -/
def orbitFlooredFractionalMasses (μ ν : Measure X) (D : Γ → Set X) : Set ℝ :=
  {v | ∃ π : Measure (X × X), IsFiniteMeasure π ∧ π.real univ = v ∧
    (∀ᵐ p ∂π, ∃ a : Γ, p.1 ∈ D a ∧ a • p.1 = p.2) ∧ π.map Prod.fst ≤ μ ∧
    π.map Prod.snd ≤ μ.withDensity (fun x => (⌊(ν.rnDeriv μ x).toReal⌋₊ : ℝ≥0∞))}

/-- Printed price and fraction for the countable p.m.p. action branch:
real budget L, actual old domain and full graph variation preserved,
and every fractional mass under the floored law included in the
comparison. -/
theorem countable_pmp_action_deterministic_tradeoff [StandardBorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : Γ → Set X) (hD : ∀ a, MeasurableSet (D a))
    (hm : ∀ a : Γ, Measurable (fun x : X => a • x))
    (hp : ∀ a : Γ, μ.map (fun x : X => a • x) = μ)
    (A : Set X) (hA : MeasurableSet A) (T : X → X) (hT : Measurable T)
    (hSafe : ∀ x ∈ A, ∃ a : Γ, x ∈ D a ∧ a • x = T x)
    (hCap : (μ.restrict A).map T ≤ ν)
    (L v : ℝ) (hL : 1 ≤ L) (hV : IsLUB (orbitFlooredFractionalMasses μ ν D) v) :
    let f₀ : X → X ⊕ Unit := open Classical in fun x => if x ∈ A then .inl (T x) else .inr ()
    let K := ⌊(L-1)/2⌋₊
    ∃ F : X → X ⊕ Unit, Measurable F ∧
      (∀ x y, F x = .inl y → ∃ a : Γ, x ∈ D a ∧ a • x = y) ∧
      (∀ U : Set X, MeasurableSet U → μ (F ⁻¹' (Sum.inl '' U)) ≤ ν U) ∧
      (∀ᵐ x ∂μ, x ∈ A → ∃ y, F x = .inl y) ∧
      max ((slotGraph μ f₀).real univ) (((K : ℝ)+1)/((K : ℝ)+2)*v) ≤ (slotGraph μ F).real univ ∧
      ((slotGraph μ F).toSignedMeasure-(slotGraph μ f₀).toSignedMeasure).totalVariation.real univ
        ≤ L*((slotGraph μ F).real univ-(slotGraph μ f₀).real univ) := by
  classical
  let K := ⌊(L-1)/2⌋₊
  obtain ⟨F,hF,hFs,hFc,hG,hM,hP,hVall⟩ := countable_pmp_action_deterministic_frontier μ ν D hD hm hp A hA T hT hSafe hCap K
  let m := (slotGraph μ F).real univ
  have hKP : 0 < (K : ℝ)+1 := by positivity
  have hKP' : 0 < (K : ℝ)+2 := by positivity
  have hv : v ≤ m*((K : ℝ)+2)/((K : ℝ)+1) := by
    apply hV.2
    intro w hw
    obtain ⟨π,hπ,hmπ,hRπ,hμ,hν⟩ := hw
    let _ : IsFiniteMeasure π := hπ
    have hh := hVall π hRπ hμ hν
    rw [hmπ] at hh
    apply (le_div_iff₀ hKP).mpr
    change (w-m)*((K : ℝ)+1) ≤ m at hh
    linarith
  have hAv : (((K : ℝ)+1)/((K : ℝ)+2)*v) ≤ m := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hKP').mpr
    have hh := (le_div_iff₀ hKP).mp hv
    linarith
  have hK : 2*(K : ℝ)+1 ≤ L := by
    have hh : (K : ℝ) ≤ (L-1)/2 := Nat.floor_le (by linarith)
    linarith
  exact ⟨F,hF,hFs,hFc,hG,max_le hM hAv,
    hP.trans (mul_le_mul_of_nonneg_right hK (sub_nonneg.mpr hM))⟩

end InvariantsUniversality.Transport.Frontier

#print axioms InvariantsUniversality.Transport.Frontier.countable_pmp_action_deterministic_frontier
#print axioms InvariantsUniversality.Transport.Frontier.countable_pmp_action_deterministic_tradeoff


open Set MeasureTheory Filter Function
open scoped ENNReal BigOperators
namespace InvariantsUniversality.Transport.Frontier
variable {X Γ : Type*} [MeasurableSpace X] [Group Γ] [Countable Γ] [MulAction Γ X]

/-- Feasibility of an actual map against the original target already
implies feasibility against its floored absolutely continuous part on
the countable p.m.p. action. This is the converse budget check, not an
assumed equivalence of the two optimum values. -/
theorem countable_pmp_map_push_le_floor [StandardBorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : Γ → Set X) (hm : ∀ a : Γ, Measurable (fun x : X => a • x))
    (hp : ∀ a : Γ, μ.map (fun x : X => a • x) = μ)
    (A : Set X) (hA : MeasurableSet A) (T : X → X) (hT : Measurable T)
    (hSafe : ∀ x ∈ A, ∃ a : Γ, x ∈ D a ∧ a • x = T x)
    (hCap : (μ.restrict A).map T ≤ ν) :
    (μ.restrict A).map T ≤ μ.withDensity (fun x => (⌊(ν.rnDeriv μ x).toReal⌋₊ : ℝ≥0∞)) := by
  classical
  let r := fun x => ⌊(ν.rnDeriv μ x).toReal⌋₊
  have hr : Measurable r := measurable_rnDeriv_floor μ ν
  let _ : Encodable Γ := Encodable.ofCountable Γ
  let enum (n : ℕ) : Γ := (Encodable.decode (α := Γ) n).getD 1
  have hEnum (a : Γ) : enum (Encodable.encode a) = a := by simp [enum,Encodable.encodek]
  obtain ⟨f,_,_,_,_,hallowed,hcover,hfc,_⟩ :=
    countable_translator_map_initial_slots μ ν A hA T hT (fun i x => enum i • x)
      (fun i => orbitTranslator_measurableEmbedding hm (enum i)) (fun i => hp (enum i))
      (fun x hx => by
        obtain ⟨a,_,ha⟩ := hSafe x hx
        exact ⟨Encodable.encode a,by rw [hEnum,ha]⟩) hCap
  apply Measure.le_iff.mpr
  intro U hU
  rw [Measure.map_apply hT hU,Measure.restrict_apply (hT hU)]
  have he : T ⁻¹' U ∩ A =ᵐ[μ] f ⁻¹' (Sum.inl '' (Prod.fst ⁻¹' U)) := by
    filter_upwards [hcover] with x hx
    apply eq_iff_iff.mpr
    constructor
    · rintro ⟨hm,ha⟩
      obtain ⟨j,hj⟩ := hx ha
      exact ⟨(T x,j),hm,hj.symm⟩
    · rintro ⟨y,hy,he⟩
      obtain ⟨ha,hyx,_⟩ := hallowed x y he.symm
      exact ⟨show T x ∈ U by rwa [← hyx],ha⟩
  rw [measure_congr he]
  refine (hfc (Prod.fst ⁻¹' U) (measurable_fst hU)).trans_eq ?_
  rw [← Measure.map_apply measurable_fst hU,integerSlotMeasure_project μ r hr]

theorem countable_pmp_map_mass_is_floored_fractional [StandardBorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : Γ → Set X) (hDB : ∀ a, MeasurableSet (D a))
    (hm : ∀ a : Γ, Measurable (fun x : X => a • x))
    (hp : ∀ a : Γ, μ.map (fun x : X => a • x) = μ)
    (A : Set X) (hA : MeasurableSet A) (T : X → X) (hT : Measurable T)
    (hSafe : ∀ x ∈ A, ∃ a : Γ, x ∈ D a ∧ a • x = T x)
    (hCap : (μ.restrict A).map T ≤ ν) :
    μ.real A ∈ orbitFlooredFractionalMasses μ ν D := by
  let P (x : X) := (x,T x)
  have hP : Measurable P := measurable_id.prodMk hT
  let π := (μ.restrict A).map P
  have hSupp : MeasurableSet {p : X × X | ∃ a : Γ, p.1 ∈ D a ∧ a • p.1 = p.2} := by
    let b : X × X → X × (X × ℕ) := fun p => (p.1,p.2,0)
    have hb : Measurable b := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
    exact hb (measurableSet_orbitSlotAllowed (fun z : Γ × ℕ => D z.1) (fun z => hDB z.1) hm)
  refine ⟨π,inferInstance,?_,?_,?_,?_⟩
  · dsimp only [π]
    rw [map_measureReal_apply hP MeasurableSet.univ,preimage_univ,measureReal_restrict_apply MeasurableSet.univ,univ_inter]
  · apply ae_iff.mpr
    have hpre : P ⁻¹' {p : X × X | ¬ ∃ a : Γ, p.1 ∈ D a ∧ a • p.1 = p.2} ∩ A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx,ha⟩
      exact hx (hSafe x ha)
    dsimp only [π]
    have hSC : MeasurableSet {p : X × X | ¬ ∃ a : Γ, p.1 ∈ D a ∧ a • p.1 = p.2} := hSupp.compl
    rw [Measure.map_apply hP hSC,Measure.restrict_apply (hP hSC),hpre,measure_empty]
  · dsimp only [π]
    rw [Measure.map_map measurable_fst hP]
    change (μ.restrict A).map id ≤ μ
    rw [Measure.map_id]
    exact Measure.restrict_le_self
  · dsimp only [π]
    rw [Measure.map_map measurable_snd hP]
    exact countable_pmp_map_push_le_floor μ ν D hm hp A hA T hT hSafe hCap

def orbitOriginalDeterministicMasses (μ ν : Measure X) (D : Γ → Set X) : Set ℝ :=
  {m | ∃ A : Set X, ∃ T : X → X, MeasurableSet A ∧ Measurable T ∧ μ.real A = m ∧
    (∀ x ∈ A, ∃ a : Γ, x ∈ D a ∧ a • x = T x) ∧ (μ.restrict A).map T ≤ ν}

/-- The original deterministic supremum can be used verbatim in the
countable-action theorem. The proof in fact compares against the
possibly larger fractional benchmark directly. -/
theorem countable_pmp_action_deterministic_tradeoff_original_value [StandardBorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (D : Γ → Set X) (hD : ∀ a, MeasurableSet (D a))
    (hm : ∀ a : Γ, Measurable (fun x : X => a • x))
    (hp : ∀ a : Γ, μ.map (fun x : X => a • x) = μ)
    (A : Set X) (hA : MeasurableSet A) (T : X → X) (hT : Measurable T)
    (hSafe : ∀ x ∈ A, ∃ a : Γ, x ∈ D a ∧ a • x = T x)
    (hCap : (μ.restrict A).map T ≤ ν)
    (L v : ℝ) (hL : 1 ≤ L) (hV : IsLUB (orbitOriginalDeterministicMasses μ ν D) v) :
    let f₀ : X → X ⊕ Unit := open Classical in fun x => if x ∈ A then .inl (T x) else .inr ()
    let K := ⌊(L-1)/2⌋₊
    ∃ F : X → X ⊕ Unit, Measurable F ∧
      (∀ x y, F x = .inl y → ∃ a : Γ, x ∈ D a ∧ a • x = y) ∧
      (∀ U : Set X, MeasurableSet U → μ (F ⁻¹' (Sum.inl '' U)) ≤ ν U) ∧
      (∀ᵐ x ∂μ, x ∈ A → ∃ y, F x = .inl y) ∧
      max ((slotGraph μ f₀).real univ) (((K : ℝ)+1)/((K : ℝ)+2)*v) ≤ (slotGraph μ F).real univ ∧
      ((slotGraph μ F).toSignedMeasure-(slotGraph μ f₀).toSignedMeasure).totalVariation.real univ
        ≤ L*((slotGraph μ F).real univ-(slotGraph μ f₀).real univ) := by
  let W := orbitFlooredFractionalMasses μ ν D
  have hWA : μ.real A ∈ W := countable_pmp_map_mass_is_floored_fractional μ ν D hD hm hp A hA T hT hSafe hCap
  have hWbd : BddAbove W := by
    refine ⟨μ.real univ,?_⟩
    intro w hw
    obtain ⟨π,_,hπm,_,hπμ,_⟩ := hw
    rw [← hπm]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    have he : π univ = π.map Prod.fst univ := by rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ]
    exact he.trans_le (hπμ univ)
  have hW : IsLUB W (sSup W) := isLUB_csSup ⟨_,hWA⟩ hWbd
  have hVw : v ≤ sSup W := by
    apply hV.2
    intro m hm'
    obtain ⟨B,U,hB,hU,he,hs,hc⟩ := hm'
    rw [← he]
    exact hW.1 (countable_pmp_map_mass_is_floored_fractional μ ν D hD hm hp B hB U hU hs hc)
  obtain ⟨F,hF,hSafe',hCap',hGrow,hMass,hPrice⟩ :=
    countable_pmp_action_deterministic_tradeoff μ ν D hD hm hp A hA T hT hSafe hCap L (sSup W) hL hW
  refine ⟨F,hF,hSafe',hCap',hGrow,?_,hPrice⟩
  exact (max_le_max (le_refl _) (mul_le_mul_of_nonneg_left hVw (by positivity))).trans hMass

end InvariantsUniversality.Transport.Frontier

#print axioms InvariantsUniversality.Transport.Frontier.countable_pmp_action_deterministic_tradeoff_original_value

open Set Filter
open scoped Topology

namespace InvariantsUniversality.Transport.Frontier

universe u v

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The required Baire-category coset fact follows by taking two
residual translates of the same open approximation. -/
theorem baire_nonmeagre_subgroup_open [BaireSpace G]
    (H : Subgroup G) (hH : BaireMeasurableSet (H : Set G)) (hn : ¬ IsMeagre (H : Set G)) :
    IsOpen (H : Set G) := by
  obtain ⟨V,hV,hHV⟩ := hH.residualEq_isOpen
  have hVn : V.Nonempty := by
    by_contra! h
    apply hn
    rw [h] at hHV
    exact (eventuallyEqSet_empty.mp hHV)
  obtain ⟨b,hb⟩ := hVn
  let U := (fun g : G => g*b) ⁻¹' V
  have hU : IsOpen U := hV.preimage (continuous_mul_const b)
  have hU1 : (1 : G) ∈ U := by simpa [U] using hb
  have hUH : U ⊆ (H : Set G) := by
    intro a ha
    let W := V ∩ (fun t => a*t) ⁻¹' V
    have hWo : IsOpen W := hV.inter (hV.preimage (continuous_const_mul a))
    have hWn : W.Nonempty := ⟨b,hb,ha⟩
    have hr : ∀ᶠ t in residual G, t ∈ H ↔ t ∈ V :=
      Filter.eventuallyEqSet_iff.mp hHV
    have hrs : ∀ᶠ t in residual G, a*t ∈ H ↔ a*t ∈ V :=
      (tendsto_residual_of_isOpenMap (continuous_const_mul a) (isOpenMap_mul_left a)).eventually hr
    have hh : {t : G | (t ∈ H ↔ t ∈ V) ∧ (a*t ∈ H ↔ a*t ∈ V)} ∈ residual G := hr.and hrs
    obtain ⟨c,hcw,hc⟩ := (dense_of_mem_residual hh).inter_open_nonempty W hWo hWn
    have hcH := hc.1.mpr hcw.1
    have hacH := hc.2.mpr hcw.2
    have he := H.mul_mem hacH (H.inv_mem hcH)
    change a ∈ H
    simpa only [mul_inv_cancel_right] using he
  apply isOpen_iff_mem_nhds.mpr
  intro a ha
  let B := (fun t => a⁻¹*t) ⁻¹' U
  have hB : IsOpen B := hU.preimage (continuous_const_mul _)
  have haB : a ∈ B := by simpa [B] using hU1
  refine mem_of_superset (hB.mem_nhds haB) ?_
  intro w hw
  have hv : a⁻¹*w ∈ H := hUH hw
  change w ∈ H
  simpa only [mul_inv_cancel_left] using H.mul_mem ha hv

variable [MulAction G X]

/-- Countable orbits have open stabilizers even for a merely Borel
action into a space with measurable singletons. No compatible
continuous-action topology on the outcome space is assumed. -/
theorem countable_borel_orbit_stabilizer_open [BaireSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (x : X) (horbit : (range (fun a : G => a • x)).Countable)
    (ha : Measurable (fun a : G => a • x)) :
    IsOpen {a : G | a • x = x} := by
  classical
  let H : Subgroup G := MulAction.stabilizer G x
  have hH : MeasurableSet (H : Set G) := ha (measurableSet_singleton x)
  let I := range (fun a : G => a • x)
  let _ : Countable I := horbit
  let g (i : I) : G := Classical.choose i.property
  have hg (i : I) : g i • x = i.val := Classical.choose_spec i.property
  have hn : ¬ IsMeagre (H : Set G) := by
    intro h
    have he : (⋃ i : I, (fun a => (g i)⁻¹*a) ⁻¹' (H : Set G)) = univ := by
      apply eq_univ_of_forall
      intro a
      let i : I := ⟨a • x,⟨a,rfl⟩⟩
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      change ((g i)⁻¹*a) • x = x
      rw [mul_smul,show a • x = g i • x from (hg i).symm,inv_smul_smul]
    have hAll := isMeagre_iUnion (fun i : I => h.preimage_of_isOpenMap
      (continuous_const_mul (g i)⁻¹) (isOpenMap_mul_left (g i)⁻¹))
    rw [he] at hAll
    have hd := dense_of_mem_residual hAll
    have hzero : (∅ : Set G).Nonempty := by
      rw [compl_univ] at hd
      exact hd.nonempty
    exact hzero.ne_empty rfl
  exact baire_nonmeagre_subgroup_open H hH.baireMeasurableSet hn

omit [IsTopologicalGroup G] in
/-- One fixed countable dense group of translators suffices. Its
image need not act freely or index any orbit injectively. -/
theorem dense_countable_translator_hom [TopologicalSpace.SeparableSpace G] :
    ∃ (Γ : Type u) (_ : Group Γ) (_ : Countable Γ) (φ : Γ →* G), Dense (range φ) := by
  obtain ⟨S,hS,hSd⟩ := TopologicalSpace.exists_countable_dense G
  let _ : Countable S := hS
  let φ : FreeGroup S →* G := FreeGroup.lift Subtype.val
  refine ⟨FreeGroup S,inferInstance,?_,φ,hSd.mono ?_⟩
  · unfold FreeGroup
    infer_instance
  · intro x hx
    exact ⟨FreeGroup.of ⟨x,hx⟩,FreeGroup.lift_apply_of⟩

/-- An open displacement survives replacement by the single dense
translator group, literally on each countable orbit. -/
theorem open_displacement_countable_translators
    [BaireSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    {Γ : Type*} [Group Γ] (φ : Γ →* G) (hφ : Dense (range φ))
    (x y : X) (horbit : (range (fun a : G => a • x)).Countable)
    (ha : Measurable (fun a : G => a • x)) (V : Set G) (hV : IsOpen V) :
    (∃ a ∈ V, a • x = y) ↔ ∃ b : Γ, φ b ∈ V ∧ φ b • x = y := by
  constructor
  · rintro ⟨a,haV,haxy⟩
    have hH := countable_borel_orbit_stabilizer_open x horbit ha
    let W := V ∩ (fun g => a⁻¹*g) ⁻¹' {g : G | g • x = x}
    have hW : IsOpen W := hV.inter (hH.preimage (continuous_const_mul a⁻¹))
    have hWn : W.Nonempty := ⟨a,haV,by
      change (a⁻¹*a) • x = x
      rw [inv_mul_cancel,one_smul]⟩
    obtain ⟨g,hgW,hgφ⟩ := hφ.inter_open_nonempty W hW hWn
    obtain ⟨b,rfl⟩ := hgφ
    refine ⟨b,hgW.1,?_⟩
    have he : (a⁻¹*φ b) • x = x := hgW.2
    calc
      φ b • x = a • ((a⁻¹*φ b) • x) := by rw [smul_smul,mul_inv_cancel_left]
      _ = y := by rw [he]; exact haxy
  · rintro ⟨b,hb,he⟩
    exact ⟨φ b,hb,he⟩

end InvariantsUniversality.Transport.Frontier


open Set Filter TopologicalSpace MeasurableSpace
open scoped Topology

namespace InvariantsUniversality.Transport.Frontier

variable {G X : Type*} [TopologicalSpace G] [BaireSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X]

/-- Relative nonmeagerness of a complement has a single open witness,
equivalently one of the fixed countable basic neighborhoods. -/
theorem nonmeagre_complement_basis (S U : Set G) (hS : MeasurableSet S) (hU : IsOpen U) :
    ¬ IsMeagre (U ∩ Sᶜ) ↔ ∃ V ∈ countableBasis G, V.Nonempty ∧ V ⊆ U ∧ IsMeagre (V ∩ S) := by
  obtain ⟨O,hO,hSO⟩ := hS.compl.residualEq_isOpen
  have hGood : ∀ᶠ x in residual G, x ∈ Sᶜ ↔ x ∈ O := eventuallyEqSet_iff.mp hSO
  have hBad : IsMeagre ({x | x ∈ Sᶜ ↔ x ∈ O}ᶜ) := by
    rw [IsMeagre,compl_compl]
    exact hGood
  constructor
  · intro h
    have hOUn : (U ∩ O).Nonempty := by
      by_contra! hEmpty
      apply h
      apply hBad.mono
      rintro x ⟨hxU,hxS⟩ hxGood
      exact (eq_empty_iff_forall_notMem.mp hEmpty) x ⟨hxU,(show x ∈ Sᶜ ↔ x ∈ O from hxGood).mp hxS⟩
    obtain ⟨x,hx⟩ := hOUn
    obtain ⟨V,hV,hxV,hVO⟩ := (isBasis_countableBasis G).exists_subset_of_mem_open hx (hU.inter hO)
    refine ⟨V,hV,⟨x,hxV⟩,hVO.trans inter_subset_left,hBad.mono ?_⟩
    rintro z ⟨hzV,hzS⟩ hzGood
    exact ((show z ∈ Sᶜ ↔ z ∈ O from hzGood).mpr (hVO hzV).2) hzS
  · rintro ⟨V,hV,hVn,hVU,hVS⟩ hS'
    have he : (V ∩ S) ∪ (V ∩ Sᶜ) = V := by rw [← inter_union_distrib_left,union_compl_self,inter_univ]
    have hm := hVS.union (hS'.mono (inter_subset_inter_left _ hVU))
    rw [he] at hm
    exact not_isMeagre_of_isOpen (isOpen_of_mem_countableBasis hV) hVn hm

/-- Parameter Borel Vaught transform for a measurable product.
Sections vary over an arbitrary measurable base; only the category
coordinate has a Baire topology and a countable basis. -/
theorem measurableSet_nonmeagre_sections (E : Set (G × X)) (hE : MeasurableSet E) :
    ∀ U : Set G, IsOpen U → MeasurableSet {x : X | ¬ IsMeagre (U ∩ {g : G | (g,x) ∈ E})} := by
  classical
  let C := Set.image2 (· ×ˢ ·) { s : Set G | MeasurableSet s } { t : Set X | MeasurableSet t }
  have hu : MeasurableSpace.generateFrom C = (inferInstance : MeasurableSpace (G × X)) := generateFrom_prod
  have hGen : GenerateMeasurable C E := by
    change @MeasurableSet (G × X) (MeasurableSpace.generateFrom C) E
    rw [hu]
    exact hE
  have hSec {S : Set (G × X)} (h : GenerateMeasurable C S) (x : X) :
      MeasurableSet {g : G | (g,x) ∈ S} := by
    have hh : MeasurableSet S :=
      (congrArg (fun m : MeasurableSpace (G × X) => @MeasurableSet (G × X) m S) hu).mp h
    exact (measurable_id.prodMk measurable_const) hh
  clear hE
  induction hGen with
  | basic B hB =>
    obtain ⟨s,hs,t,ht,rfl⟩ := hB
    intro U _
    have he : {x : X | ¬ IsMeagre (U ∩ {g : G | (g,x) ∈ s ×ˢ t})} =
        if IsMeagre (U ∩ s) then ∅ else t := by
      ext x
      by_cases hx : x ∈ t
      · have hsec : {g : G | (g,x) ∈ s ×ˢ t} = s := by ext y; simp [hx]
        rw [mem_ofPred_eq,hsec]
        by_cases hm : IsMeagre (U ∩ s) <;> simp [hm,hx]
      · have hsec : {g : G | (g,x) ∈ s ×ˢ t} = ∅ := by ext y; simp [hx]
        rw [mem_ofPred_eq,hsec,inter_empty]
        have he0 : IsMeagre (∅ : Set G) := by simp [IsMeagre]
        by_cases hm : IsMeagre (U ∩ s) <;> simp [he0,hm,hx]
    rw [he]
    split
    · exact MeasurableSet.empty
    · exact ht
  | empty =>
    intro U _
    have he : {x : X | ¬ IsMeagre (U ∩ {g : G | (g,x) ∈ (∅ : Set (G × X))})} = ∅ := by
      ext x
      simp [IsMeagre]
    rw [he]
    exact MeasurableSet.empty
  | compl B hB ih =>
    intro U hU
    let I := {V : countableBasis G // V.val.Nonempty ∧ V.val ⊆ U}
    let _ : Countable (countableBasis G) := countable_countableBasis G
    have he : {x : X | ¬ IsMeagre (U ∩ {g : G | (g,x) ∈ Bᶜ})} =
        ⋃ V : I, {x : X | ¬ IsMeagre (V.val.val ∩ {g : G | (g,x) ∈ B})}ᶜ := by
      ext x
      have he' : {g : G | (g,x) ∈ Bᶜ} = {g : G | (g,x) ∈ B}ᶜ := rfl
      rw [mem_ofPred_eq,he',nonmeagre_complement_basis _ U (hSec hB x) hU,mem_iUnion]
      exact ⟨fun ⟨V,hV,hVn,hVU,hm⟩ => ⟨⟨⟨V,hV⟩,hVn,hVU⟩,not_not.mpr hm⟩,
        fun ⟨V,hV⟩ => ⟨V.val.val,V.val.property,V.property.1,V.property.2,not_not.mp hV⟩⟩
    rw [he]
    exact MeasurableSet.iUnion fun V => (ih V.val.val (isOpen_of_mem_countableBasis V.val.property)).compl
  | iUnion B hB ih =>
    intro U hU
    have he : {x : X | ¬ IsMeagre (U ∩ {g : G | (g,x) ∈ ⋃ i, B i})} =
        ⋃ i, {x : X | ¬ IsMeagre (U ∩ {g : G | (g,x) ∈ B i})} := by
      ext x
      have hh : U ∩ {g : G | (g,x) ∈ ⋃ i, B i} = ⋃ i, U ∩ {g : G | (g,x) ∈ B i} := by
        ext y
        simp only [mem_inter_iff,mem_ofPred_eq,mem_iUnion]
        exact ⟨fun ⟨hy,i,hi⟩ => ⟨i,hy,hi⟩,fun ⟨i,hy,hi⟩ => ⟨hy,i,hi⟩⟩
      rw [mem_ofPred_eq,hh,mem_iUnion]
      constructor
      · intro hn
        by_contra! h
        exact hn (isMeagre_iUnion (fun i => not_not.mp (h i)))
      · rintro ⟨i,hi⟩ hm
        exact hi (hm.mono (subset_iUnion (fun j => U ∩ {g : G | (g,x) ∈ B j}) i))
    rw [he]
    exact MeasurableSet.iUnion fun i => ih i U hU

end InvariantsUniversality.Transport.Frontier


open Set Filter MeasureTheory TopologicalSpace MeasurableSpace
open scoped Topology

namespace InvariantsUniversality.Transport.Frontier

variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [BaireSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace X] [MeasurableSingletonClass X] [MulAction G X]

def countableOrbitSet : Set X := {x | (range (fun a : G => a • x)).Countable}

omit [BaireSpace G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem orbit_countable_of_open_stabilizer (x : X) (hH : IsOpen {a : G | a • x = x}) :
    (range (fun a : G => a • x)).Countable := by
  obtain ⟨Γ,_,_,φ,hφ⟩ := dense_countable_translator_hom (G := G)
  apply (countable_range (fun b : Γ => φ b • x)).mono
  rintro _ ⟨a,rfl⟩
  let U := (fun g => a⁻¹*g) ⁻¹' {g : G | g • x = x}
  have hU : IsOpen U := hH.preimage (continuous_const_mul a⁻¹)
  have hUa : a ∈ U := by
    change (a⁻¹*a) • x = x
    rw [inv_mul_cancel,one_smul]
  obtain ⟨g,hgU,hgφ⟩ := hφ.inter_open_nonempty U hU ⟨a,hUa⟩
  obtain ⟨b,rfl⟩ := hgφ
  refine ⟨b,?_⟩
  have he : (a⁻¹*φ b) • x = x := hgU
  calc
    φ b • x = a • ((a⁻¹*φ b) • x) := by rw [smul_smul,mul_inv_cancel_left]
    _ = a • x := by rw [he]

theorem countable_orbit_iff_stabilizer_nonmeagre (x : X) (h : Measurable (fun a : G => a • x)) :
    (range (fun a : G => a • x)).Countable ↔ ¬ IsMeagre {a : G | a • x = x} := by
  have hM : MeasurableSet {a : G | a • x = x} := h (measurableSet_singleton _)
  constructor
  · intro hc
    exact not_isMeagre_of_isOpen (countable_borel_orbit_stabilizer_open x hc h) ⟨1,one_smul G x⟩
  · intro hn
    exact orbit_countable_of_open_stabilizer x
      (baire_nonmeagre_subgroup_open (MulAction.stabilizer G x) hM.baireMeasurableSet hn)

/-- The set supporting the printed countable-orbit branch is Borel
for a genuine jointly Borel action, with no continuous realization
of the outcome topology assumed. -/
theorem measurableSet_countableOrbitSet [MeasurableEq X]
    (hm : Measurable (fun p : G × X => p.1 • p.2)) :
    MeasurableSet (countableOrbitSet (G := G) (X := X)) := by
  have hE : MeasurableSet {p : G × X | p.1 • p.2 = p.2} := measurableSet_eq_fun hm measurable_snd
  have he : countableOrbitSet (G := G) (X := X) =
      {x | ¬IsMeagre ((univ : Set G) ∩ {a : G | (a,x).1 • (a,x).2 = (a,x).2})} := by
    ext x
    simp only [countableOrbitSet,mem_ofPred_eq,univ_inter]
    exact countable_orbit_iff_stabilizer_nonmeagre x (hm.comp (measurable_id.prodMk measurable_const))
  rw [he]
  exact measurableSet_nonmeagre_sections _ hE _ isOpen_univ

omit [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem countableOrbitSet_invariant (a : G) (x : X) :
    a • x ∈ countableOrbitSet (G := G) ↔ x ∈ countableOrbitSet (G := G) := by
  have he : range (fun g : G => g • (a • x)) = range (fun g : G => g • x) := by
    ext y
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨g*a,mul_smul g a x⟩
    · rintro ⟨g,rfl⟩
      exact ⟨g*a⁻¹,by change (g*a⁻¹) • (a • x) = g • x; rw [mul_smul,inv_smul_smul]⟩
  change (range (fun g : G => g • (a • x))).Countable ↔ (range (fun g : G => g • x)).Countable
  rw [he]

end InvariantsUniversality.Transport.Frontier

#print axioms InvariantsUniversality.Transport.Frontier.measurableSet_nonmeagre_sections
#print axioms InvariantsUniversality.Transport.Frontier.measurableSet_countableOrbitSet
#print axioms InvariantsUniversality.Transport.Frontier.countableOrbitSet_invariant



open Set MeasureTheory Filter Function TopologicalSpace
open scoped ENNReal BigOperators Topology

namespace InvariantsUniversality.Transport.Frontier

universe w
variable {G : Type w} {X J : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MulAction G X]
  [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace J] [Countable J] [MeasurableSingletonClass J]

/-- The actual countable branch of the printed relation: an open
displacement selected by the two colors, and the Borel disagreement
test. The latter can be any Borel relation at this stage. -/
def printedCountableOrbitAllowed (c : X → J) (W : J → J → Set G) (B : Set (X × X))
    (x y : X) : Prop :=
  x ∈ countableOrbitSet (G := G) ∧ (x,y) ∈ B ∧
    ∃ a ∈ W (c x) (c y), a • x = y

def printedCountableOrbitMasses (μ ν : Measure X) (c : X → J) (W : J → J → Set G)
    (B : Set (X × X)) : Set ℝ :=
  {m | ∃ A : Set X, ∃ T : X → X, MeasurableSet A ∧ Measurable T ∧
    (μ.restrict (countableOrbitSet (G := G))).real A = m ∧
    (∀ x ∈ A, printedCountableOrbitAllowed c W B x (T x)) ∧
    ((μ.restrict (countableOrbitSet (G := G))).restrict A).map T ≤ ν.restrict (countableOrbitSet (G := G))}

/-- The countable-orbit deterministic branch of the printed frontier,
for the actual jointly Borel spatial action and original open-displacement
and disagreement tests. Both budgets are restricted to the invariant
countable-orbit component. -/
theorem printed_countable_orbit_deterministic_tradeoff
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : Measurable (fun p : G × X => p.1 • p.2))
    (hp : ∀ a : G, μ.map (fun x : X => a • x) = μ)
    (c : X → J) (hc : Measurable c) (W : J → J → Set G) (hW : ∀ i j, IsOpen (W i j))
    (B : Set (X × X)) (hB : MeasurableSet B)
    (A : Set X) (hA : MeasurableSet A) (T : X → X) (hT : Measurable T)
    (hSafe : ∀ x ∈ A, printedCountableOrbitAllowed c W B x (T x))
    (hCap : ((μ.restrict (countableOrbitSet (G := G))).restrict A).map T ≤ ν.restrict (countableOrbitSet (G := G)))
    (L v : ℝ) (hL : 1 ≤ L) (hV : IsLUB (printedCountableOrbitMasses μ ν c W B) v) :
    let μC := μ.restrict (countableOrbitSet (G := G))
    let νC := ν.restrict (countableOrbitSet (G := G))
    let f₀ : X → X ⊕ Unit := open Classical in fun x => if x ∈ A then .inl (T x) else .inr ()
    let K := ⌊(L-1)/2⌋₊
    ∃ F : X → X ⊕ Unit, Measurable F ∧
      (∀ x y, F x = .inl y → printedCountableOrbitAllowed c W B x y) ∧
      (∀ U : Set X, MeasurableSet U → μC (F ⁻¹' (Sum.inl '' U)) ≤ νC U) ∧
      (∀ᵐ x ∂μC, x ∈ A → ∃ y, F x = .inl y) ∧
      max ((slotGraph μC f₀).real univ) (((K : ℝ)+1)/((K : ℝ)+2)*v) ≤ (slotGraph μC F).real univ ∧
      ((slotGraph μC F).toSignedMeasure-(slotGraph μC f₀).toSignedMeasure).totalVariation.real univ
        ≤ L*((slotGraph μC F).real univ-(slotGraph μC f₀).real univ) := by
  let C : Set X := countableOrbitSet (G := G)
  let μC := μ.restrict C
  let νC := ν.restrict C
  have hC : MeasurableSet C := measurableSet_countableOrbitSet hm
  obtain ⟨Γ,_,_,φ,hφ⟩ := dense_countable_translator_hom (G := G)
  let _ : MulAction Γ X := MulAction.compHom X φ
  let D (a : Γ) : Set X :=
    C ∩ {x | (x,(φ a) • x) ∈ B} ∩ {x | φ a ∈ W (c x) (c ((φ a) • x))}
  have hmΓ (a : Γ) : Measurable (fun x : X => a • x) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hD (a : Γ) : MeasurableSet (D a) := by
    have hW_set : MeasurableSet {p : J × J | φ a ∈ W p.1 p.2} :=
      (Set.to_countable _).measurableSet
    exact (hC.inter ((measurable_id.prodMk (hmΓ a)) hB)).inter
      ((hc.prodMk (hc.comp (hmΓ a))) hW_set)
  have hpΓ (a : Γ) : μC.map (fun x : X => a • x) = μC := by
    have he : (fun x : X => (φ a) • x) ⁻¹' C = C := by
      ext x
      exact countableOrbitSet_invariant (φ a) x
    have hm' : Measurable (fun x : X => (φ a) • x) := hmΓ a
    change (μ.restrict C).map (fun x : X => (φ a) • x) = μC
    rw [← he,← Measure.restrict_map hm' hC,hp]
  have hR (x y : X) : printedCountableOrbitAllowed c W B x y ↔
      ∃ a : Γ, x ∈ D a ∧ a • x = y := by
    constructor
    · rintro ⟨hxc,hxy,h⟩
      have horb : (range (fun a : G => a • x)).Countable := hxc
      have hae : Measurable (fun p : G => p • x) :=
        hm.comp (measurable_id.prodMk measurable_const)
      obtain ⟨a,ha,he⟩ := (open_displacement_countable_translators φ hφ x y horb hae _ (hW _ _)).mp h
      refine ⟨a,?_,he⟩
      have hxy' : (x, (φ a) • x) ∈ B := he.symm ▸ hxy
      have ha' : φ a ∈ W (c x) (c ((φ a) • x)) := by rwa [he]
      exact ⟨⟨hxc,hxy'⟩,ha'⟩
    · rintro ⟨a,⟨⟨hxc,hxy⟩,ha⟩,he⟩
      change (φ a) • x = y at he
      exact ⟨hxc,he ▸ hxy,φ a,he ▸ ha,he⟩
  have hV' : IsLUB (orbitOriginalDeterministicMasses μC νC D) v := by
    have he : orbitOriginalDeterministicMasses μC νC D = printedCountableOrbitMasses μ ν c W B := by
      ext m
      constructor
      · rintro ⟨A₁,T₁,hA₁,hT₁,hMass,hS,hBgt⟩
        exact ⟨A₁,T₁,hA₁,hT₁,hMass,(fun x hx => (hR _ _).mpr (hS x hx)),hBgt⟩
      · rintro ⟨A₁,T₁,hA₁,hT₁,hMass,hS,hBgt⟩
        exact ⟨A₁,T₁,hA₁,hT₁,hMass,(fun x hx => (hR _ _).mp (hS x hx)),hBgt⟩
    rwa [he]
  obtain ⟨F,hF,hFS,hFC,hGrow,hMass,hPrice⟩ :=
    countable_pmp_action_deterministic_tradeoff_original_value μC νC D hD hmΓ hpΓ A hA T hT
      (fun x hx => (hR _ _).mp (hSafe x hx)) hCap L v hL hV'
  exact ⟨F,hF,fun x y h => (hR x y).mpr (hFS x y h),hFC,hGrow,hMass,hPrice⟩

end InvariantsUniversality.Transport.Frontier

#print axioms InvariantsUniversality.Transport.Frontier.printed_countable_orbit_deterministic_tradeoff


open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.Frontier

variable {X : Type*} [MeasurableSpace X]

def sumValueOr (x₀ : X) : X ⊕ Unit → X := Sum.elim id (fun _ => x₀)

theorem measurable_sumValueOr (x₀ : X) : Measurable (sumValueOr x₀) :=
  measurable_id.sumElim measurable_const

theorem slotGraph_to_physical (μ : Measure X) (x₀ : X) (F : X → X ⊕ Unit) (mF : Measurable F) :
    (slotGraph μ F).map (fun p => (p.1,sumValueOr x₀ p.2)) =
      partialGraphLaw μ (F ⁻¹' (Sum.inl '' (univ : Set X))) (sumValueOr x₀ ∘ F) := by
  unfold slotGraph partialGraphLaw
  have mφ : Measurable (fun p : X × (X ⊕ Unit) => (p.1,sumValueOr x₀ p.2)) :=
    measurable_fst.prodMk ((measurable_sumValueOr x₀).comp measurable_snd)
  have mG : Measurable (fun x : X => (x,F x)) := measurable_id.prodMk mF
  rw [Measure.map_map mφ mG]
  rfl

theorem slotGraph_physical_old (μ : Measure X) (x₀ : X)
    {A : Set X} (mA : MeasurableSet A) {T : X → X} (mT : Measurable T) :
    let F₀ : X → X ⊕ Unit := open Classical in fun x => if x ∈ A then .inl (T x) else .inr ()
    (slotGraph μ F₀).map (fun p => (p.1,sumValueOr x₀ p.2)) = partialGraphLaw μ A T := by
  classical
  dsimp only
  let F₀ : X → X ⊕ Unit := fun x => if x ∈ A then .inl (T x) else .inr ()
  change (slotGraph μ F₀).map _ = _
  have mF : Measurable F₀ := (measurable_inl.comp mT).ite mA measurable_const
  have hA : F₀ ⁻¹' (Sum.inl '' (univ : Set X)) = A := by
    ext x
    by_cases hx : x ∈ A <;> simp [F₀,hx]
  rw [slotGraph_to_physical μ x₀ F₀ mF,hA]
  exact partialGraphLaw_congr μ mA (fun x hx => by simp [F₀,hx,sumValueOr])

theorem mapBudget_countable_exact
    {G : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
    (μ ν : Measure X) (c : X → ℕ) (W : ℕ → ℕ → Set G) (B : Set (X × X)) :
    printedCountableOrbitMasses μ ν c W B =
      mapBudgetMasses (μ.restrict (countableOrbitSet (G := G))) (ν.restrict (countableOrbitSet (G := G)))
        {p | printedCountableOrbitAllowed c W B p.1 p.2} := by
  ext s
  constructor
  · rintro ⟨A,T,mA,mT,hm,hR,hν⟩
    refine ⟨A,T,mA,mT,hR,?_,?_⟩
    · rwa [partialGraphLaw_target _ _ mT]
    · unfold Measure.real at *
      rwa [partialGraphLaw_mass _ _ mT]
  · rintro ⟨A,T,mA,mT,hR,hν,hm⟩
    refine ⟨A,T,mA,mT,?_,hR,?_⟩
    · unfold Measure.real at *
      rwa [partialGraphLaw_mass _ _ mT] at hm
    · rwa [partialGraphLaw_target _ _ mT] at hν

/-- The integer-slot endpoint exported in original physical graph-law
coordinates, with no index slot included in the variation comparison. -/
theorem printed_countable_orbit_frontier_physical
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [MulAction G X] [StandardBorelSpace X] [Nonempty X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : Measurable (fun p : G × X => p.1 • p.2))
    (hp : ∀ a : G, μ.map (fun x : X => a • x) = μ)
    (c : X → ℕ) (hc : Measurable c) (W : ℕ → ℕ → Set G) (hW : ∀ i j, IsOpen (W i j))
    (B : Set (X × X)) (hB : MeasurableSet B)
    (A : Set X) (hA : MeasurableSet A) (T : X → X) (hT : Measurable T)
    (hSafe : ∀ x ∈ A, printedCountableOrbitAllowed c W B x (T x))
    (hCap : (partialGraphLaw (μ.restrict (countableOrbitSet (G := G))) A T).snd ≤
      ν.restrict (countableOrbitSet (G := G)))
    (L v : ℝ) (hL : 1 ≤ L) (hV : IsLUB (printedCountableOrbitMasses μ ν c W B) v) :
    let D := countableOrbitSet (G := G) (X := X)
    let μC := μ.restrict D
    let νC := ν.restrict D
    let K := ⌊(L-1)/2⌋₊
    ∃ (A' : Set X) (U : X → X), MeasurableSet A' ∧ Measurable U ∧
      (∀ x ∈ A', printedCountableOrbitAllowed c W B x (U x)) ∧
      (partialGraphLaw μC A' U).snd ≤ νC ∧
      (∀ᵐ x ∂μC, x ∈ A → x ∈ A') ∧
      max ((partialGraphLaw μC A T).real univ) (((K : ℝ)+1)/((K : ℝ)+2)*v) ≤
        (partialGraphLaw μC A' U).real univ ∧
      lawVariation (partialGraphLaw μC A' U) (partialGraphLaw μC A T) ≤
        L * ((partialGraphLaw μC A' U).real univ-(partialGraphLaw μC A T).real univ) := by
  classical
  let := TopologicalSpace.upgradeIsCompletelyMetrizable G
  let D := countableOrbitSet (G := G) (X := X)
  let μC := μ.restrict D
  let νC := ν.restrict D
  let K := ⌊(L-1)/2⌋₊
  simp only
  have hCap' : (μC.restrict A).map T ≤ νC := by
    rw [← partialGraphLaw_target μC A hT]
    exact hCap
  obtain ⟨F,mF,hR,hTarget,hDom,hGain,hCost⟩ :=
    printed_countable_orbit_deterministic_tradeoff μ ν hm hp c hc W hW B hB A hA T hT hSafe hCap' L v hL hV
  let x₀ := Classical.choice ‹Nonempty X›
  let φ (p : X × (X ⊕ Unit)) := (p.1,sumValueOr x₀ p.2)
  have mφ : Measurable φ := measurable_fst.prodMk ((measurable_sumValueOr x₀).comp measurable_snd)
  let A' := F ⁻¹' (Sum.inl '' (univ : Set X))
  let U := sumValueOr x₀ ∘ F
  let F₀ : X → X ⊕ Unit := fun x => if x ∈ A then .inl (T x) else .inr ()
  have mA' : MeasurableSet A' := mF MeasurableSet.univ.inl_image
  have mU : Measurable U := (measurable_sumValueOr x₀).comp mF
  have eNew : (slotGraph μC F).map φ = partialGraphLaw μC A' U := slotGraph_to_physical μC x₀ F mF
  have eOld : (slotGraph μC F₀).map φ = partialGraphLaw μC A T := slotGraph_physical_old μC x₀ hA hT
  have hCmp : lawVariation (partialGraphLaw μC A' U) (partialGraphLaw μC A T) ≤
      lawVariation (slotGraph μC F) (slotGraph μC F₀) := by
    rw [lawVariation_congr eNew.symm eOld.symm]
    exact slot_graph_projection_contracts_full_variation _ _ φ mφ
  have mass {P : Measure (X × (X ⊕ Unit))} : (P.map φ).real univ = P.real univ := by
    rw [Measure.real,Measure.map_apply mφ MeasurableSet.univ,preimage_univ]
    rfl
  have mNew : (partialGraphLaw μC A' U).real univ = (slotGraph μC F).real univ := by rw [← eNew,mass]
  have mOld : (partialGraphLaw μC A T).real univ = (slotGraph μC F₀).real univ := by rw [← eOld,mass]
  refine ⟨A',U,mA',mU,?_,?_,?_,?_,?_⟩
  · rintro x ⟨y,_,hy⟩
    simpa [U,hy.symm,sumValueOr] using hR x y hy.symm
  · rw [partialGraphLaw_target μC A' mU]
    apply Measure.le_iff.mpr
    intro S mS
    rw [Measure.map_apply mU mS,Measure.restrict_apply (mU mS)]
    have hEq : U ⁻¹' S ∩ A' = F ⁻¹' (Sum.inl '' S) := by
      ext x
      constructor
      · rintro ⟨hx,⟨y,_,hy⟩⟩
        exact ⟨y,by simpa [U,hy.symm,sumValueOr] using hx,hy⟩
      · rintro ⟨y,hy,he⟩
        exact ⟨by simpa [U,he.symm,sumValueOr] using hy,⟨y,mem_univ _,he⟩⟩
    rw [hEq]
    exact hTarget S mS
  · filter_upwards [hDom] with x hx ha
    obtain ⟨y,hy⟩ := hx ha
    exact ⟨y,mem_univ _,hy.symm⟩
  · rw [mOld,mNew]
    exact hGain
  · apply hCmp.trans
    rw [mNew,mOld]
    exact hCost

#print axioms printed_countable_orbit_frontier_physical

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.Frontier
open InvariantsUniversality.Transport.SharpRepair

def observedDisagreementSet {X K : Type*} (color : X → ℕ) (E : K → Set (X × X))
    (Family : ℕ → ℕ → Set (Set K)) : Set (X × X) :=
  {p | {e | p ∉ E e} ∈ Family (color p.1) (color p.2)}

theorem measurable_observedDisagreementSet {X K : Type*} [MeasurableSpace X] [Finite K]
    {color : X → ℕ} (mc : Measurable color) (E : K → Set (X × X))
    (mE : ∀ e, MeasurableSet (E e)) (Family : ℕ → ℕ → Set (Set K)) :
    MeasurableSet (observedDisagreementSet color E Family) := by
  classical
  let Q (I : Set K) := ⋂ e : K, (if e ∈ I then (E e)ᶜ else E e)
  have mQ (I : Set K) : MeasurableSet (Q I) :=
    MeasurableSet.iInter (fun e => by split <;> first | exact (mE e).compl | exact mE e)
  let R (i j : ℕ) := {p : X × X | color p.1 = i ∧ color p.2 = j}
  have mR (i j : ℕ) : MeasurableSet (R i j) :=
    ((measurableSet_singleton i).preimage (mc.comp measurable_fst)).inter
    ((measurableSet_singleton j).preimage (mc.comp measurable_snd))
  have eQ (p : X × X) (I : Set K) : p ∈ Q I ↔ I = {e | p ∉ E e} := by
    rw [Set.ext_iff]
    simp only [Q, mem_iInter, mem_ofPred_eq]
    constructor
    · intro h e
      specialize h e
      by_cases hi : e ∈ I <;> simpa [hi] using h
    · intro h e
      specialize h e
      by_cases hi : e ∈ I <;> simpa [hi] using h
  have e : observedDisagreementSet color E Family =
      ⋃ i, ⋃ j, ⋃ I : Set K, if I ∈ Family i j then R i j ∩ Q I else ∅ := by
    ext p
    simp only [mem_iUnion]
    constructor
    · intro hp
      change {e | p ∉ E e} ∈ Family (color p.1) (color p.2) at hp
      exact ⟨color p.1,color p.2,{e | p ∉ E e},
        by rw [ite_eq_left hp]; exact ⟨⟨rfl,rfl⟩,(eQ _ _).2 rfl⟩⟩
    · rintro ⟨i,j,I,h⟩
      by_cases hh : I ∈ Family i j
      · rw [ite_eq_left hh] at h
        obtain ⟨⟨hi,hj⟩,hq⟩ := h
        change {e | p ∉ E e} ∈ Family (color p.1) (color p.2)
        rwa [hi,hj,← (eQ _ _).1 hq]
      · rw [ite_eq_right hh] at h
        exact h.elim
  rw [e]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun I => by split <;> first | exact (mR i j).inter (mQ I) | exact MeasurableSet.empty

/-- The deterministic half of printed Theorem 14.3.2. The countable and
diffuse splits are the actual invariant orbit pieces. The benchmark is
the supremum over all original partial Borel maps, the new graph is
pointwise legal, and only its domain inclusion is modulo source null. -/
theorem printed_action_map_frontier_nonempty_tests {G X K : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [Finite K] [Nonempty K]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MulAction G X]
    (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {A : Set X} (mA : MeasurableSet A) {T : X → X} (mT : Measurable T)
    {color : X → ℕ} (mc : Measurable color) (V : ℕ → ℕ → Set G) (oV : ∀ i j, IsOpen (V i j))
    (E : K → Set (X × X)) (mE : ∀ e, MeasurableSet (E e))
    (hE : ∀ e, Equivalence (fun x y => (x,y) ∈ E e))
    (Family : ℕ → ℕ → Set (Set K)) (hUp : ∀ i j, IsUpperSet (Family i j))
    (oldOK : ∀ x ∈ A, (x,T x) ∈ calibratedOrbitEdge color V E Family)
    (hT : (partialGraphLaw μ A T).snd ≤ ν)
    (L v : ℝ) (hL : 1 ≤ L) (hV : IsLUB (mapBudgetMasses μ ν (calibratedOrbitEdge color V E Family)) v) :
    let k := ⌊(L-1)/2⌋₊
    ∃ (A' : Set X) (U : X → X), MeasurableSet A' ∧ Measurable U ∧
      (∀ᵐ x ∂μ, x ∈ A → x ∈ A') ∧
      (∀ x ∈ A', (x,U x) ∈ calibratedOrbitEdge color V E Family) ∧
      (partialGraphLaw μ A' U).snd ≤ ν ∧
      max ((partialGraphLaw μ A T).real univ) (((k : ℝ)+1)/((k : ℝ)+2)*v) ≤
        (partialGraphLaw μ A' U).real univ ∧
      lawVariation (partialGraphLaw μ A' U) (partialGraphLaw μ A T) ≤
        L * ((partialGraphLaw μ A' U).real univ - (partialGraphLaw μ A T).real univ) := by
  classical
  let := TopologicalSpace.upgradeIsCompletelyMetrizable G
  let k := ⌊(L-1)/2⌋₊
  change ∃ (A' : Set X) (U : X → X), _
  let D := countableOrbitSet (G := G) (X := X)
  let μD := μ.restrict D
  let μN := μ.restrict Dᶜ
  let νD := ν.restrict D
  let νN := ν.restrict Dᶜ
  let R := calibratedOrbitEdge color V E Family
  let B := observedDisagreementSet color E Family
  let RD : Set (X × X) := {p | printedCountableOrbitAllowed color V B p.1 p.2}
  have mD : MeasurableSet D := measurableSet_countableOrbitSet mAct
  have mB : MeasurableSet B := measurable_observedDisagreementSet mc E mE Family
  have hRD (x y : X) : (x,y) ∈ RD ↔ x ∈ D ∧ (x,y) ∈ R := by
    change (x ∈ D ∧ {e | (x,y) ∉ E e} ∈ Family (color x) (color y) ∧ _) ↔
      (x ∈ D ∧ _ ∧ {e | (x,y) ∉ E e} ∈ Family (color x) (color y))
    tauto
  have hEdgeD (x y : X) (h : (x,y) ∈ R) : x ∈ D ↔ y ∈ D := by
    obtain ⟨g,_,hg⟩ := h.1
    change g • x = y at hg
    rw [← hg]
    exact (countableOrbitSet_invariant g x).symm
  have hEdgeN (x y : X) (h : (x,y) ∈ R) : x ∈ Dᶜ ↔ y ∈ Dᶜ :=
    not_congr (hEdgeD x y h)
  have hDiffuse (x : X) (hx : x ∈ Dᶜ) : ¬ IsOpen (MulAction.stabilizer G x : Set G) :=
    fun hs => hx (orbit_countable_of_open_stabilizer x hs)
  have hPresN (g : G) : MeasurePreserving (fun x : X => g • x) μN μN :=
    measurePreserving_restrict_invariant (hμ g) mD.compl
      (fun x => not_congr (countableOrbitSet_invariant g x))
  have hOldD (x : X) (hx : x ∈ A ∩ D) : (x,T x) ∈ RD := (hRD _ _).2 ⟨hx.2,oldOK x hx.1⟩
  have capD : (partialGraphLaw μD (A ∩ D) T).snd ≤ νD :=
    (partialGraph_restrict_target μ mA mD mD mT (fun x hx => hEdgeD _ _ (oldOK x hx))).trans_le
      (Measure.restrict_mono Subset.rfl hT)
  have capN : (partialGraphLaw μN (A ∩ Dᶜ) T).snd ≤ νN :=
    (partialGraph_restrict_target μ mA mD.compl mD.compl mT (fun x hx => hEdgeN _ _ (oldOK x hx))).trans_le
      (Measure.restrict_mono Subset.rfl hT)
  obtain ⟨vD,hvD⟩ := mapBudgetMasses_has_lub μD νD RD
  obtain ⟨vN,hvN⟩ := mapBudgetMasses_has_lub μN νN R
  have hvD' : IsLUB (printedCountableOrbitMasses μ ν color V B) vD := by
    rwa [mapBudget_countable_exact]
  have hv : v ≤ vD+vN := by
    apply hV.2
    rintro m ⟨P,f,mP,mf,hP,hcap,rfl⟩
    have hPdc : ∀ x ∈ P ∩ D, (x,f x) ∈ RD := fun x hx => (hRD _ _).2 ⟨hx.2,hP x hx.1⟩
    have hPN : ∀ x ∈ P ∩ Dᶜ, (x,f x) ∈ R := fun x hx => hP x hx.1
    have cD : (partialGraphLaw μD (P ∩ D) f).snd ≤ νD :=
      (partialGraph_restrict_target μ mP mD mD mf (fun x hx => hEdgeD _ _ (hP x hx))).trans_le
        (Measure.restrict_mono Subset.rfl hcap)
    have cN : (partialGraphLaw μN (P ∩ Dᶜ) f).snd ≤ νN :=
      (partialGraph_restrict_target μ mP mD.compl mD.compl mf (fun x hx => hEdgeN _ _ (hP x hx))).trans_le
        (Measure.restrict_mono Subset.rfl hcap)
    have aD := hvD.1 (show (partialGraphLaw μD (P ∩ D) f).real univ ∈ mapBudgetMasses μD νD RD from
      ⟨_,_,mP.inter mD,mf,hPdc,cD,rfl⟩)
    have aN := hvN.1 (show (partialGraphLaw μN (P ∩ Dᶜ) f).real univ ∈ mapBudgetMasses μN νN R from
      ⟨_,_,mP.inter mD.compl,mf,hPN,cN,rfl⟩)
    rw [partialGraph_split_source μ mP mD mf,measureReal_add_apply]
    exact add_le_add aD aN
  obtain ⟨P,f,mP,mf,hP,hPcap,hDkeep,hDmax,hDcost⟩ := printed_countable_orbit_frontier_physical
    μ ν mAct (fun g => (hμ g).map_eq) color mc V oV B mB (A ∩ D) (mA.inter mD) T mT hOldD capD L vD hL hvD'
  obtain ⟨Q,g,mQ,mg,hNkeep,hQ,hQcap,hNmax,hNcost⟩ := calibrated_diffuse_invariant_frontier
    mAct μN νN hPresN mD.compl hDiffuse (ae_restrict_mem mD.compl)
      (mA.inter mD.compl) mT mc V oV E mE hE Family hUp (fun x hx => oldOK x hx.1) capN k vN hvN
  have hlen : 2*(k : ℝ)+1 ≤ L := (sharp_frontier_length_bounds L hL).1
  have hNnon : 0 ≤ (partialGraphLaw μN Q g).real univ - (partialGraphLaw μN (A ∩ Dᶜ) T).real univ :=
    sub_nonneg.2 ((le_max_left _ _).trans hNmax)
  have hNc := hNcost.trans (mul_le_mul_of_nonneg_right hlen hNnon)
  obtain ⟨A',U,mA',mU,hKeep,hU,hCap,hEq,hCost⟩ := partialGraph_paste_frontier μ ν
    mA mP mQ mD mD mT mf mg R (fun x hx => ((hRD _ _).1 (hP x hx)).2) hQ hDkeep
    (Eventually.of_forall fun _ hx => hNkeep hx) hPcap hQcap L hDcost hNc
  refine ⟨A',U,mA',mU,hKeep,hU,hCap,?_,hCost⟩
  apply max_le
  · rw [hEq,partialGraph_split_source μ mA mD mT, measureReal_add_apply,measureReal_add_apply]
    exact add_le_add ((le_max_left _ _).trans hDmax) ((le_max_left _ _).trans hNmax)
  · have ha : 0 ≤ ((k : ℝ)+1)/((k : ℝ)+2) := by positivity
    rw [hEq,measureReal_add_apply]
    calc
      _ ≤ (((k : ℝ)+1)/((k : ℝ)+2)) * (vD+vN) := mul_le_mul_of_nonneg_left hv ha
      _ = _ + (((k : ℝ)+1)/((k : ℝ)+2))*vN := mul_add _ _ _
      _ ≤ _ := add_le_add ((le_max_right _ _).trans hDmax) ((le_max_right _ _).trans hNmax)

#print axioms printed_action_map_frontier_nonempty_tests

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory
open scoped ENNReal

namespace InvariantsUniversality.Transport.Transfer

/-- Full printed deterministic frontier, including an empty disagreement
list by adding one universally equal, invisible dummy coordinate. -/
theorem printed_action_map_frontier {G X K : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] [Finite K]
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MulAction G X]
    (mAct : Measurable (fun p : G × X => p.1 • p.2))
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    (hμ : ∀ g : G, MeasurePreserving (fun x : X => g • x) μ μ)
    {A : Set X} (mA : MeasurableSet A) {T : X → X} (mT : Measurable T)
    {color : X → ℕ} (mc : Measurable color) (V : ℕ → ℕ → Set G) (oV : ∀ i j, IsOpen (V i j))
    (E : K → Set (X × X)) (mE : ∀ e, MeasurableSet (E e))
    (hE : ∀ e, Equivalence (fun x y => (x,y) ∈ E e))
    (Family : ℕ → ℕ → Set (Set K)) (hUp : ∀ i j, IsUpperSet (Family i j))
    (oldOK : ∀ x ∈ A, (x,T x) ∈ calibratedOrbitEdge color V E Family)
    (hT : (partialGraphLaw μ A T).snd ≤ ν)
    (L v : ℝ) (hL : 1 ≤ L) (hV : IsLUB (mapBudgetMasses μ ν (calibratedOrbitEdge color V E Family)) v) :
    let k := ⌊(L-1)/2⌋₊
    ∃ (A' : Set X) (U : X → X), MeasurableSet A' ∧ Measurable U ∧
      (∀ᵐ x ∂μ, x ∈ A → x ∈ A') ∧
      (∀ x ∈ A', (x,U x) ∈ calibratedOrbitEdge color V E Family) ∧
      (partialGraphLaw μ A' U).snd ≤ ν ∧
      max ((partialGraphLaw μ A T).real univ) (((k : ℝ)+1)/((k : ℝ)+2)*v) ≤
        (partialGraphLaw μ A' U).real univ ∧
      lawVariation (partialGraphLaw μ A' U) (partialGraphLaw μ A T) ≤
        L * ((partialGraphLaw μ A' U).real univ - (partialGraphLaw μ A T).real univ) := by
  let E' : (K ⊕ Unit) → Set (X × X) := Sum.elim E (fun _ => univ)
  let Fam' (i j : ℕ) : Set (Set (K ⊕ Unit)) := {I | Sum.inl ⁻¹' I ∈ Family i j}
  have mE' : ∀ e, MeasurableSet (E' e) := by
    intro e
    cases e with
    | inl t => exact mE t
    | inr _ => exact MeasurableSet.univ
  have hE' : ∀ e, Equivalence (fun x y => (x,y) ∈ E' e) := by
    intro e
    cases e with
    | inl t => exact hE t
    | inr _ => exact ⟨fun _ => mem_univ _,fun _ => mem_univ _,fun _ _ => mem_univ _⟩
  have hUp' (i j : ℕ) : IsUpperSet (Fam' i j) := fun a b hab h =>
    hUp i j (preimage_mono hab) h
  have hEq : calibratedOrbitEdge color V E' Fam' = calibratedOrbitEdge color V E Family := by
    ext p
    change (_ ∧ Sum.inl ⁻¹' {e | p ∉ E' e} ∈ Family (color p.1) (color p.2)) ↔
      (_ ∧ {e | p ∉ E e} ∈ Family (color p.1) (color p.2))
    rfl
  have oldOK' : ∀ x ∈ A, (x,T x) ∈ calibratedOrbitEdge color V E' Fam' := by rwa [hEq]
  have hV' : IsLUB (mapBudgetMasses μ ν (calibratedOrbitEdge color V E' Fam')) v := by rwa [hEq]
  simpa only [hEq] using printed_action_map_frontier_nonempty_tests mAct μ ν hμ mA mT mc V oV
    E' mE' hE' Fam' hUp' oldOK' hT L v hL hV'

#print axioms printed_action_map_frontier

end InvariantsUniversality.Transport.Transfer


open Set Filter MeasureTheory

namespace InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.SharpRepair

local instance (n : ℕ) : TopologicalSpace (Equiv.Perm (Fin n)) := ⊥

def frontierRankColor (n : ℕ) (x : Fin (n+1) × FrontierCircle) : ℕ := x.1.val

def frontierRankWindow (n : ℕ) (i j : ℕ) : Set (FrontierActionGroup n) :=
  if j ≤ i then univ else ∅

theorem frontierRankColor_measurable (n : ℕ) : Measurable (frontierRankColor n) :=
  (Measurable.of_discrete (f := Fin.val)).comp measurable_fst

theorem frontierRankWindow_open (n i j : ℕ) : IsOpen (frontierRankWindow n i j) := by
  unfold frontierRankWindow
  split <;> first | exact isOpen_univ | exact isOpen_empty

/-- The equal-prior sharp examples are literally among the permitted
color-indexed open-window relations, with no equivalence tests needed. -/
theorem frontierCircleLegal_is_calibrated (n : ℕ) (diffuse : Bool) :
    let _ := frontierCircleAction n diffuse
    frontierCircleLegal n diffuse =
      calibratedOrbitEdge (frontierRankColor n) (frontierRankWindow n)
        (fun (_ : Unit) => univ) (fun _ _ => univ) := by
  let _ := frontierCircleAction n diffuse
  ext p
  change (p.2.1 ≤ p.1.1 ∧ ∃ g : FrontierActionGroup n, g • p.1 = p.2) ↔
    ((∃ g ∈ frontierRankWindow n p.1.1.val p.2.1.val, g • p.1 = p.2) ∧
      (Set.ofPred fun _ : Unit => p ∉ (univ : Set ((Fin (n+1) × FrontierCircle) × (Fin (n+1) × FrontierCircle)))) ∈ (univ : Set (Set Unit)))
  by_cases h : p.2.1 ≤ p.1.1
  · have hh : p.2.1.val ≤ p.1.1.val := h
    simp [frontierRankWindow,h,hh]
  · have hh : ¬p.2.1.val ≤ p.1.1.val := h
    simp [frontierRankWindow,h,hh]

theorem frontierCircleLegal_identity (n : ℕ) (diffuse : Bool) (x : Fin (n+1) × FrontierCircle) :
    (x,x) ∈ frontierCircleLegal n diffuse := by
  rw [frontierCircleLegal_eq]
  exact ⟨le_rfl,Or.inr rfl⟩

#print axioms frontierCircleLegal_is_calibrated
#print axioms frontierCircleLegal_identity

end InvariantsUniversality.Transport.Transfer

#print axioms InvariantsUniversality.Transport.SharpRepair.printed_analytic_subplan_frontier
#print axioms InvariantsUniversality.Transport.SharpRepair.tr_frontier_sharp_explicit_circles
#print axioms InvariantsUniversality.Transport.SharpRepair.frontierCircleStep_finite_orbit
#print axioms InvariantsUniversality.Transport.SharpRepair.frontierCircleStep_uncountable_orbit
#print axioms InvariantsUniversality.Transport.SharpRepair.sub_unit_price_cannot_increase
