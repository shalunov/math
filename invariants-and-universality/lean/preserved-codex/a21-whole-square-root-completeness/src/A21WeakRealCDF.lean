import A21WeakCarrier
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open Set Filter MeasureTheory Function
open scoped ENNReal Topology symmDiff
noncomputable section
namespace A21Weak

theorem cdf_continuous (ρ : Measure ℝ) [IsFiniteMeasure ρ] [NullSingletonClass ρ] :
    Continuous (fun x : ℝ => ρ.real (Iic x)) := by
  apply continuous_iff_continuousAt.2
  intro x
  apply Metric.continuousAt_iff.2
  intro ε hε
  have ht : Tendsto (fun r : ℝ => ρ (Metric.cthickening r {x})) (𝓝 0) (𝓝 0) := by
    simpa only [measure_singleton] using
      tendsto_measure_cthickening_of_isClosed (μ := ρ)
        ⟨1,zero_lt_one,measure_ne_top _ _⟩ (isClosed_singleton (x := x))
  have htr : Tendsto (fun r : ℝ => ρ.real (Metric.cthickening r {x})) (𝓝 0) (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def, measureReal_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (htr.eventually (gt_mem_nhds hε))
  refine ⟨r / 2, half_pos hr, fun y hy => ?_⟩
  have hball : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (half_pos hr).le]
    linarith
  have hinc : Iic y ∆ Iic x ⊆ Metric.cthickening (r/2) {x} := by
    intro z hz
    rw [Set.mem_symmDiff] at hz
    apply Metric.mem_cthickening_of_dist_le z x (r/2) _ (by simp)
    rw [Real.dist_eq] at hy ⊢
    rcases hz with ⟨(hzy : z ≤ y), hzx⟩ | ⟨(hzx : z ≤ x), hzy⟩
    · have hxz : x < z := lt_of_not_ge hzx
      rw [abs_of_nonneg (sub_nonneg.mpr hxz.le)]
      have hyx : x ≤ y := hxz.le.trans hzy
      rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at hy
      linarith
    · have hyz : y < z := lt_of_not_ge hzy
      rw [abs_of_nonpos (sub_nonpos.mpr hzx)]
      have hyx : y ≤ x := hyz.le.trans hzx
      rw [abs_of_nonpos (sub_nonpos.mpr hyx)] at hy
      linarith
  rw [Real.dist_eq]
  exact lt_of_le_of_lt ((abs_measureReal_sub_le_measureReal_symmDiff
    nullMeasurableSet_Iic nullMeasurableSet_Iic).trans (measureReal_mono hinc)) (hsub hball)

theorem null_singletons_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (μ : Measure X) [NullSingletonClass μ]
    {f : X → Y} (hf : Measurable f) (hi : Injective f) :
    NullSingletonClass (μ.map f) := by
  constructor
  intro y
  rw [Measure.map_apply hf (measurableSet_singleton y)]
  by_cases h : ∃ x, f x = y
  · obtain ⟨x,rfl⟩ := h
    have hpre : f ⁻¹' {f x} = {x} := by ext z; simp [hi.eq_iff]
    rw [hpre, measure_singleton]
  · have hpre : f ⁻¹' {y} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact h ⟨x, hx⟩
    rw [hpre, measure_empty]

def realCDF (ν : Measure UnitI) (x : ℝ) : ℝ :=
  (ν.map Subtype.val).real (Iic x)

theorem realCDF_coe (ν : Measure UnitI) (x : UnitI) :
    realCDF ν x = ν.real (Iic x) := by
  rw [realCDF, measureReal_def, Measure.map_apply measurable_subtype_coe measurableSet_Iic]
  rfl

theorem realCDF_mono (ν : Measure UnitI) [IsProbabilityMeasure ν] : Monotone (realCDF ν) := by
  let : IsProbabilityMeasure (ν.map (Subtype.val : UnitI → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  intro x y hxy
  exact measureReal_mono (Iic_subset_Iic.2 hxy)

theorem realCDF_zero (ν : Measure UnitI) [NullSingletonClass ν] : realCDF ν 0 = 0 := by
  let z : UnitI := ⟨0,le_rfl,zero_le_one⟩
  change realCDF ν z.1 = 0
  rw [realCDF_coe]
  have h : Iic z = {z} := by
    ext x
    constructor
    · intro hx
      exact mem_singleton_iff.mpr (Subtype.ext (le_antisymm hx x.2.1))
    · intro hx
      exact le_of_eq (mem_singleton_iff.mp hx : x = z)
  rw [h]
  simp [measureReal_def]

theorem realCDF_one (ν : Measure UnitI) [IsProbabilityMeasure ν] : realCDF ν 1 = 1 := by
  let z : UnitI := ⟨1,zero_le_one,le_rfl⟩
  change realCDF ν z.1 = 1
  rw [realCDF_coe, show Iic z = univ from eq_univ_of_forall (fun x => x.2.2)]
  simp

theorem realCDF_continuous (ν : Measure UnitI) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Continuous (realCDF ν) := by
  let : IsProbabilityMeasure (ν.map (Subtype.val : UnitI → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  let : NullSingletonClass (ν.map (Subtype.val : UnitI → ℝ)) :=
    null_singletons_map ν measurable_subtype_coe Subtype.val_injective
  exact cdf_continuous _

theorem interval_atomless_iso (ν : Measure UnitI) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∃ e q : UnitI → UnitI, MeasurePreserving e ν intervalVol ∧
      MeasurePreserving q intervalVol ν ∧ LeftInverse e q ∧ (fun x => q (e x)) =ᵐ[ν] id := by
  let F := realCDF ν
  have hc := realCDF_continuous ν
  have hm := realCDF_mono ν
  have h0 := realCDF_zero ν
  have h1 := realCDF_one ν
  refine ⟨forwardCDF F hm h0 h1, quantile F hc h1, interval_modNull_iso hc hm h0 h1 ?_⟩
  intro x
  rw [realCDF_coe]
  exact (ofReal_measureReal (measure_ne_top ν _)).symm

theorem standard_atomless_iso {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hX : ¬Countable X) (hI : ¬Countable UnitI) :
    ∃ (e : X → UnitI) (q : UnitI → X), MeasurePreserving e μ intervalVol ∧
      MeasurePreserving q intervalVol μ ∧ LeftInverse e q ∧ (fun x => q (e x)) =ᵐ[μ] id := by
  let j : X ≃ᵐ UnitI := PolishSpace.measurableEquivOfNotCountable hX hI
  let ν := μ.map j
  have hj : MeasurePreserving j μ ν := ⟨j.measurable,rfl⟩
  let : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff j.measurable.aemeasurable).2 inferInstance
  let : NullSingletonClass ν := null_singletons_map μ j.measurable j.injective
  obtain ⟨e,q,he,hq,heq,hqe⟩ := interval_atomless_iso ν
  refine ⟨e ∘ j, j.symm ∘ q, he.comp hj, (MeasurePreserving.symm j hj).comp hq,
    ?_,?_⟩
  · intro u
    simp [heq u]
  · have hh := hj.quasiMeasurePreserving.ae hqe
    filter_upwards [hh] with x hx
    change j.symm (q (e (j x))) = x
    change q (e (j x)) = j x at hx
    rw [hx,j.symm_apply_apply]

instance : NullSingletonClass intervalVol := by
  constructor
  intro x
  have he : MeasurableEmbedding (Subtype.val : UnitI → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [intervalVol, Measure.comap_apply _ he.injective (fun _ hs => he.measurableSet_image.mpr hs)
    _ (measurableSet_singleton x)]
  simp

theorem notCountable_of_atomless_probability {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ] : ¬ Countable X := by
  intro h
  have hs : (univ : Set X).Countable := Set.countable_univ
  have hz := hs.measure_zero μ
  rw [measure_univ] at hz
  exact one_ne_zero hz

instance instTagProbability {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (law μ) := by
  constructor
  rw [tag_eval μ MeasurableSet.univ, tsum_fintype]
  simp [slice]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

instance instTagNullSingleton {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ : Measure X) [NullSingletonClass μ] : NullSingletonClass (law μ) := by
  constructor
  intro z
  rw [tag_eval μ (measurableSet_singleton z)]
  have hz (i : Fin 4) : μ (slice {z} i) = 0 := by
    apply measure_mono_null _ (measure_singleton z.2)
    intro x hx
    have h : (i,x) = z := mem_singleton_iff.mp hx
    exact mem_singleton_iff.mpr (congrArg Prod.snd h)
  simp [hz]

theorem fixed_tagged_carrier_iso {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [StandardBorelSpace (Fin 4 × X)] (μ : Measure X)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    ∃ (e : (Fin 4 × X) → UnitI) (q : UnitI → Fin 4 × X),
      MeasurePreserving e (law μ) intervalVol ∧ MeasurePreserving q intervalVol (law μ) ∧
        LeftInverse e q ∧ (fun x => q (e x)) =ᵐ[law μ] id :=
  standard_atomless_iso (law μ) (notCountable_of_atomless_probability (law μ))
    (notCountable_of_atomless_probability intervalVol)

end A21Weak

