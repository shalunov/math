import A21WeakQuantile
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Comap

open Set Filter MeasureTheory Function
open scoped ENNReal Topology
noncomputable section
namespace A21Weak

def intervalVol : Measure UnitI := (volume : Measure ℝ).comap Subtype.val

theorem intervalVol_Iic (x : UnitI) : intervalVol (Iic x) = ENNReal.ofReal x.1 := by
  have he : MeasurableEmbedding (Subtype.val : UnitI → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [intervalVol, Measure.comap_apply _ he.injective (fun _ hs => he.measurableSet_image.mpr hs)
    _ measurableSet_Iic]
  have h : (Subtype.val : UnitI → ℝ) '' Iic x = Icc 0 x.1 := by
    ext y
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨a.2.1,ha⟩
    · intro hy
      exact ⟨⟨y,hy.1,hy.2.trans x.2.2⟩,hy.2,rfl⟩
  simp only [h, Real.volume_Icc, sub_zero]

instance : IsProbabilityMeasure intervalVol := by
  constructor
  have h : Iic (⟨1, by exact ⟨zero_le_one,le_rfl⟩⟩ : UnitI) = univ :=
    eq_univ_of_forall (fun x => x.2.2)
  rw [← h, intervalVol_Iic]
  simp

def forwardCDF (F : ℝ → ℝ) (hm : Monotone F) (h0 : F 0 = 0) (h1 : F 1 = 1)
    (x : UnitI) : UnitI :=
  ⟨F x,⟨h0 ▸ hm x.2.1,h1 ▸ hm x.2.2⟩⟩

theorem quantile_preserves {ν : Measure UnitI} {F : ℝ → ℝ} (hc : Continuous F) (hm : Monotone F)
    (h0 : F 0 = 0) (h1 : F 1 = 1) (hF : ∀ x : UnitI, ν (Iic x) = ENNReal.ofReal (F x)) :
    MeasurePreserving (quantile F hc h1) intervalVol ν := by
  have hmq := (monotone_quantile hc hm h1).measurable
  refine ⟨hmq, Measure.ext_of_Iic _ _ (fun x => ?_)⟩
  have hx : 0 ≤ F x := h0 ▸ hm x.2.1
  let a : UnitI := ⟨F x, hx, h1 ▸ hm x.2.2⟩
  have he : quantile F hc h1 ⁻¹' Iic x = Iic a := by
    ext u; exact quantile_le_iff hc hm h1 u x
  rw [Measure.map_apply hmq measurableSet_Iic,he,intervalVol_Iic,hF]

theorem interval_modNull_iso {ν : Measure UnitI} {F : ℝ → ℝ} (hc : Continuous F) (hm : Monotone F)
    (h0 : F 0 = 0) (h1 : F 1 = 1)
    (hF : ∀ x : UnitI, ν (Iic x) = ENNReal.ofReal (F x)) :
    let e := forwardCDF F hm h0 h1
    let q := quantile F hc h1
    MeasurePreserving e ν intervalVol ∧ MeasurePreserving q intervalVol ν ∧
      LeftInverse e q ∧ (fun x => q (e x)) =ᵐ[ν] id := by
  let e := forwardCDF F hm h0 h1
  let q := quantile F hc h1
  have he : Measurable e :=
    (hc.measurable.comp measurable_subtype_coe).subtype_mk
  have hq : MeasurePreserving q intervalVol ν := quantile_preserves hc hm h0 h1 hF
  have heq : LeftInverse e q := fun u => Subtype.ext (value_quantile hc hm h0 h1 u)
  refine ⟨⟨he,?_⟩,hq,heq,?_⟩
  · rw [← hq.map_eq, Measure.map_map he hq.measurable, heq.id, Measure.map_id]
  · rw [← hq.map_eq]
    refine (ae_map_iff hq.measurable.aemeasurable (measurableSet_eq_fun (hq.measurable.comp he) measurable_id)).2 ?_
    exact ae_of_all _ (fun x => congrArg q (heq x))

end A21Weak

