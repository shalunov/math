import Lipecki2015.Probability
import Lipecki2015.Model
import Lipecki2015.Bounded
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments Phi26
namespace Lipecki2015
set_option maxHeartbeats 500000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {μ ν : Measure X} {p : S → X} {b : X → ℝ≥0∞} {v w : Measure S}

variable {Ω : Type*} {A B : ConcreteSetAlgebra Ω}
  {c d : FinitePositiveEventCharge A} {i : A.events ⊆ B.events}

theorem Family.mix_unique (a t : ℝ≥0) (sum : a + t = 1) (x y : Family c i) :
    ∃! z, Family.Mix a t x y z := by
  let v := a • x.read + t • y.read
  let : IsFiniteMeasure v := by unfold v; infer_instance
  let : v.Regular := regular_of_finite_innerRegular v
  have hp := (rawStoneRestrict A i).continuous.measurable
  have m : v.map (rawStoneRestrict A i) = law c := by
    unfold v
    rw [Measure.map_add _ _ hp,Measure.map_smul a hp.aemeasurable,
       Measure.map_smul t hp.aemeasurable,x.marginal,y.marginal,← add_smul,sum,one_smul]
  obtain ⟨z,hz⟩ := Family.all c i v inferInstance inferInstance m
  refine ⟨z,(Family.mix_iff _ _ _ _ _).mpr hz,fun w hw => Family.read_injective ?_⟩
  rw [(Family.mix_iff _ _ _ _ _).mp hw,hz]

theorem of_integrable {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ)
    (pos : ∀ᵐ x ∂μ, 0 < f x) :
    ∃ b : X → ℝ≥0∞, (∀ᵐ x ∂μ, b x = ENNReal.ofReal (f x)) ∧
      IsFiniteMeasure (μ.withDensity b) ∧ Change μ (μ.withDensity b) b := by
  let b := fun x => ENNReal.ofReal (hf.aemeasurable.mk f x)
  have mb : Measurable b := hf.aemeasurable.measurable_mk.ennreal_ofReal
  have eq : ∀ᵐ x ∂μ, b x = ENNReal.ofReal (f x) :=
    hf.aemeasurable.ae_eq_mk.mono fun _ t => congrArg ENNReal.ofReal t.symm
  refine ⟨b,eq,⟨?_⟩,mb,?_,Eventually.of_forall fun _ => ENNReal.ofReal_ne_top,rfl⟩
  · rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    apply lt_of_le_of_lt _ hf.hasFiniteIntegral
    apply lintegral_mono_ae
    filter_upwards [eq,pos] with x ex hx
    simp [ex,Real.enorm_eq_ofReal_abs,abs_of_pos hx]
  · filter_upwards [eq,pos] with x ex hx
    rw [ex]
    exact (ENNReal.ofReal_pos.mpr hx).ne'

theorem real_change (c : FinitePositiveEventCharge A) (i : A.events ⊆ B.events)
    {f : RawStoneSpace A → ℝ} (hf : Integrable f (law c)) (pos : ∀ᵐ x ∂law c, 0 < f x) :
    ∃ (d : FinitePositiveEventCharge A) (T : Family c i ≃ₜ Family d i),
      law d = (law c).withDensity (fun x => ENNReal.ofReal (f x)) ∧
      Family.Affine T ∧ Family.Affine T.symm ∧
      ∀ x, (T x).read = x.read.withDensity (fun s => ENNReal.ofReal (f (rawStoneRestrict A i s))) := by
  obtain ⟨b,eq,fin,h⟩ := of_integrable hf pos
  obtain ⟨d,h'⟩ := weighted_charge c h.measurable h.pos h.int
  refine ⟨d,Family.homeo h' i,h'.law.symm.trans (withDensity_congr_ae eq),
    Family.affine_homeo h' i,inv_affine h' i,fun x => ?_⟩
  apply (Family.reweight_read h' i x).trans
  apply withDensity_congr_ae
  have t : ∀ᵐ s ∂x.read.map (rawStoneRestrict A i), b s = ENNReal.ofReal (f s) := by
    rwa [x.marginal]
  exact ae_of_ae_map (rawStoneRestrict A i).continuous.measurable.aemeasurable t

end Lipecki2015
