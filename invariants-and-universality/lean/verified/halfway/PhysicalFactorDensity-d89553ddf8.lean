module
public import PrintedLocalMultiplicity1141
@[expose] public section
open Set Function MeasureTheory Filter
open scoped ENNReal NNReal Cardinal
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
variable {X W Y : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]

/-- Density readback on an actual measurable probability-space factor, with
no pointwise splitting or Borel standardness assumption. -/
def physicalFactorLift (f : W→X) (ρ : Measure W) (μ : Measure X) : Measure W :=
  ρ.withDensity (fun y=>μ.rnDeriv (ρ.map f) (f y))

theorem factor_map_density (f : W→X) (mf : Measurable f) (ρ : Measure W)
    (g : X → ENNReal) (mg : Measurable g) :
    (ρ.withDensity (g∘f)).map f=(ρ.map f).withDensity g := by
  apply Measure.ext
  intro V hV
  rw [Measure.map_apply mf hV,withDensity_apply _ (mf hV),
    withDensity_apply _ hV]
  exact (setLIntegral_map hV mg mf).symm

theorem physicalFactorLift_readback {f : W→X} (mf : Measurable f) (ρ : Measure W)
    [IsFiniteMeasure ρ] (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ≪ρ.map f) :
    (physicalFactorLift f ρ μ).map f=μ := by
  unfold physicalFactorLift
  rw [show (fun y=>μ.rnDeriv (ρ.map f) (f y))=μ.rnDeriv (ρ.map f)∘f from rfl,
    factor_map_density f mf ρ _ (Measure.measurable_rnDeriv _ _)]
  exact Measure.withDensity_rnDeriv_eq _ _ hμ

theorem physicalFactorLift_finite {f : W→X} (mf : Measurable f) (ρ : Measure W)
    [IsFiniteMeasure ρ] (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ≪ρ.map f) :
    IsFiniteMeasure (physicalFactorLift f ρ μ) := by
  refine ⟨?_⟩
  have e := congrArg (fun v : Measure X => v univ) (physicalFactorLift_readback mf ρ μ hμ)
  rw [Measure.map_apply mf MeasurableSet.univ,preimage_univ] at e
  rw [e]
  exact measure_lt_top μ univ

theorem physicalFactorLift_ac (f : W→X) (ρ : Measure W) (μ : Measure X) :
    physicalFactorLift f ρ μ≪ρ :=
  withDensity_absolutelyContinuous _ _

theorem physicalFactorLift_add {f : W→X} (mf : Measurable f) (ρ : Measure W)
    [IsFiniteMeasure ρ] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    physicalFactorLift f ρ (μ+ν)=physicalFactorLift f ρ μ+physicalFactorLift f ρ ν := by
  unfold physicalFactorLift
  let a := μ.rnDeriv (ρ.map f) ∘ f
  let b := ν.rnDeriv (ρ.map f) ∘ f
  change ρ.withDensity _=ρ.withDensity a+ρ.withDensity b
  rw [← withDensity_add_left (show Measurable a from (Measure.measurable_rnDeriv _ _).comp mf) b]
  apply withDensity_congr_ae
  exact ae_of_ae_map mf.aemeasurable (Measure.rnDeriv_add μ ν (ρ.map f))

theorem physicalFactorLift_smul {f : W→X} (mf : Measurable f) (ρ : Measure W)
    [IsFiniteMeasure ρ] (c : ℝ≥0) (μ : Measure X) [IsFiniteMeasure μ] :
    physicalFactorLift f ρ (c • μ)=c • physicalFactorLift f ρ μ := by
  unfold physicalFactorLift
  let a := μ.rnDeriv (ρ.map f) ∘ f
  change ρ.withDensity _=(c:ENNReal) • ρ.withDensity a
  rw [← withDensity_smul (c:ENNReal) (show Measurable a from (Measure.measurable_rnDeriv _ _).comp mf)]
  apply withDensity_congr_ae
  exact ae_of_ae_map mf.aemeasurable (Measure.rnDeriv_smul_left μ (ρ.map f) c)

theorem physicalFactorLift_mark {f : W→X} (mf : Measurable f) (ρ : Measure W)
    [IsFiniteMeasure ρ] (μ : Measure X) [IsFiniteMeasure μ] (hμ : μ≪ρ.map f)
    (p : X→Y) (mp : Measurable p) :
    (physicalFactorLift f ρ μ).map (p∘f)=μ.map p := by
  rw [← Measure.map_map mp mf,physicalFactorLift_readback mf ρ μ hμ]

theorem physicalFactorLift_singular {f : W→X} (mf : Measurable f) (ρ : Measure W)
    [IsFiniteMeasure ρ] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ≪ρ.map f) (hν : ν≪ρ.map f) (s : μ.MutuallySingular ν) :
    (physicalFactorLift f ρ μ).MutuallySingular (physicalFactorLift f ρ ν) := by
  obtain ⟨A,mA,hA,hAc⟩ := s
  refine ⟨f⁻¹' A,mf mA,?_,?_⟩
  · rw [← Measure.map_apply mf mA,physicalFactorLift_readback mf ρ μ hμ]
    exact hA
  · rw [← preimage_compl,← Measure.map_apply mf mA.compl,physicalFactorLift_readback mf ρ ν hν]
    exact hAc

theorem physicalFactorLift_same_ref {f : W→X} (mf : Measurable f) (ρ : Measure W)
    [IsFiniteMeasure ρ] :
    physicalFactorLift f ρ (ρ.map f)=ρ := by
  unfold physicalFactorLift
  have he : (fun y=>((ρ.map f).rnDeriv (ρ.map f)) (f y))=ᵐ[ρ] (fun _=>1) :=
    ae_of_ae_map mf.aemeasurable (Measure.rnDeriv_self (ρ.map f))
  exact (withDensity_congr_ae he).trans (by simp)

#print axioms physicalFactorLift_readback
#print axioms physicalFactorLift_mark
#print axioms physicalFactorLift_singular
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
