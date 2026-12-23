module
public import MetricDecoding
import all MetricDecoding
import all MeasureGeometry
import all Solution

public section
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
noncomputable section
variable {S Ω Z Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Z]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {b : BaseSigma S} {q : Ω → Z}
variable (hF : PastingsClosed b P) (hs : ComplementaryCutSingular b P T)
variable (hM : CutMassReadout b P T) (hMass : ∀ y, (T y) univ = (P y) univ)

include hF hs hM hMass in
theorem partialHostRow_add_compl {A : Set S} (hA : @MeasurableSet S b.sigma A) (y : Y) :
    partialHostRow P T A y + partialHostRow P T Aᶜ y = T y := by
  have hWhole : finiteBandPart (cutChanges P T univ) (T y) = T y :=
    Measure.eq_of_le_of_measure_univ_eq (finiteBandPart_le _ _)
      ((hM univ MeasurableSet.univ y).trans (hMass y).symm)
  exact (recoveredCut_complement hF T hs hA (T y)).symm.trans hWhole

include hF hs hM hMass in
/-- A common second marginal makes the intrinsic cut marginal
independent of the chosen law, before any target disintegration. -/
theorem intrinsicCutSecondMarginal (hq : Measurable q) (ν₀ : Measure Z) (hQ : ∀ y, (T y).map q = ν₀)
    {A : Set S} (hA : @MeasurableSet S b.sigma A) (y z : Y) :
    (partialHostRow P T A y).map q = (partialHostRow P T A z).map q := by
  obtain ⟨w,hw⟩ := hF A hA y z
  have hAc : @MeasurableSet S b.sigma Aᶜ := hA.compl
  have hAm : MeasurableSet A := b.below A hA
  have hy : (P w).restrict A = (P y).restrict A := by
    rw [hw,Measure.restrict_add,Measure.restrict_restrict hAm,Measure.restrict_restrict hAm,
      inter_self,inter_compl_self,Measure.restrict_empty,add_zero]
  have hz : (P w).restrict Aᶜ = (P z).restrict Aᶜ := by
    rw [hw,Measure.restrict_add,Measure.restrict_restrict hAm.compl,Measure.restrict_restrict hAm.compl,
      inter_self,compl_inter_self,Measure.restrict_empty,zero_add]
  have hMap := congrArg (Measure.map q) (partialHostRow_add_compl hF hs hM hMass hA w)
  have hMap' := congrArg (Measure.map q) (partialHostRow_add_compl hF hs hM hMass hA z)
  rw [Measure.map_add _ _ hq,partialHostRow_same_on hs hA hy,partialHostRow_same_on hs hAc hz,hQ] at hMap
  rw [Measure.map_add _ _ hq,hQ] at hMap'
  exact (Measure.add_left_inj _ _ _).mp (hMap.trans hMap'.symm)

#print axioms intrinsicCutSecondMarginal
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
noncomputable section
variable {S Ω X Z Y : Type*}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : S → X} {q : Ω → Z} (hp : Measurable p) (hq : Measurable q)
variable {μ : Measure X} [IsFiniteMeasure μ]
variable {G : (ν : Measure Ω) → [IsFiniteMeasure ν] → Measure S}
variable (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T G)
variable (hP : ∀ y, (P y).map p = μ)

def intrinsicBaseArrow [Nonempty Y] : PositiveBandArrow T (fun _ : Y => μ) where
  map ν _ := (G ν).map p
  finite ν _ _ :=
    letI := originalDecoder_isFiniteMeasure hD ν
    Measure.isFiniteMeasure_map _ _
  mem ν _ h := (CountablyGeneratedAC.generator (fun _ : Y => μ) (Classical.choice ‹Nonempty Y›)).trans_ac
    (generatedAC_map_dominated (hD.sourceBand ν h) hp hP)
  add ν ξ _ _ := by simp only [hD.add,Measure.map_add _ _ hp]
  smul c ν _ := by rw [hD.smul,Measure.map_smul _ hp.aemeasurable]

include hD hP in
theorem intrinsicBaseProjectionReadout [Nonempty Y] (hF : PastingsClosed (measurablePullbackBase hp) P)
    (hs : ComplementaryCutSingular (measurablePullbackBase hp) P T)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hM : CutMassReadout (measurablePullbackBase hp) P T) (hMass : ∀ y, (T y) univ = (P y) univ)
    (hw : EventOverlapWitness (measurablePullbackBase hp) P) :
    ExactProjectionReadout (fun A => cutChanges P T (p ⁻¹' A)) (intrinsicBaseArrow hp hD hP) := by
  let b := measurablePullbackBase hp
  have hRead (ν : Measure Ω) [IsFiniteMeasure ν] {A : Set X} (hA : MeasurableSet A) :
      recoveredBandProjection (eventBandReadoutFamily b P T (p ⁻¹' A)) ν =
        finiteBandPart (cutChanges P T (p ⁻¹' A)) ν := by
    have hfam : eventBandReadoutFamily b P T (p ⁻¹' A) = eventBandGenerators b P T (p ⁻¹' A) :=
      funext (fun r => recoveredBandProjection_eq (cutChanges P T r.patch) (T r.row))
    rw [hfam,recoveredBandProjection_eq]
    have hBase : @MeasurableSet S b.sigma (p ⁻¹' A) :=
      MeasurableSpace.measurableSet_comap.mpr ⟨A,hA,rfl⟩
    exact originalEventBand_eq_baseCut hF hs hT hM hMass hw hBase ν
  refine ⟨?_,?_,?_,?_⟩
  · intro ν _ A hA
    change ((G ν).map p) A = _
    rw [Measure.map_apply hp hA,hD.readout ν (hp hA),hRead ν hA]
  · intro ν _ A hA
    change (G (finiteBandPart _ ν)).map p = ((G ν).map p).restrict A
    have he := finiteDecoder_congr (D := G) _ _ (hRead ν hA).symm
    rw [he,hD.restrict ν (hp hA),Measure.restrict_map hp hA]
  · intro ν _
    change IsFiniteMeasure ((G ν).map p)
    let := originalDecoder_isFiniteMeasure hD ν
    exact Measure.isFiniteMeasure_map _ _
  · intro ν _ hν
    change ((G ν).map p) univ = _
    rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ,hD.imageMass ν hν]

include hD hP hq in
theorem secondMarginalPrincipalChannel [Nonempty Y]
    (hF : PastingsClosed (measurablePullbackBase hp) P)
    (hs : ComplementaryCutSingular (measurablePullbackBase hp) P T)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hM : CutMassReadout (measurablePullbackBase hp) P T) (hMass : ∀ y, (T y) univ = (P y) univ)
    (hw : EventOverlapWitness (measurablePullbackBase hp) P)
    (ν₀ : Measure Z) (hQ : ∀ y, (T y).map q = ν₀) :
    ∃ L : PositiveBandArrow (fun _ : Y => μ) (fun _ : Y => ν₀),
      L.map μ = ν₀ ∧
      (∀ a : Measure X, ∀ [IsFiniteMeasure a], CountablyGeneratedAC (fun _ : Y => μ) a →
        (L.map a) univ = a univ) ∧
      ∀ (A : Set X), MeasurableSet A → ∀ y, L.map (μ.restrict A) = (partialHostRow P T (p ⁻¹' A) y).map q := by
  let y₀ := Classical.choice ‹Nonempty Y›
  let θ := T y₀
  let blk := intrinsicBaseArrow hp hD hP
  let hRead := intrinsicBaseProjectionReadout hp hD hP hF hs hT hM hMass hw
  let Sec (a : Measure X) := readout_principalRNSection hRead θ a
  have hDec : blk.map θ = μ := by
    change (G (T y₀)).map p = _
    rw [hD.recover,hP]
  have hAC (a : Measure X) (h : CountablyGeneratedAC (fun _ : Y => μ) a) : a ≪ blk.map θ := by
    rw [hDec]
    obtain ⟨K,hK,hKac⟩ := h
    exact hKac.trans (Measure.absolutelyContinuous_sum_left
      (fun _ => Measure.AbsolutelyContinuous.refl μ))
  let L : PositiveBandArrow (fun _ : Y => μ) (fun _ : Y => ν₀) := {
    map := fun a _ => (Sec a).map q
    finite := by
      intro a _ ha
      let := readout_principalRNSection_finite hRead (hAC a ha)
      exact Measure.isFiniteMeasure_map (Sec a) q
    mem := by
      intro a _ ha
      apply (CountablyGeneratedAC.generator (fun _ : Y => ν₀) y₀).trans_ac
      exact (hQ y₀) ▸ (readout_principalRNSection_AC hRead θ a).map hq
    add := by
      intro a d _ _
      exact (congrArg (Measure.map q) (readout_principalRNSection_add hRead θ a d)).trans
        (Measure.map_add _ _ hq)
    smul := by
      intro c a _
      exact (congrArg (Measure.map q) (readout_principalRNSection_smul hRead θ c a)).trans
        (Measure.map_smul _ hq.aemeasurable)
  }
  have hCut (A : Set X) (hA : MeasurableSet A) (y : Y) :
      L.map (μ.restrict A) = (partialHostRow P T (p ⁻¹' A) y).map q := by
    have he : Sec (μ.restrict A) = partialHostRow P T (p ⁻¹' A) y₀ := by
      have h := readout_principalRNSection_indicator hRead θ hA
      change Sec ((blk.map θ).restrict A) = _ at h
      rw [hDec] at h
      exact h
    have hBase : @MeasurableSet S (measurablePullbackBase hp).sigma (p ⁻¹' A) :=
      MeasurableSpace.measurableSet_comap.mpr ⟨A,hA,rfl⟩
    exact (congrArg (Measure.map q) he).trans
      (intrinsicCutSecondMarginal hF hs hM hMass hq ν₀ hQ hBase y₀ y)
  refine ⟨L,?_,?_,hCut⟩
  · have h := hCut univ MeasurableSet.univ y₀
    rw [preimage_univ] at h
    have hW : partialHostRow P T univ y₀ = T y₀ := by
      apply Measure.eq_of_le_of_measure_univ_eq (finiteBandPart_le _ _)
      exact (hM _ MeasurableSet.univ _).trans (hMass _).symm
    exact (finiteDecoder_congr (D := L.map) _ _ (Measure.restrict_univ (μ := μ)).symm).trans
      (h.trans ((congrArg (Measure.map q) hW).trans (hQ y₀)))
  · intro a _ ha
    change ((Sec a).map q) univ = _
    rw [Measure.map_apply hq MeasurableSet.univ,preimage_univ]
    exact readout_principalRNSection_mass hRead (hAC a ha)

#print axioms intrinsicBaseProjectionReadout
#print axioms secondMarginalPrincipalChannel
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
noncomputable section
universe us uo ux uy ui uk
variable {S : Type us} {Ω : Type uo} {X : Type ux} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : S → X} {A : PartialRowRepresentation P T p}
variable {b : BaseSigma S} {D : PositiveBandArrow T P}
variable (hD : OriginalEventDecoderSpec b P T D.map)
variable (hCorr : CompleteSourceBandCorrespondence.{us,uo,ux,uy,ui,uk} A D)

include hD hCorr in
/-- Local order is preserved on every corresponding band, even
when that band is not an original measurable event. -/
theorem originalDecoder_local_arbitrary_band_order
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hMass : ∀ y, T y univ = P y univ)
    {J : Type ui} (G : J → Measure S) [∀ j, IsFiniteMeasure (G j)] (y z : Y)
    (h : finiteBandPart G (P y) ≤ finiteBandPart G (P z)) :
    finiteBandPart (partialRowBandImage A G) (T y) ≤ finiteBandPart (partialRowBandImage A G) (T z) := by
  let H := partialRowBandImage A G
  let w := T y ⊓ T z
  let u := finiteBandPart H w
  let v := finiteBandPart H (T y)
  have hu : u ≤ v := finiteBandPart_greatest _ (finiteBandPart_mem _ _) ((finiteBandPart_le _ _).trans inf_le_left)
  have hGen : CountablyGeneratedAC T w := (CountablyGeneratedAC.generator T y).mono inf_le_left
  have hSu : finiteBandPart G (P y ⊓ P z) = finiteBandPart G (P y) := by
    refine le_antisymm (finiteBandPart_greatest _ (finiteBandPart_mem _ _) ((finiteBandPart_le _ _).trans inf_le_left)) ?_
    exact finiteBandPart_greatest _ (finiteBandPart_mem _ _)
      (le_inf (finiteBandPart_le _ _) (h.trans (finiteBandPart_le _ _)))
  have he : u = v := Measure.eq_of_le_of_measure_univ_eq hu (by
    rw [← hD.imageMass u (hGen.mono (finiteBandPart_le _ _)),← hD.imageMass v
      ((CountablyGeneratedAC.generator T y).mono (finiteBandPart_le _ _))]
    change (D.map (finiteBandPart H w)) univ = (D.map (finiteBandPart H (T y))) univ
    rw [hCorr.intertwine G w hGen, hCorr.intertwine G (T y) (CountablyGeneratedAC.generator T y)]
    let : IsFiniteMeasure (D.map w) := D.finite _ hGen
    let : IsFiniteMeasure (D.map (T y)) := D.finite _ (CountablyGeneratedAC.generator T y)
    have h₁ := finiteDecoder_congr (D := finiteBandPart G) _ _ (originalDecoder_meet_pair hD hT hMass y z)
    have h₂ := finiteDecoder_congr (D := finiteBandPart G) _ _ (hD.recover y)
    exact congrArg (fun a : Measure S => a univ) (h₁.trans (hSu.trans h₂.symm)))
  change v ≤ _
  rw [← he]
  exact finiteBandPart_greatest _ (finiteBandPart_mem _ _) ((finiteBandPart_le _ _).trans inf_le_right)

#print axioms originalDecoder_local_arbitrary_band_order
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
noncomputable section
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

/-- The allocation step of the second-marginal proof. The three
components may initially be nonlinear; conservation forces one
additive map on measurable weights of the fixed patch. -/
theorem threeRowConservation_affine
    {w : X → ℝ≥0∞} (hw : Measurable w)
    (B₀ B₁ B₂ : (X → ℝ≥0∞) → Measure Z) (D : Measure Z) [IsFiniteMeasure D]
    (hZero₀ : B₀ 0 = 0) (hZero₁ : B₁ 0 = 0) (hZero₂ : B₂ 0 = 0)
    (hConserve : ∀ f g h, Measurable f → Measurable g → Measurable h →
      f + g + h = w → B₀ f + B₁ g + B₂ h = D) :
    (∀ f, Measurable f → f ≤ w → B₀ f = B₁ f ∧ B₀ f = B₂ f) ∧
    ∀ f g, Measurable f → Measurable g → f+g ≤ w → B₀ (f+g) = B₀ f+B₀ g := by
  have hc {u : X → ℝ≥0∞} (hu : Measurable u) (hf : u ≤ w) :
      Measurable (w-u) ∧ u + (w-u) = w := by
    refine ⟨hw.sub hu,?_⟩
    funext x
    exact add_tsub_cancel_of_le (hf x)
  have hEq (f : X → ℝ≥0∞) (hf : Measurable f) (hle : f ≤ w) :
      B₀ f = B₁ f ∧ B₀ f = B₂ f := by
    obtain ⟨hRest,hfr⟩ := hc hf hle
    have h₀ := hConserve f 0 (w-f) hf measurable_zero hRest (by simpa only [add_zero] using hfr)
    have h₁ := hConserve 0 f (w-f) measurable_zero hf hRest (by simpa only [zero_add] using hfr)
    simp only [hZero₀,hZero₁,zero_add,add_zero] at h₀ h₁
    have hfin₂ : IsFiniteMeasure (B₂ (w-f)) :=
      isFiniteMeasure_of_le D ((Measure.le_add_left le_rfl).trans_eq h₀)
    have h₂ := (Measure.add_left_inj (B₂ (w-f)) _ _).mp (h₀.trans h₁.symm)
    have h₃ := hConserve f (w-f) 0 hf hRest measurable_zero (by simpa only [add_zero] using hfr)
    have h₄ := hConserve 0 (w-f) f measurable_zero hRest hf
      (by simpa only [zero_add,add_comm (w-f) f] using hfr)
    simp only [hZero₀,hZero₂,zero_add,add_zero] at h₃ h₄
    rw [add_comm] at h₄
    have hfin₁ : IsFiniteMeasure (B₁ (w-f)) :=
      isFiniteMeasure_of_le D ((Measure.le_add_left le_rfl).trans_eq h₃)
    exact ⟨h₂,(Measure.add_left_inj (B₁ (w-f)) _ _).mp (h₃.trans h₄.symm)⟩
  refine ⟨hEq,?_⟩
  intro f g hf hg hle
  obtain ⟨hRest,hfr⟩ := hc (hf.add hg) hle
  have h₁ := hConserve f g (w-(f+g)) hf hg hRest hfr
  have h₂ := hConserve (f+g) 0 (w-(f+g)) (hf.add hg) measurable_zero hRest
    (by simpa only [add_zero] using hfr)
  rw [hZero₁,add_zero] at h₂
  have hfin₂ : IsFiniteMeasure (B₂ (w-(f+g))) :=
    isFiniteMeasure_of_le D ((Measure.le_add_left le_rfl).trans_eq h₂)
  have hg' : g ≤ w := (le_add_left le_rfl).trans hle
  rw [← (hEq g hg hg').1] at h₁
  exact (Measure.add_left_inj (B₂ (w-(f+g))) _ _).mp (h₂.trans h₁.symm)

#print axioms threeRowConservation_affine
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
noncomputable section
variable {S Ω X Y : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : S → X} (hp : Measurable p)

theorem sourceEventFamily_generated_iff {ν : Measure S} [IsFiniteMeasure ν] {C : Set S} (hC : MeasurableSet C) :
    CountablyGeneratedAC (sourceEventFamily P C) ν ↔ CountablyGeneratedAC P ν ∧ ν Cᶜ = 0 := by
  constructor
  · intro hν
    refine ⟨generatedRestricted_to_whole P hν,?_⟩
    have h := generatedRestricted_support P hC hν
    exact ((congrArg (fun s : Measure S => s Cᶜ) h).symm).trans
      (by rw [Measure.restrict_apply hC.compl,compl_inter_self,measure_empty])
  · rintro ⟨hν,hNull⟩
    have h := Measure.restrict_eq_self_of_ae_mem (μ := ν) (s := C) (by rw [ae_iff]; exact hNull)
    have he := sourceEventFamily_projection hν hC
    exact (he.trans h) ▸ finiteBandPart_mem (sourceEventFamily P C) ν

theorem unmarked_eventBandCorrespondence_eq
    (hF : PastingsClosed (measurablePullbackBase hp) P)
    (hs : ComplementaryCutSingular (measurablePullbackBase hp) P T)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hM : CutMassReadout (measurablePullbackBase hp) P T) {C : Set S} (hC : MeasurableSet C)
    (ν : Measure Ω) [IsFiniteMeasure ν] :
    finiteBandPart (partialRowBandImage (unmarkedPartialRowRepresentation hp hF hs hT hM)
      (sourceEventFamily P C)) ν =
      finiteBandPart (eventBandGenerators (measurablePullbackBase hp) P T C) ν := by
  let b := measurablePullbackBase hp
  let A := unmarkedPartialRowRepresentation hp hF hs hT hM
  apply le_antisymm
  · apply finiteBandPart_mono_family
    intro r
    have hh := (sourceEventFamily_generated_iff hC).mp r.2
    let j : SupportedPartialRow b P C := ⟨p ⁻¹' r.1.1.1,
      MeasurableSpace.measurableSet_comap.mpr ⟨r.1.1.1,r.1.1.2,rfl⟩,r.1.2,hh.2⟩
    exact CountablyGeneratedAC.generator (eventBandGenerators b P T C) j
  · apply finiteBandPart_mono_family
    intro r
    let B := partialRowMark (P := P) hp ⟨r.patch,r.measurablePatch,r.row,by simp⟩
    have hB : p ⁻¹' B.1 = r.patch := partialRowMark_preimage hp _
    let j : PartialRowsInBand P p (sourceEventFamily P C) := ⟨⟨B,r.row⟩,by
      apply (sourceEventFamily_generated_iff hC).mpr
      exact ⟨(CountablyGeneratedAC.generator P r.row).mono Measure.restrict_le_self,
        (congrArg (fun A : Set S => ((P r.row).restrict A) Cᶜ) hB).trans r.supported⟩⟩
    have he : partialRowBandImage A (sourceEventFamily P C) j = eventBandGenerators b P T C r := by
      change partialHostRow P T (p ⁻¹' B.1) r.row = partialHostRow P T r.patch r.row
      rw [hB]
    exact he ▸ CountablyGeneratedAC.generator (partialRowBandImage A (sourceEventFamily P C)) j

#print axioms unmarked_eventBandCorrespondence_eq
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]

def HasSingularPartialCompanion (hp : Measurable p)
    (r : SupportedPartialRow (measurablePullbackBase hp) P univ) : Prop :=
  ∃ z, (sourcePartial (measurablePullbackBase hp) P r).MutuallySingular ((P z).restrict r.patch)

/-- The singular full pair already used for intrinsic cuts also
supplies a companion family; there is no separate finite-type split. -/
theorem sourcePartial_exists_AC_with_companion
    (hP : ∀ y, (P y).map p = μ) (hFull : ACCompleteLiftFamily P p μ)
    (hs : SingularRowsOnCuts (measurablePullbackBase hp) P)
    (ν : Measure S) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC P ν) (hne : ν ≠ 0) :
    ∃ r : SupportedPartialRow (measurablePullbackBase hp) P univ,
      HasSingularPartialCompanion hp r ∧ sourcePartial (measurablePullbackBase hp) P r ≠ 0 ∧
        sourcePartial (measurablePullbackBase hp) P r ≪ ν := by
  obtain ⟨y,z,h⟩ := hs univ MeasurableSet.univ
  have hS : (P y).MutuallySingular (P z) := by simpa only [Measure.restrict_univ] using h
  let C := hS.nullSet
  have hC : MeasurableSet C := hS.measurableSet_nullSet
  have hPick (A : Set S) (e : Y) (hA : MeasurableSet A) (he : P e A = 0) (hνA : ν.restrict A ≠ 0) :
      ∃ r : SupportedPartialRow (measurablePullbackBase hp) P univ,
        HasSingularPartialCompanion hp r ∧ sourcePartial (measurablePullbackBase hp) P r ≠ 0 ∧
          sourcePartial (measurablePullbackBase hp) P r ≪ ν := by
    obtain ⟨r,hr,hrAC⟩ := sourcePartial_exists_AC P hp μ hP hFull (ν.restrict A)
      (hν.mono Measure.restrict_le_self) hνA
    refine ⟨r,⟨e,⟨Aᶜ,hA.compl,?_,?_⟩⟩,hr,hrAC.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)⟩
    · apply hrAC
      rw [Measure.restrict_apply hA.compl,compl_inter_self,measure_empty]
    · rw [compl_compl]
      exact le_antisymm ((Measure.restrict_le_self (μ := P e) (s := r.patch) A).trans_eq he) bot_le
  by_cases hn : ν.restrict C = 0
  · apply hPick Cᶜ z hC.compl hS.measure_compl_nullSet
    intro hh
    exact hne (by simpa only [hn,hh,add_zero] using (Measure.restrict_add_restrict_compl (μ := ν) hC).symm)
  · exact hPick C y hC hS.measure_nullSet hn

theorem maximalDisjointPartialRows_with_property {b : BaseSigma S}
    (B : SupportedPartialRow b P univ → Prop)
    (ha : ∀ (ν : Measure S) [IsFiniteMeasure ν], CountablyGeneratedAC P ν → ν ≠ 0 →
      ∃ r : SupportedPartialRow b P univ, (B r ∧ sourcePartial b P r ≠ 0) ∧ sourcePartial b P r ≪ ν)
    (S₀ : Set (SupportedPartialRow b P univ))
    (hn₀ : ∀ r ∈ S₀, B r ∧ sourcePartial b P r ≠ 0)
    (hs₀ : S₀.Pairwise (Function.onFun Measure.MutuallySingular (sourcePartial b P))) :
    ∃ (Z : Set (SupportedPartialRow b P univ)), S₀ ⊆ Z ∧
      (∀ r ∈ Z, B r ∧ sourcePartial b P r ≠ 0) ∧
      Z.Pairwise (Function.onFun Measure.MutuallySingular (sourcePartial b P)) ∧
      ∀ (ν : Measure S) [IsFiniteMeasure ν], CountablyGeneratedAC P ν →
        CountablyGeneratedAC (fun j : Z => sourcePartial b P j.1) ν := by
  let r := sourcePartial b P
  let M := {S : Set (SupportedPartialRow b P univ) |
    (∀ s ∈ S, B s ∧ r s ≠ 0) ∧ S.Pairwise (Function.onFun Measure.MutuallySingular r)}
  have hz (c : Set (Set (SupportedPartialRow b P univ))) (hc : c ⊆ M)
      (hchain : IsChain (fun a b => a ⊆ b) c) (_ : c.Nonempty) :
      ∃ ub ∈ M, ∀ s ∈ c, s ⊆ ub := by
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro s hs
      obtain ⟨A,hA,hsA⟩ := Set.mem_sUnion.mp hs
      exact (hc hA).1 s hsA
    · intro s hs t ht hne
      obtain ⟨A,hA,hsA⟩ := Set.mem_sUnion.mp hs
      obtain ⟨B,hB,htB⟩ := Set.mem_sUnion.mp ht
      rcases hchain.total hA hB with hab | hba
      · exact (hc hB).2 (hab hsA) htB hne
      · exact (hc hA).2 hsA (hba htB) hne
  obtain ⟨S,hsub,hmax⟩ := zorn_subset_nonempty M hz S₀ ⟨hn₀,hs₀⟩
  refine ⟨S,hsub,hmax.1.1,hmax.1.2,?_⟩
  intro ν _ hν
  let G (s : S) := r s.1
  let u := finiteBandRest G ν
  let : IsFiniteMeasure u := isFiniteMeasure_of_le ν (finiteBandRest_le G ν)
  have hu : u = 0 := by
    by_contra hne
    obtain ⟨s,hs,hAC⟩ := ha u (hν.mono (finiteBandRest_le G ν)) hne
    have hsing (t : SupportedPartialRow b P univ) (ht : t ∈ S) : r s ⟂ₘ r t :=
      (finiteBandRest_singular G ν ⟨t,ht⟩).mono_ac hAC (Measure.AbsolutelyContinuous.refl _)
    have hin : insert s S ∈ M := by
      refine ⟨?_, Set.pairwise_insert.mpr ⟨hmax.1.2,fun t ht _ => ⟨hsing t ht,(hsing t ht).symm⟩⟩⟩
      intro t ht
      rcases Set.mem_insert_iff.mp ht with rfl | ht
      · exact hs
      · exact hmax.1.1 _ ht
    have hss : s ∈ S := hmax.2 hin (Set.subset_insert s S) (Set.mem_insert s S)
    apply hs.2
    change r s = ⊥
    simpa only [inf_idem] using (Measure.mutuallySingular_iff_disjoint.mp (hsing s hss)).eq_bot
  have he := finiteBandPart_add_rest G ν
  change finiteBandPart G ν + u = ν at he
  rw [hu, add_zero] at he
  exact he ▸ finiteBandPart_mem G ν

#print axioms sourcePartial_exists_AC_with_companion
#print axioms maximalDisjointPartialRows_with_property
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {S X Y J : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]

include hp in
/-- Exact finite allocations on a common physical base patch. Every
chosen row weight is recovered by its actual principal band projection. -/
theorem weightedPartialRows_allocate [Fintype J]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {A : Set X} (hA : MeasurableSet A)
    (r : J → Measure S) [∀ i, IsFiniteMeasure (r i)] (hr : ∀ i, PartialAvailableRow P p μ A (r i))
    (hs : Pairwise (Function.onFun Measure.MutuallySingular r))
    (w : J → X → ℝ≥0∞) (hw : ∀ i, Measurable (w i))
    (hsum : ∀ᵐ x ∂μ.restrict A, ∑ i, w i x = 1) :
    ∃ y, (P y).restrict (p ⁻¹' A) = Measure.sum (fun i => (r i).withDensity (w i ∘ p)) ∧
      ∀ i, finiteBandPart (fun _ : Unit => r i) (P y) = (r i).withDensity (w i ∘ p) := by
  classical
  let W (i : J) := (r i).withDensity (w i ∘ p)
  have hwm (i : J) : (W i).map p = (μ.restrict A).withDensity (w i) := by
    rw [show W i = (r i).withDensity (w i ∘ p) from rfl,map_withDensity_pullback _ hp (hw i),(hr i).2]
  have hle (i : J) : (W i).map p ≤ μ.restrict A := by
    rw [hwm]
    have h₁ : (μ.restrict A).withDensity (w i) ≤ (μ.restrict A).withDensity 1 := by
      apply withDensity_mono
      filter_upwards [hsum] with x hx
      have h := Finset.single_le_sum (fun j _ => bot_le : ∀ j ∈ Finset.univ, 0 ≤ w j x) (Finset.mem_univ i)
      simpa only [Pi.one_apply,hx] using h
    exact h₁.trans_eq withDensity_one
  let : ∀ i, IsFiniteMeasure (W i) := fun i =>
    measure_solidHull_finite hp ((hle i).trans Measure.restrict_le_self)
  have hWac (i : J) : W i ≪ r i := withDensity_absolutelyContinuous _ _
  have hTot : (Measure.sum W).map p = μ.restrict A := by
    rw [Measure.map_sum hp.aemeasurable]
    ext E hE
    rw [Measure.sum_apply _ hE,tsum_fintype]
    simp_rw [hwm,withDensity_apply _ hE,← lintegral_finsetSum Finset.univ (fun i _ => hw i)]
    calc
      (∫⁻ x in E, ∑ i, w i x ∂(μ.restrict A)) = ∫⁻ _ in E, (1:ℝ≥0∞) ∂(μ.restrict A) :=
        lintegral_congr_ae (ae_restrict_of_ae hsum)
      _ = _ := by rw [setLIntegral_const,one_mul]
  let : IsFiniteMeasure (Measure.sum W) := finiteMeasure_sum_fintype _
  let y₀ := Classical.choice ‹Nonempty Y›
  let u := (P y₀).restrict (p ⁻¹' Aᶜ)
  have hum : u.map p = μ.restrict Aᶜ := by
    change ((P y₀).restrict (p ⁻¹' Aᶜ)).map p = _
    rw [← Measure.restrict_map hp hA.compl,hP]
  have hu : CountablyGeneratedAC P u :=
    (CountablyGeneratedAC.generator P y₀).mono Measure.restrict_le_self
  have hWgen : CountablyGeneratedAC P (Measure.sum W) :=
    CountablyGeneratedAC.sum_of_finite (fun i => (hr i).1.trans_ac (hWac i))
  obtain ⟨y,hy,hyA,hyU⟩ :=
    domination_finitePartial_patch P hp μ hFull hA _ hWgen hTot u hu hum
  refine ⟨y,hyA,?_⟩
  intro i
  have hQui : u ⟂ₘ r i := disjoint_base_supported_measures hp μ hA.compl hA disjoint_compl_left hum (hr i).2
  have hFi (j : J) : finiteBandPart (fun _ : Unit => r i) (W j) = if j = i then W i else 0 := by
    by_cases h : j = i
    · subst j
      exact (finiteBandPart_eq_self_of_generated (W i)
        ((CountablyGeneratedAC.generator (fun _ : Unit => r i) ()).trans_ac (hWac i))).trans (ite_eq_left rfl).symm
    · rw [ite_eq_right h]
      exact finiteBandPart_eq_zero_of_singular _ _ (fun _ =>
        (hs h).mono_ac (hWac j) (Measure.AbsolutelyContinuous.refl _))
  rw [finiteDecoder_congr (D := finiteBandPart (fun _ : Unit => r i)) _ _ hy,finiteBandPart_add,
    finiteBandPart_eq_zero_of_singular _ _ (fun _ => hQui),add_zero,
    finiteDecoder_congr (D := finiteBandPart (fun _ : Unit => r i)) _ _ (Measure.sum_fintype W)]
  let D := sourceBandProjectionArrow P (fun _ : Unit => r i)
  have he := D.map_finsetSum W Finset.univ
  change D.map (∑ j, W j) = W i
  rw [he]
  change ∑ j, finiteBandPart (fun _ : Unit => r i) (W j) = W i
  simp only [hFi,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

#print axioms weightedPartialRows_allocate
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
noncomputable section
universe us uo ux uy ui uk
variable {S : Type us} {Ω : Type uo} {X : Type ux} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 550000
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : S → X} (hp : Measurable p) {μ : Measure X}
variable (hF : PastingsClosed (measurablePullbackBase hp) P)
variable (hs : ComplementaryCutSingular (measurablePullbackBase hp) P T)
variable (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
variable (hM : CutMassReadout (measurablePullbackBase hp) P T)
variable (hMass : ∀ y, (T y) univ = (P y) univ)
variable (hw : EventOverlapWitness (measurablePullbackBase hp) P)
variable {D : PositiveBandArrow T P}

include hF hs hT hM hMass hw in
/-- For three disjoint physical rows, exhaustion of their common
source cut implies exhaustion of the same intrinsic image cut. -/
theorem intrinsicHostThreeRows_conserve
    (hCorr : CompleteSourceBandCorrespondence.{us,uo,ux,uy,
      0,uk} (unmarkedPartialRowRepresentation hp hF hs hT hM) D)
    {A : Set X} (hA : MeasurableSet A) (r : Fin 3 → Measure S)
    [∀ i, IsFiniteMeasure (r i)] (hr : ∀ i, PartialAvailableRow P p μ A (r i))
    (hdis : Pairwise (Function.onFun Measure.MutuallySingular r)) (y : Y)
    (hExhaust : ∑ i : Fin 3, (finiteBandPart (fun _ : Unit => r i) (P y)) univ = (P y) (p ⁻¹' A)) :
    (∑ i : Fin 3, finiteBandPart
      (partialRowBandImage (unmarkedPartialRowRepresentation hp hF hs hT hM) (fun _ : Unit => r i)) (T y)) =
      partialHostRow P T (p ⁻¹' A) y := by
  let R := unmarkedPartialRowRepresentation hp hF hs hT hM
  let E := p ⁻¹' A
  have hE : @MeasurableSet S (measurablePullbackBase hp).sigma E :=
    MeasurableSpace.measurableSet_comap.mpr ⟨A,hA,rfl⟩
  let V (i : Fin 3) := finiteBandPart (partialRowBandImage R (fun _ : Unit => r i)) (T y)
  let B := partialHostRow P T E y
  have hSide (i : Fin 3) : r i Eᶜ = 0 := by
    have he := congrArg (fun u : Measure S => u Eᶜ) (supported_by_base_restriction hp hA (hr i).2)
    have hz : (r i).restrict E Eᶜ = 0 := by rw [Measure.restrict_apply (hp hA).compl,compl_inter_self,measure_empty]
    exact he.symm.trans hz
  have hBelow (i : Fin 3) : V i ≤ B := by
    have hFam : CountablyGeneratedAC (sourceEventFamily P E) (r i) :=
      (sourceEventFamily_generated_iff (hp hA)).mpr ⟨(hr i).1,hSide i⟩
    refine (finiteBandPart_mono_family _ _ (partialRowBandImage_mono R (fun _ : Unit => r i) (sourceEventFamily P E) (fun _ => hFam)) (T y)).trans_eq ?_
    exact (unmarked_eventBandCorrespondence_eq hp hF hs hT hM (hp hA) (T y)).trans
      (originalEventBand_eq_baseCut hF hs hT hM hMass hw hE (T y))
  have hS (i j : Fin 3) (hij : i ≠ j) : V i ⟂ₘ V j :=
    finiteBandParts_singular _ _ (fun a b => partialRowBandImage_singular R _ _ (fun _ _ => hdis hij) a b) _ _
  have hS₀ : V 0 + V 1 ⟂ₘ V 2 :=
    (hS 0 2 (by decide)).add_left (hS 1 2 (by decide))
  change ∑ i, V i = B
  have hFin : IsFiniteMeasure (∑ i, V i) := by
    rw [← Measure.sum_fintype]
    exact finiteMeasure_sum_fintype _
  apply Measure.eq_of_le_of_measure_univ_eq
  · rw [Fin.sum_univ_three]
    exact sum_le_of_measure_singular hS₀
      (sum_le_of_measure_singular (hS 0 1 (by decide)) (hBelow 0) (hBelow 1)) (hBelow 2)
  · rw [← Measure.sum_fintype,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
    have hRead (i : Fin 3) : V i univ = (finiteBandPart (fun _ : Unit => r i) (P y)) univ :=
      hCorr.readout (fun _ : Unit => r i) y
    simp_rw [hRead,hExhaust]
    exact (hM _ hE y).symm

#print axioms intrinsicHostThreeRows_conserve
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
noncomputable section
universe us uo ux uz uy uk
variable {S : Type us} {Ω : Type uo} {X : Type ux} {Z : Type uz} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : S → X} {q : Ω → Z} (hp : Measurable p) (hq : Measurable q) {μ : Measure X} [IsFiniteMeasure μ]
variable (hF : PastingsClosed (measurablePullbackBase hp) P)
variable (hs : ComplementaryCutSingular (measurablePullbackBase hp) P T)
variable (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
variable (hM : CutMassReadout (measurablePullbackBase hp) P T)
variable (hMass : ∀ y, (T y) univ = (P y) univ)
variable (hw : EventOverlapWitness (measurablePullbackBase hp) P)
variable {D : PositiveBandArrow T P}

include hp hq hF hs hT hM hMass hw in
/-- Realize the affine allocation principle by actual lifts and the
three intrinsic image-band projections. -/
theorem threePartialRows_affine_second_readout [Nonempty Y]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hCorr : CompleteSourceBandCorrespondence.{us,uo,ux,uy,0,uk}
      (unmarkedPartialRowRepresentation hp hF hs hT hM) D)
    (ν₀ : Measure Z) (hQ : ∀ y, (T y).map q = ν₀)
    {A : Set X} (hA : MeasurableSet A) (r : Fin 3 → Measure S) [∀ i, IsFiniteMeasure (r i)]
    (hr : ∀ i, PartialAvailableRow P p μ A (r i))
    (hdis : Pairwise (Function.onFun Measure.MutuallySingular r)) :
    ∃ H : (X → ℝ≥0∞) → Measure Z,
      H 0 = 0 ∧
      (∀ f g, Measurable f → Measurable g → f+g ≤ A.indicator (1 : X → ℝ≥0∞) →
        H (f+g) = H f + H g) ∧
      (∀ i (f : X → ℝ≥0∞), Measurable f → f ≤ A.indicator (1 : X → ℝ≥0∞) →
        ∃ y, finiteBandPart (fun _ : Unit => r i) (P y) = (r i).withDensity (f ∘ p)) ∧
      (∀ i (f : X → ℝ≥0∞), Measurable f → f ≤ A.indicator (1 : X → ℝ≥0∞) →
        ∀ y, finiteBandPart (fun _ : Unit => r i) (P y) = (r i).withDensity (f ∘ p) →
        H f = (finiteBandPart (partialRowBandImage (unmarkedPartialRowRepresentation hp hF hs hT hM)
          (fun _ : Unit => r i)) (T y)).map q) := by
  classical
  let R := unmarkedPartialRowRepresentation hp hF hs hT hM
  let w := A.indicator (1 : X → ℝ≥0∞)
  have hwM : Measurable w := measurable_const.indicator hA
  let E := p ⁻¹' A
  have hE : @MeasurableSet S (measurablePullbackBase hp).sigma E :=
    MeasurableSpace.measurableSet_comap.mpr ⟨A,hA,rfl⟩
  let V (i : Fin 3) (y : Y) := finiteBandPart (partialRowBandImage R (fun _ : Unit => r i)) (T y)
  let B (i : Fin 3) (f : X → ℝ≥0∞) (y : Y) :=
    finiteBandPart (fun _ : Unit => r i) (P y) = (r i).withDensity (f ∘ p)
  let C (i : Fin 3) (f : X → ℝ≥0∞) : Measure Z :=
    if h : ∃ y, B i f y then (V i (Classical.choose h)).map q else 0
  have hChoice (i : Fin 3) (f : X → ℝ≥0∞) (y : Y) (hy : B i f y) : C i f = (V i y).map q := by
    have h : ∃ z, B i f z := ⟨y,hy⟩
    have hz : B i f (Classical.choose h) := Classical.choose_spec h
    have he := hz.trans hy.symm
    have h₁ := originalDecoder_local_arbitrary_band_order hD hCorr hT hMass
      (fun _ : Unit => r i) (Classical.choose h) y he.le
    have h₂ := originalDecoder_local_arbitrary_band_order hD hCorr hT hMass
      (fun _ : Unit => r i) y (Classical.choose h) he.symm.le
    simp only [C,dite_eq_left h]
    exact congrArg (Measure.map q) (le_antisymm h₁ h₂)
  have hAlloc (a : Fin 3 → X → ℝ≥0∞) (ha : ∀ j, Measurable (a j))
      (hSum : ∀ᵐ x ∂μ.restrict A, ∑ j, a j x = 1) :
      ∃ y, (P y).restrict E = Measure.sum (fun i => (r i).withDensity (a i ∘ p)) ∧ ∀ i, B i (a i) y :=
    weightedPartialRows_allocate hp hP hFull hA r hr hdis a ha hSum
  have hExists (i : Fin 3) {f : X → ℝ≥0∞} (hf : Measurable f) (hle : f ≤ w) : ∃ y, B i f y := by
    let j : Fin 3 := if i = 0 then 1 else 0
    have hij : i ≠ j := by
      by_cases h : i = 0
      · subst i; decide
      · simp [j,h]
    let a (k : Fin 3) (x : X) := (if k=i then f x else 0) + (if k=j then w x-f x else 0)
    have ham (k : Fin 3) : Measurable (a k) := by
      have h₁ : Measurable (fun x => if k=i then f x else 0) := by
        by_cases h : k=i
        · simp only [ite_eq_left h]; exact hf
        · simp only [ite_eq_right h]; exact measurable_const
      have h₂ : Measurable (fun x => if k=j then w x-f x else 0) := by
        by_cases h : k=j
        · simp only [ite_eq_left h]; exact (show Measurable (w - f) from hwM.sub hf)
        · simp only [ite_eq_right h]; exact measurable_const
      exact h₁.add h₂
    have hsum : ∀ᵐ x ∂μ.restrict A, ∑ k, a k x = 1 := by
      filter_upwards [ae_restrict_mem hA] with x hx
      simp only [a,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
        add_tsub_cancel_of_le (hle x)]
      exact indicator_of_mem hx _
    obtain ⟨y,_,hy⟩ := hAlloc a ham hsum
    refine ⟨y,?_⟩
    have he : a i = f := by funext x; simp [a,hij]
    exact he ▸ hy i
  have hZero (i : Fin 3) : C i 0 = 0 := by
    obtain ⟨y,hy⟩ := hExists i measurable_zero bot_le
    have hz : finiteBandPart (fun _ : Unit => r i) (P y) = 0 := by
      change _ = _ at hy
      simpa only [Pi.zero_comp,withDensity_zero] using hy
    have hh := hCorr.readout (fun _ : Unit => r i) y
    have hv : V i y = 0 := by
      apply Measure.measure_univ_eq_zero.mp
      exact hh.trans (by rw [hz]; rfl)
    rw [hChoice i 0 y hy,hv,Measure.map_zero]
  let y₀ := Classical.choice ‹Nonempty Y›
  let U := (partialHostRow P T E y₀).map q
  let : IsFiniteMeasure U := Measure.isFiniteMeasure_map _ _
  have hConserve (f g h : X → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
      (he : f+g+h = w) : C 0 f + C 1 g + C 2 h = U := by
    let a : Fin 3 → X → ℝ≥0∞ := ![f,g,h]
    have ha (i : Fin 3) : Measurable (a i) := by fin_cases i <;> assumption
    have hsum : ∀ᵐ x ∂μ.restrict A, ∑ i, a i x = 1 := by
      filter_upwards [ae_restrict_mem hA] with x hx
      rw [Fin.sum_univ_three]
      change (f+g+h) x = 1
      rw [he]
      exact indicator_of_mem hx _
    obtain ⟨y,hy,hB⟩ := hAlloc a ha hsum
    have hv : ∑ i : Fin 3, V i y = partialHostRow P T E y := by
      apply intrinsicHostThreeRows_conserve hp hF hs hT hM hMass hw hCorr hA r hr hdis y
      rw [← Measure.restrict_apply_univ E,hy,Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
      exact Finset.sum_congr rfl (fun i _ => congrArg (fun σ : Measure S => σ univ) (hB i))
    have hMap := congrArg (Measure.map q) hv
    rw [Fin.sum_univ_three,Measure.map_add _ _ hq,Measure.map_add _ _ hq] at hMap
    rw [hChoice 0 f y (hB 0),hChoice 1 g y (hB 1),hChoice 2 h y (hB 2)]
    exact hMap.trans (intrinsicCutSecondMarginal hF hs hM hMass hq ν₀ hQ hE y y₀)
  have hAfl := threeRowConservation_affine hwM (C 0) (C 1) (C 2) U (hZero 0) (hZero 1) (hZero 2) hConserve
  refine ⟨C 0,hZero 0,hAfl.2,fun i f hf hle => hExists i hf hle,?_⟩
  intro i f hf hle y hy
  rw [← hChoice i f y hy]
  fin_cases i
  · rfl
  · exact (hAfl.1 f hf hle).1
  · exact (hAfl.1 f hf hle).2

#print axioms threePartialRows_affine_second_readout
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {X : Type*} [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000

/-- Two bounded additive readings of weights on the same measurable
patch agree if they agree on indicators. Binary half-interval
decomposition avoids any assumption of spatial readouts. -/
theorem boundedWeightAdditive_unique {A : Set X} (hA : MeasurableSet A)
    (F K : (X → ℝ≥0∞) → ℝ) (M : ℝ)
    (hF : ∀ f g, Measurable f → Measurable g → f+g ≤ A.indicator (1 : X → ℝ≥0∞) → F (f+g) = F f+F g)
    (hK : ∀ f g, Measurable f → Measurable g → f+g ≤ A.indicator (1 : X → ℝ≥0∞) → K (f+g) = K f+K g)
    (hIndicator : ∀ C ⊆ A, MeasurableSet C → F (C.indicator 1) = K (C.indicator 1))
    (hBound : ∀ f, Measurable f → f ≤ A.indicator (1 : X → ℝ≥0∞) → |F f-K f| ≤ M)
    (f : X → ℝ≥0∞) (hf : Measurable f) (hle : f ≤ A.indicator (1 : X → ℝ≥0∞)) : F f = K f := by
  classical
  let W := A.indicator (1 : X → ℝ≥0∞)
  let half (g : X → ℝ≥0∞) : X → ℝ≥0∞ := fun x => g x/2
  have hHalf (g : X → ℝ≥0∞) : half g + half g = g := by
    funext x
    change g x/2+g x/2 = g x
    rw [ENNReal.div_add_div_same,← two_mul,mul_comm 2,
      ENNReal.mul_div_cancel_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)]
  have hHm (g : X → ℝ≥0∞) (hg : Measurable g) : Measurable (half g) := hg.div_const _
  have hFa (g : X → ℝ≥0∞) (hg : Measurable g) (hl : g ≤ W) : F (half g) = F g/2 := by
    have hh := hF (half g) (half g) (hHm g hg) (hHm g hg) ((hHalf g).trans_le hl)
    rw [hHalf] at hh
    linarith only [hh]
  have hKa (g : X → ℝ≥0∞) (hg : Measurable g) (hl : g ≤ W) : K (half g) = K g/2 := by
    have hh := hK (half g) (half g) (hHm g hg) (hHm g hg) ((hHalf g).trans_le hl)
    rw [hHalf] at hh
    linarith only [hh]
  have hB (n : ℕ) (g : X → ℝ≥0∞) (hg : Measurable g) (hgW : g ≤ W) :
      |F g-K g| ≤ M*(1/2 : ℝ)^n := by
    induction n generalizing g with
    | zero => simpa only [pow_zero,mul_one] using hBound g hg hgW
    | succ n ih =>
      let C := A ∩ g ⁻¹' Set.Ici ((1:ℝ≥0∞)/2)
      have hCm : MeasurableSet C := hA.inter (hg measurableSet_Ici)
      let d := C.indicator (1 : X → ℝ≥0∞)
      have hDm : Measurable d := measurable_const.indicator hCm
      have hDW : d ≤ W := by
        intro x
        by_cases h : x ∈ C
        · rw [show d x = 1 from indicator_of_mem h _,show W x = 1 from indicator_of_mem h.1 _]
        · rw [show d x = 0 from indicator_of_notMem h _]
          exact bot_le
      let r := g+g-d
      have hRm : Measurable r := (hg.add hg).sub hDm
      have hg₂ (x : X) : g x+g x = (2:ℝ≥0∞)*g x := (two_mul _).symm
      have hD₂ : d ≤ g+g := by
        intro x
        by_cases h : x ∈ C
        · change d x ≤ g x + g x
          rw [show d x = 1 from indicator_of_mem h _,hg₂]
          have he := mul_le_mul_right h.2 (2 : ℝ≥0∞)
          rw [ENNReal.mul_div_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp)] at he
          exact he
        · exact (show d x = 0 from indicator_of_notMem h _) ▸ bot_le
      have hRW : r ≤ W := by
        intro x
        by_cases hx : x ∈ A
        · have hwx : W x = 1 := indicator_of_mem hx _
          have hxg : g x ≤ 1 := (hgW x).trans_eq hwx
          change g x+g x-d x ≤ W x
          rw [hwx]
          by_cases hc : x ∈ C
          · rw [show d x=1 from indicator_of_mem hc _]
            exact tsub_le_iff_right.mpr (add_le_add hxg hxg)
          · rw [show d x=0 from indicator_of_notMem hc _,tsub_zero]
            have hsmall : g x ≤ (1:ℝ≥0∞)/2 := le_of_lt (not_le.mp fun h => hc ⟨hx,h⟩)
            have hh := add_le_add hsmall hsmall
            rw [ENNReal.div_add_div_same,← two_mul (1 : ℝ≥0∞),mul_one,
              ENNReal.div_self (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp)] at hh
            exact hh
        · have hwx : W x = 0 := indicator_of_notMem hx _
          have hgx : g x = 0 := bot_unique ((hgW x).trans_eq hwx)
          have hdx : d x = 0 := bot_unique ((hDW x).trans_eq hwx)
          change g x+g x-d x ≤ W x
          rw [hgx,hdx,hwx,add_zero,tsub_zero]
      have hSplit : half d + half r = g := by
        funext x
        change d x/2 + (g x+g x-d x)/2 = g x
        have hd' : d x ≤ g x + g x := hD₂ x
        rw [ENNReal.div_add_div_same,add_tsub_cancel_of_le hd',← two_mul,mul_comm 2,
          ENNReal.mul_div_cancel_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by simp)]
      have hFsplit := hF (half d) (half r) (hHm d hDm) (hHm r hRm) (hSplit.trans_le hgW)
      have hKsplit := hK (half d) (half r) (hHm d hDm) (hHm r hRm) (hSplit.trans_le hgW)
      have hD := hIndicator C inter_subset_left hCm
      change F d = K d at hD
      rw [hSplit,hFa d hDm hDW,hFa r hRm hRW] at hFsplit
      rw [hSplit,hKa d hDm hDW,hKa r hRm hRW] at hKsplit
      have hh : F g-K g = (F r-K r)*(1/2 : ℝ) := by linarith only [hFsplit,hKsplit,hD]
      rw [hh,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),pow_succ,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ih r hRm hRW) (by norm_num)
  have h_lim : Tendsto (fun n : ℕ => M*(1/2 : ℝ)^n) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).const_mul M
  have hzero : |F f-K f| ≤ 0 := ge_of_tendsto h_lim (Eventually.of_forall (fun n => hB n f hf hle))
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))

#print axioms boundedWeightAdditive_unique
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
noncomputable section
universe us uo ux uz uy uk
variable {S : Type us} {Ω : Type uo} {X : Type ux} {Z : Type uz} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : S → X} {q : Ω → Z} (hp : Measurable p) (hq : Measurable q) {μ : Measure X} [IsFiniteMeasure μ]
variable (hF : PastingsClosed (measurablePullbackBase hp) P)
variable (hs : ComplementaryCutSingular (measurablePullbackBase hp) P T)
variable (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
variable (hM : CutMassReadout (measurablePullbackBase hp) P T)
variable (hMass : ∀ y, (T y) univ = (P y) univ)
variable (hw : EventOverlapWitness (measurablePullbackBase hp) P)
variable {D : PositiveBandArrow T P}

theorem boundedDensity_le_self {μ₀ : Measure X} {f : X → ℝ≥0∞} (h : f ≤ 1) :
    μ₀.withDensity f ≤ μ₀ := (withDensity_mono (Eventually.of_forall h)).trans_eq withDensity_one

include hp hq hF hs hT hM hMass hw in
/-- The affine reading of any of the three rows is the common
operator on its actual base density, not just on indicator tests. -/
theorem secondMarginal_of_threeRows [Nonempty Y]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hCorr : CompleteSourceBandCorrespondence.{us,uo,ux,uy,0,uk}
      (unmarkedPartialRowRepresentation hp hF hs hT hM) D)
    (ν₀ : Measure Z) [IsFiniteMeasure ν₀] (hQ : ∀ y, (T y).map q = ν₀)
    (L : PositiveBandArrow (fun _ : Y => μ) (fun _ : Y => ν₀))
    (hLone : L.map μ = ν₀)
    (hLcut : ∀ (B : Set X), MeasurableSet B → ∀ y, L.map (μ.restrict B) =
      (partialHostRow P T (p ⁻¹' B) y).map q)
    {A : Set X} (hA : MeasurableSet A) (r : Fin 3 → Measure S) [∀ i, IsFiniteMeasure (r i)]
    (hr : ∀ i, PartialAvailableRow P p μ A (r i))
    (hdis : Pairwise (Function.onFun Measure.MutuallySingular r))
    (i : Fin 3) (f : X → ℝ≥0∞) (hf : Measurable f) (hfA : f ≤ A.indicator (1 : X → ℝ≥0∞))
    (y : Y) (hy : finiteBandPart (fun _ : Unit => r i) (P y) = (r i).withDensity (f ∘ p)) :
    letI : IsFiniteMeasure ((μ.restrict A).withDensity f) :=
      isFiniteMeasure_of_le (μ.restrict A) (boundedDensity_le_self (hfA.trans (indicator_le_self' (fun _ _ => bot_le))))
    (finiteBandPart (partialRowBandImage (unmarkedPartialRowRepresentation hp hF hs hT hM)
      (fun _ : Unit => r i)) (T y)).map q = L.map ((μ.restrict A).withDensity f) := by
  classical
  let R := unmarkedPartialRowRepresentation hp hF hs hT hM
  let V (j : Fin 3) (z : Y) := finiteBandPart (partialRowBandImage R (fun _ : Unit => r j)) (T z)
  obtain ⟨H,hH₀,hHadd,hHex,hHread⟩ :=
    threePartialRows_affine_second_readout hp hq hF hs hT hM hMass hw hP hFull hD hCorr ν₀ hQ hA r hr hdis
  let W := A.indicator (1 : X → ℝ≥0∞)
  have hW : W ≤ 1 := indicator_le_self' (fun _ _ => bot_le)
  let σ (g : X → ℝ≥0∞) := (μ.restrict A).withDensity g
  have hσle {g : X → ℝ≥0∞} (hg : g ≤ W) : σ g ≤ μ.restrict A := boundedDensity_le_self (hg.trans hW)
  have hσF {g : X → ℝ≥0∞} (hg : g ≤ W) : IsFiniteMeasure (σ g) := isFiniteMeasure_of_le _ (hσle hg)
  let K (g : X → ℝ≥0∞) : Measure Z := if h : IsFiniteMeasure (σ g) then @L.map (σ g) h else 0
  have hK {g : X → ℝ≥0∞} (hg : g ≤ W) : K g = @L.map (σ g) (hσF hg) := by
    change (if h : IsFiniteMeasure (σ g) then @L.map (σ g) h else 0) = _
    rw [dite_eq_left (hσF hg)]
  have hKadd (a b : X → ℝ≥0∞) (ha : Measurable a) (_hb : Measurable b) (hle : a+b ≤ W) :
      K (a+b) = K a + K b := by
    have h₁ : a ≤ W := (le_add_right le_rfl).trans hle
    have h₂ : b ≤ W := (le_add_left le_rfl).trans hle
    let : IsFiniteMeasure (σ a) := hσF h₁
    let : IsFiniteMeasure (σ b) := hσF h₂
    let : IsFiniteMeasure (σ (a+b)) := hσF hle
    rw [hK hle,hK h₁,hK h₂]
    exact (finiteDecoder_congr (D := L.map) _ _ (withDensity_add_left ha b)).trans (L.add _ _)
  have hHle (g : X → ℝ≥0∞) (hg : Measurable g) (hgw : g ≤ W) : H g ≤ ν₀ := by
    obtain ⟨z,hz⟩ := hHex i g hg hgw
    let : IsFiniteMeasure (σ g) := hσF hgw
    let : IsFiniteMeasure (σ g) := hσF hgw
    exact (hHread i g hg hgw z hz).trans_le
      ((Measure.map_mono (finiteBandPart_le _ _) hq).trans_eq (hQ z))
  have hKle (g : X → ℝ≥0∞) (hgw : g ≤ W) : K g ≤ ν₀ := by
    let : IsFiniteMeasure (σ g) := hσF hgw
    rw [hK hgw]
    exact (L.le_map ((hσle hgw).trans Measure.restrict_le_self)).trans_eq hLone
  have hIndicator (B : Set X) (hBA : B ⊆ A) (hB : MeasurableSet B) :
      H (B.indicator 1) = K (B.indicator 1) := by
    let g : X → ℝ≥0∞ := B.indicator 1
    have hg : Measurable g := measurable_const.indicator hB
    have hgw : g ≤ W := indicator_le_indicator_of_subset hBA (fun _ => bot_le)
    have hsigma : σ g = μ.restrict B := by
      change (μ.restrict A).withDensity (B.indicator 1) = _
      rw [withDensity_indicator_one hB,Measure.restrict_restrict hB,inter_eq_left.mpr hBA]
    have hCutHost (z : Y) (hz : finiteBandPart (fun _ : Unit => r i) (P z) = (r i).withDensity (g ∘ p)) :
        V i z = partialHostRow P T (p ⁻¹' B) z := by
      let C := p ⁻¹' B
      have hC : MeasurableSet C := hp hB
      have hpC : @MeasurableSet S (measurablePullbackBase hp).sigma C :=
        MeasurableSpace.measurableSet_comap.mpr ⟨B,hB,rfl⟩
      have hsupp : (r i).withDensity (g ∘ p) = (r i).restrict C := by
        change (r i).withDensity ((B.indicator 1) ∘ p) = _
        have hh : (B.indicator (1 : X → ℝ≥0∞)) ∘ p = (p ⁻¹' B).indicator (1 : S → ℝ≥0∞) := rfl
        rw [hh,withDensity_indicator_one hC]
      have hsource : (r i).restrict C = (P z).restrict C := by
        have hs₀ : (r i).restrict C ≤ P z := (hsupp.symm.trans hz.symm).trans_le (finiteBandPart_le _ _)
        have hs₁ : (r i).restrict C ≤ (P z).restrict C := by
          have hh := Measure.restrict_mono Subset.rfl hs₀ (s := C)
          rwa [Measure.restrict_restrict hC,inter_self] at hh
        apply Measure.eq_of_le_of_measure_univ_eq hs₁
        rw [Measure.restrict_apply_univ,Measure.restrict_apply_univ,
          ← Measure.map_apply hp hB,← Measure.map_apply hp hB,(hr i).2,hP,Measure.restrict_eq_self _ hBA]
      let θ := partialHostRow P T C z
      have hEq : recoveredBandProjection (eventBandReadoutFamily (measurablePullbackBase hp) P T C) (T z) = θ := by
        have hh : eventBandReadoutFamily (measurablePullbackBase hp) P T C =
            eventBandGenerators (measurablePullbackBase hp) P T C := funext fun t => recoveredBandProjection_eq _ _
        rw [hh,recoveredBandProjection_eq]
        exact originalEventBand_eq_baseCut hF hs hT hM hMass hw hpC (T z)
      have hθ : CountablyGeneratedAC T θ := (CountablyGeneratedAC.generator T z).mono (finiteBandPart_le _ _)
      have hdθ : D.map θ = (r i).restrict C := ((finiteDecoder_congr (D := D.map) _ _ hEq.symm).trans
        ((hD.restrict _ hC).trans (congrArg (fun σ : Measure S => σ.restrict C) (hD.recover z)))).trans hsource.symm
      let P' := partialRowBandImage R (fun _ : Unit => r i)
      let u := finiteBandPart P' θ
      have hle : u ≤ V i z := finiteBandPart_greatest _ (finiteBandPart_mem _ _)
        ((finiteBandPart_le _ _).trans (finiteBandPart_le _ _))
      have hu : CountablyGeneratedAC T u := hθ.mono (finiteBandPart_le _ _)
      have hU : D.map u = (r i).restrict C := by
        have hR : CountablyGeneratedAC (fun _ : Unit => r i) ((r i).restrict C) :=
          (CountablyGeneratedAC.generator (fun _ : Unit => r i) ()).mono Measure.restrict_le_self
        let : IsFiniteMeasure (D.map θ) := D.finite _ hθ
        exact (hCorr.intertwine _ θ hθ).trans
          ((finiteDecoder_congr (D := finiteBandPart (fun _ : Unit => r i)) _ _ hdθ).trans
            (finiteBandPart_eq_self_of_generated _ hR))
      have hUθ : u = θ := Measure.eq_of_le_of_measure_univ_eq (finiteBandPart_le _ _)
        ((hD.imageMass _ hu).symm.trans
          ((congrArg (fun σ : Measure S => σ univ) (hU.trans hdθ.symm)).trans (hD.imageMass _ hθ)))
      have hUV : u = V i z := Measure.eq_of_le_of_measure_univ_eq hle
        ((hD.imageMass _ hu).symm.trans ((congrArg (fun σ : Measure S => σ univ)
          (hU.trans (hsupp.symm.trans hz.symm))).trans (hCorr.readout (fun _ : Unit => r i) z).symm))
      exact hUV.symm.trans hUθ
    obtain ⟨z,hz⟩ := hHex i g hg hgw
    have hKC : L.map (μ.restrict B) = @L.map (σ g) (hσF hgw) :=
      @finiteDecoder_congr Z X _ _ L.map (μ.restrict B) (σ g) inferInstance (hσF hgw) hsigma.symm
    exact (hHread i g hg hgw z hz).trans ((congrArg (Measure.map q) (hCutHost z hz)).trans
      ((hLcut B hB z).symm.trans (hKC.trans (hK hgw).symm)))
  have hEq : H f = K f := by
    ext C hC
    have hEval (g : X → ℝ≥0∞) (hg : Measurable g) (hle : g ≤ W) :
        (H g C).toReal ≤ (ν₀ univ).toReal ∧ (K g C).toReal ≤ (ν₀ univ).toReal :=
      ⟨ENNReal.toReal_mono (measure_ne_top _ _) (((hHle g hg hle) C).trans (measure_mono (subset_univ _))),
        ENNReal.toReal_mono (measure_ne_top _ _) (((hKle g hle) C).trans (measure_mono (subset_univ _)))⟩
    apply (ENNReal.toReal_eq_toReal_iff'
      (ne_top_of_le_ne_top (measure_ne_top ν₀ C) ((hHle f hf hfA) C))
      (ne_top_of_le_ne_top (measure_ne_top ν₀ C) ((hKle f hfA) C))).mp
    apply boundedWeightAdditive_unique hA (fun g => (H g C).toReal) (fun g => (K g C).toReal)
      (ν₀ univ).toReal _ _ _ _ f hf hfA
    · intro a b ha hb hab
      have h₁ := hHle a ha ((le_add_right le_rfl).trans hab)
      have h₂ := hHle b hb ((le_add_left le_rfl).trans hab)
      rw [hHadd a b ha hb hab,Measure.add_apply,ENNReal.toReal_add
        (ne_top_of_le_ne_top (measure_ne_top ν₀ C) (h₁ C))
        (ne_top_of_le_ne_top (measure_ne_top ν₀ C) (h₂ C))]
    · intro a b ha hb hab
      have h₁ := hKle a ((le_add_right le_rfl).trans hab)
      have h₂ := hKle b ((le_add_left le_rfl).trans hab)
      rw [hKadd a b ha hb hab,Measure.add_apply,ENNReal.toReal_add
        (ne_top_of_le_ne_top (measure_ne_top ν₀ C) (h₁ C))
        (ne_top_of_le_ne_top (measure_ne_top ν₀ C) (h₂ C))]
    · intro B hBA hB
      exact congrArg (fun σ : Measure Z => (σ C).toReal) (hIndicator B hBA hB)
    · intro g hg hle
      obtain ⟨h₁,h₂⟩ := hEval g hg hle
      exact abs_le.mpr ⟨by linarith only [h₂,(ENNReal.toReal_nonneg : 0 ≤ (H g C).toReal)],
        by linarith only [h₁,(ENNReal.toReal_nonneg : 0 ≤ (K g C).toReal)]⟩
  exact (hHread i f hf hfA y hy).symm.trans (hEq.trans (hK hfA))

#print axioms secondMarginal_of_threeRows
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
variable {P : Y → Measure S} [∀ y, IsFiniteMeasure (P y)]
variable {p : S → X} (hp : Measurable p) {μ : Measure X} [IsFiniteMeasure μ]

theorem clippedDensity_recovers_base (u : Measure S) [IsFiniteMeasure u]
    (h : u.map p ≤ μ) : μ.withDensity (clippedBaseDensity u p μ) = u.map p := by
  have hh : clippedBaseDensity u p μ =ᵐ[μ] (u.map p).rnDeriv μ :=
    (Measure.rnDeriv_le_one_of_le h).mono (fun _ hx => min_eq_left hx)
  exact (withDensity_congr_ae hh).trans (Measure.withDensity_rnDeriv_eq _ _ h.absolutelyContinuous)

structure CompanionEventSplit (P : Y → Measure S) [∀ y, IsFiniteMeasure (P y)]
    (p : S → X) (μ : Measure X) (y : Y) (U : Measure S) (A B F : Set X)
    (r : Fin 3 → Measure S) (g : X → ℝ≥0∞) : Prop where
  measurableB : MeasurableSet B
  measurableF : MeasurableSet F
  belowB : B ⊆ A
  belowF : F ⊆ A
  disjoint : Disjoint B F
  rows : ∀ i, PartialAvailableRow P p μ B (r i)
  singular : Pairwise (Function.onFun Measure.MutuallySingular r)
  weight : Measurable g ∧ g ≤ B.indicator (1 : X → ℝ≥0∞)
  represented : (r 0).withDensity (g ∘ p) = U.restrict (p ⁻¹' B)
  baseDensity : (U.restrict (p ⁻¹' B)).map p = (μ.restrict B).withDensity g
  equiv : r 0 ≪ U.restrict (p ⁻¹' B)
  fullOnF : U.restrict (p ⁻¹' F) = (P y).restrict (p ⁻¹' F)
  split : U.restrict (p ⁻¹' B) + U.restrict (p ⁻¹' F) = U

include hp in
theorem splitCompanionEvent (hP : ∀ y, (P y).map p = μ) {A : Set X} (hA : MeasurableSet A)
    (y z : Y) (hs : ((P y).restrict (p ⁻¹' A)).MutuallySingular ((P z).restrict (p ⁻¹' A)))
    {C : Set S} (hC : MeasurableSet C) :
    ∃ B F r g, CompanionEventSplit P p μ y (((P y).restrict (p ⁻¹' A)).restrict C) A B F r g := by
  classical
  let r := (P y).restrict (p ⁻¹' A)
  let s := (P z).restrict (p ⁻¹' A)
  let u := r.restrict C
  let v := r.restrict Cᶜ
  let μA := μ.restrict A
  have hm (i : Y) : ((P i).restrict (p ⁻¹' A)).map p = μA := by
    rw [← Measure.restrict_map hp hA,hP]
  have hu : u.map p ≤ μA := (Measure.map_mono Measure.restrict_le_self hp).trans_eq (hm y)
  have hv : v.map p ≤ μA := (Measure.map_mono Measure.restrict_le_self hp).trans_eq (hm y)
  let g := clippedBaseDensity u p μA
  let d := clippedBaseDensity v p μA
  have hgm : Measurable g := clippedBaseDensity_measurable _ _ _
  have hdm : Measurable d := clippedBaseDensity_measurable _ _ _
  have hg₁ : g ≤ 1 := fun _ => min_le_right _ _
  have hdu : μA.withDensity g = u.map p := clippedDensity_recovers_base _ hu
  have hdv : μA.withDensity d = v.map p := clippedDensity_recovers_base _ hv
  have hå : g+d =ᵐ[μA] 1 := by
    apply (withDensity_eq_iff_of_sigmaFinite (hgm.add hdm).aemeasurable measurable_one.aemeasurable).mp
    rw [withDensity_add_left hgm,withDensity_one,hdu,hdv,← Measure.map_add _ _ hp,
      show u+v = r from Measure.restrict_add_restrict_compl hC,hm y]
  let B := A ∩ {x | 0 < g x ∧ g x < 1 ∧ g x+d x=1}
  let F := A ∩ {x | g x=1}
  have hBm : MeasurableSet B :=
    hA.inter ((measurableSet_lt measurable_const hgm).inter
      ((measurableSet_lt hgm measurable_const).inter (measurableSet_eq_fun (hgm.add hdm) measurable_const)))
  have hFm : MeasurableSet F := hA.inter (measurableSet_eq_fun hgm measurable_const)
  have hBA : B ⊆ A := inter_subset_left
  have hFA : F ⊆ A := inter_subset_left
  have hBF : Disjoint B F := disjoint_left.mpr (fun x hb hf => hb.2.2.1.ne hf.2)
  have hB₀ : B ⊆ partialRowPatch u p μA := fun _ h => h.2.1
  have hB₁ : B ⊆ partialRowPatch v p μA := by
    intro x hx
    change 0 < d x
    by_contra! h
    have hh : d x = 0 := bot_unique h
    have he := hx.2.2.2
    rw [hh,add_zero] at he
    exact hx.2.2.1.ne he
  let r₀ := (normalizedPartialRow u p μA).restrict (p ⁻¹' B)
  let r₁ := (normalizedPartialRow v p μA).restrict (p ⁻¹' B)
  let r₂ := s.restrict (p ⁻¹' B)
  have hm₀ : r₀.map p = μ.restrict B := by
    change ((normalizedPartialRow u p μA).restrict (p ⁻¹' B)).map p = _
    rw [← Measure.restrict_map hp hBm,normalizedPartialRow_map hp hu,
      Measure.restrict_restrict_of_subset hB₀,Measure.restrict_restrict_of_subset hBA]
  have hm₁ : r₁.map p = μ.restrict B := by
    change ((normalizedPartialRow v p μA).restrict (p ⁻¹' B)).map p = _
    rw [← Measure.restrict_map hp hBm,normalizedPartialRow_map hp hv,
      Measure.restrict_restrict_of_subset hB₁,Measure.restrict_restrict_of_subset hBA]
  have hm₂ : r₂.map p = μ.restrict B := by
    change (s.restrict (p ⁻¹' B)).map p = _
    rw [← Measure.restrict_map hp hBm,hm z,Measure.restrict_restrict_of_subset hBA]
  have ha₀ : r₀ ≪ u.restrict (p ⁻¹' B) :=
    (normalizedPartialRow_absolutelyContinuous u p μA).restrict _
  have ha₁ : r₁ ≪ v.restrict (p ⁻¹' B) :=
    (normalizedPartialRow_absolutelyContinuous v p μA).restrict _
  have hac₀ : r₀ ≪ r := ha₀.trans (Measure.absolutelyContinuous_of_le
    (Measure.restrict_le_self.trans Measure.restrict_le_self))
  have hac₁ : r₁ ≪ r := ha₁.trans (Measure.absolutelyContinuous_of_le
    (Measure.restrict_le_self.trans Measure.restrict_le_self))
  have hac₂ : r₂ ≪ s := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hSep : u ⟂ₘ v := by
    refine ⟨Cᶜ,hC.compl,?_,?_⟩
    · change r.restrict C Cᶜ = 0
      rw [Measure.restrict_apply hC.compl,compl_inter_self,measure_empty]
    · change r.restrict Cᶜ Cᶜᶜ = 0
      rw [compl_compl,Measure.restrict_apply hC,inter_compl_self,measure_empty]
  let a : Fin 3 → Measure S := ![r₀,r₁,r₂]
  have hGen (i : Fin 3) : PartialAvailableRow P p μ B (a i) := by
    have hr : CountablyGeneratedAC P r := (CountablyGeneratedAC.generator P y).mono Measure.restrict_le_self
    have hs : CountablyGeneratedAC P s := (CountablyGeneratedAC.generator P z).mono Measure.restrict_le_self
    fin_cases i
    · exact ⟨hr.trans_ac hac₀,hm₀⟩
    · exact ⟨hr.trans_ac hac₁,hm₁⟩
    · exact ⟨hs.trans_ac hac₂,hm₂⟩
  have h12 := hSep.mono_ac (ha₀.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))
    (ha₁.trans (Measure.absolutelyContinuous_of_le Measure.restrict_le_self))
  have h13 := hs.mono_ac hac₀ hac₂
  have h23 := hs.mono_ac hac₁ hac₂
  have hdis : Pairwise (Function.onFun Measure.MutuallySingular a) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (hij rfl).elim
      | exact h12
      | exact h13
      | exact h23
      | exact h12.symm
      | exact h13.symm
      | exact h23.symm
  let f := B.indicator g
  have hfm : Measurable f := hgm.indicator hBm
  have hf₁ : f ≤ B.indicator (1 : X → ℝ≥0∞) := by
    intro x
    by_cases hx : x ∈ B
    · simpa only [f,indicator_of_mem hx] using hg₁ x
    · simp only [f,indicator_of_notMem hx,le_rfl]
  have hrep : (r₀.withDensity (f ∘ p)) = u.restrict (p ⁻¹' B) := by
    have he : f ∘ p =ᵐ[r₀] g ∘ p := by
      have hS := ae_restrict_mem (μ := normalizedPartialRow u p μA) (hp hBm)
      exact hS.mono (fun x hx => indicator_of_mem (show p x ∈ B from hx) _)
    exact (withDensity_congr_ae he).trans ((restrict_withDensity (hp hBm) _).symm.trans
      (congrArg (fun a : Measure S => a.restrict (p ⁻¹' B)) (normalizedPartialRow_recover hp hu)))
  have hMap : (u.restrict (p ⁻¹' B)).map p = (μ.restrict B).withDensity f := by
    rw [← hrep,map_withDensity_pullback _ hp hfm,hm₀]
  have hU_F : u.restrict (p ⁻¹' F) = (P y).restrict (p ⁻¹' F) := by
    apply Measure.eq_of_le_of_measure_univ_eq
      (Measure.restrict_mono Subset.rfl (Measure.restrict_le_self.trans Measure.restrict_le_self))
    have hpF : (u.restrict (p ⁻¹' F)).map p = μ.restrict F := by
      rw [← Measure.restrict_map hp hFm,← hdu,restrict_withDensity hFm,Measure.restrict_restrict_of_subset hFA]
      have he : g =ᵐ[μ.restrict F] 1 := (ae_restrict_mem hFm).mono (fun _ hx => hx.2)
      exact (withDensity_congr_ae he).trans withDensity_one
    have hpF' : ((P y).restrict (p ⁻¹' F)).map p = μ.restrict F := by
      rw [← Measure.restrict_map hp hFm,hP]
    rw [← preimage_univ (f := p),← Measure.map_apply hp MeasurableSet.univ,
      ← Measure.map_apply hp MeasurableSet.univ,hpF,hpF']
  have hSum : u.restrict (p ⁻¹' B) + u.restrict (p ⁻¹' F) = u := by
    rw [← Measure.restrict_union (hBF.preimage p) (hp hFm),← preimage_union]
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    change u (p ⁻¹' (B ∪ F)ᶜ) = 0
    rw [← Measure.map_apply hp (hBm.union hFm).compl,← hdu,withDensity_apply _ (hBm.union hFm).compl]
    have he : g =ᵐ[μA.restrict (B ∪ F)ᶜ] 0 := by
      filter_upwards [ae_restrict_of_ae hå,ae_restrict_of_ae (ae_restrict_mem hA),
        ae_restrict_mem (hBm.union hFm).compl] with x hsum hAx hX
      by_contra! h0
      have hgx : 0 < g x := bot_lt_iff_ne_bot.mpr h0
      by_cases h₁ : g x = 1
      · exact hX (Or.inr ⟨hAx,h₁⟩)
      · exact hX (Or.inl ⟨hAx,hgx,lt_of_le_of_ne (hg₁ x) h₁,hsum⟩)
    rw [lintegral_congr_ae he]
    simp only [Pi.zero_apply,lintegral_const,zero_mul]
  exact ⟨B,F,a,f,⟨hBm,hFm,hBA,hFA,hBF,hGen,hdis,⟨hfm,hf₁⟩,hrep,hMap,ha₀,hU_F,hSum⟩⟩

#print axioms splitCompanionEvent
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
noncomputable section
universe us uo ux uz uy uk
variable {S : Type us} {Ω : Type uo} {X : Type ux} {Z : Type uz} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : S → X} {q : Ω → Z} (hp : Measurable p) (hq : Measurable q) {μ : Measure X} [IsFiniteMeasure μ]
variable (hF : PastingsClosed (measurablePullbackBase hp) P)
variable (hs : ComplementaryCutSingular (measurablePullbackBase hp) P T)
variable (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
variable (hM : CutMassReadout (measurablePullbackBase hp) P T)
variable (hMass : ∀ y, (T y) univ = (P y) univ)
variable (hw : EventOverlapWitness (measurablePullbackBase hp) P)
variable {D : PositiveBandArrow T P}

theorem finiteBandPart_restrict_of_ac_iff {v r : Measure S} [IsFiniteMeasure v] [IsFiniteMeasure r]
    {C : Set S} (hC : MeasurableSet C) (h₁ : r ≪ v.restrict C) (h₂ : v.restrict C ≪ r) :
    finiteBandPart (fun _ : Unit => r) v = v.restrict C := by
  have hle : v.restrict C ≤ finiteBandPart (fun _ : Unit => r) v :=
    finiteBandPart_greatest _ ((CountablyGeneratedAC.generator (fun _ : Unit => r) ()).trans_ac h₂)
      Measure.restrict_le_self
  let u := finiteBandPart (fun _ : Unit => r) v
  have hAC : u ≪ v.restrict C := by
    obtain ⟨J,hJ,hJAC⟩ := finiteBandPart_mem (fun _ : Unit => r) v
    exact hJAC.trans (Measure.absolutelyContinuous_sum_left (fun _ => h₁))
  have hNull : (v.restrict C) Cᶜ = 0 := by rw [Measure.restrict_apply hC.compl,compl_inter_self,measure_empty]
  have he : u.restrict C = u := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]
    exact hAC hNull)
  refine le_antisymm ?_ hle
  change u ≤ v.restrict C
  rw [← he]
  exact Measure.restrict_mono Subset.rfl (finiteBandPart_le _ _)

include hp hq hF hs hT hM hMass hw in
/-- The straightened indicator fragment of a row with a singular
companion has precisely the common second marginal of its base mass. -/
theorem companionRowIndicator_secondMarginal [Nonempty Y]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hCorr : CompleteSourceBandCorrespondence.{us,uo,ux,uy,0,uk}
      (unmarkedPartialRowRepresentation hp hF hs hT hM) D)
    (ν₀ : Measure Z) [IsFiniteMeasure ν₀] (hQ : ∀ y, (T y).map q = ν₀)
    (L : PositiveBandArrow (fun _ : Y => μ) (fun _ : Y => ν₀))
    (hLone : L.map μ = ν₀)
    (hLcut : ∀ (B : Set X), MeasurableSet B → ∀ y, L.map (μ.restrict B) =
      (partialHostRow P T (p ⁻¹' B) y).map q)
    {A : Set X} (hA : MeasurableSet A) (y z : Y)
    (hComp : ((P y).restrict (p ⁻¹' A)).MutuallySingular ((P z).restrict (p ⁻¹' A)))
    {C : Set S} (hC : MeasurableSet C) :
    (recoveredBandProjection (eventBandReadoutFamily (measurablePullbackBase hp) P T C)
      (partialHostRow P T (p ⁻¹' A) y)).map q =
        L.map (((P y).restrict (p ⁻¹' A)).restrict C |>.map p) := by
  classical
  let b := measurablePullbackBase hp
  let R := unmarkedPartialRowRepresentation hp hF hs hT hM
  let u := ((P y).restrict (p ⁻¹' A)).restrict C
  obtain ⟨B,F,r,g,split⟩ := splitCompanionEvent hp hP hA y z hComp hC
  let θ (B : Set X) := partialHostRow P T (p ⁻¹' B) y
  let η (B : Set X) := finiteBandPart (eventBandGenerators b P T C) (θ B)
  have hFam (E : Set S) : eventBandReadoutFamily b P T E = eventBandGenerators b P T E :=
    funext (fun j => recoveredBandProjection_eq _ _)
  have hGen (B : Set X) : CountablyGeneratedAC T (θ B) :=
    (CountablyGeneratedAC.generator T y).mono (finiteBandPart_le _ _)
  have hGenη (B : Set X) : CountablyGeneratedAC T (η B) := (hGen B).mono (finiteBandPart_le _ _)
  have hDec (B : Set X) (hB : MeasurableSet B) : D.map (θ B) = (P y).restrict (p ⁻¹' B) := by
    have hh : recoveredBandProjection (eventBandReadoutFamily b P T (p ⁻¹' B)) (T y) = θ B := by
      rw [hFam,recoveredBandProjection_eq]
      exact originalEventBand_eq_baseCut hF hs hT hM hMass hw
        (MeasurableSpace.measurableSet_comap.mpr ⟨B,hB,rfl⟩) _
    exact (finiteDecoder_congr _ _ hh.symm).trans ((hD.restrict _ (hp hB)).trans
      (congrArg (fun a : Measure S => a.restrict (p ⁻¹' B)) (hD.recover y)))
  have hDecη (A' : Set X) (hA' : MeasurableSet A') :
      D.map (η A') = ((P y).restrict (p ⁻¹' A')).restrict C := by
    have hh : recoveredBandProjection (eventBandReadoutFamily b P T C) (θ A') = η A' := by
      rw [hFam,recoveredBandProjection_eq]
    exact (finiteDecoder_congr _ _ hh.symm).trans ((hD.restrict _ hC).trans
      (congrArg (fun a : Measure S => a.restrict C) (hDec A' hA')))
  have hCutLe {B : Set X} (hB : MeasurableSet B) (hBA : B ⊆ A) : θ B ≤ θ A := by
    have hba := (preimage_mono (f := p) hBA)
    have he (D₀ : Set X) (hD₀ : MeasurableSet D₀) :
        finiteBandPart (eventBandGenerators b P T (p ⁻¹' D₀)) (T y) = θ D₀ :=
      originalEventBand_eq_baseCut hF hs hT hM hMass hw
        (MeasurableSpace.measurableSet_comap.mpr ⟨D₀,hD₀,rfl⟩) _
    rw [← he B hB,← he A hA]
    exact finiteBandPart_mono_family _ _ (eventBandGenerators_mem_larger hba) _
  have hEtaLe {B : Set X} (hB : MeasurableSet B) (hBA : B ⊆ A) : η B ≤ η A :=
    finiteBandPart_greatest _ (finiteBandPart_mem _ _) ((finiteBandPart_le _ _).trans (hCutLe hB hBA))
  have hDecU {B : Set X} (hB : MeasurableSet B) (hBA : B ⊆ A) :
      ((P y).restrict (p ⁻¹' B)).restrict C = u.restrict (p ⁻¹' B) := by
    change _ = (((P y).restrict (p ⁻¹' A)).restrict C).restrict (p ⁻¹' B)
    rw [Measure.restrict_restrict (hp hB),inter_comm (p ⁻¹' B) C,
      ← Measure.restrict_restrict hC,Measure.restrict_restrict_of_subset (preimage_mono hBA)]
  have hDecB := (hDecη B split.measurableB).trans (hDecU split.measurableB split.belowB)
  have hDecF := (hDecη F split.measurableF).trans
    ((hDecU split.measurableF split.belowF).trans split.fullOnF)
  have hEtaF : η F = θ F := Measure.eq_of_le_of_measure_univ_eq (finiteBandPart_le _ _)
    ((hD.imageMass _ (hGenη F)).symm.trans
      ((congrArg (fun s : Measure S => s univ) (hDecF.trans (hDec F split.measurableF).symm)).trans
        (hD.imageMass _ (hGen F))))
  have hSep : η B ⟂ₘ θ F := by
    have hR : (θ B).MutuallySingular (θ F) := R.singular ⟨B,split.measurableB⟩ y ⟨F,split.measurableF⟩ y
      (disjoint_base_supported_measures hp μ split.measurableB split.measurableF split.disjoint
        (by rw [← Measure.restrict_map hp split.measurableB,hP])
        (by rw [← Measure.restrict_map hp split.measurableF,hP]))
    exact hR.mono (finiteBandPart_le _ _) le_rfl
  have hAdd : η B + θ F = η A := by
    apply Measure.eq_of_le_of_measure_univ_eq
      (sum_le_of_measure_singular hSep (hEtaLe split.measurableB split.belowB)
        (hEtaF.symm.trans_le (hEtaLe split.measurableF split.belowF)))
    rw [← hD.imageMass _ (hGenη A),← hD.imageMass _ ((hGenη B).add (hGen F)),hD.add,
      hDecB,hDec F split.measurableF,← split.fullOnF,split.split,hDecη A hA]
  let U₀ := u.restrict (p ⁻¹' B)
  have hRestr : U₀ = (P y).restrict (C ∩ p ⁻¹' B) := by
    change u.restrict (p ⁻¹' B) = _
    rw [← hDecU split.measurableB split.belowB,Measure.restrict_restrict hC]
  let : ∀ i, IsFiniteMeasure (r i) := fun i =>
    measure_solidHull_finite hp ((split.rows i).2.trans_le Measure.restrict_le_self)
  have hAC' : U₀ ≪ r 0 :=
    (show (r 0).withDensity (g ∘ p) = U₀ from split.represented) ▸ withDensity_absolutelyContinuous _ _
  have hProj : finiteBandPart (fun _ : Unit => r 0) (P y) = U₀ := by
    have h₁ : r 0 ≪ U₀ := split.equiv
    rw [hRestr] at h₁ hAC' ⊢
    exact finiteBandPart_restrict_of_ac_iff (hC.inter (hp split.measurableB)) h₁ hAC'
  have hΦ : finiteBandPart (partialRowBandImage R (fun _ : Unit => r 0)) (T y) = η B := by
    let V := partialRowBandImage R (fun _ : Unit => r 0)
    let v := finiteBandPart V (η B)
    have hv : CountablyGeneratedAC T v := (hGenη B).mono (finiteBandPart_le _ _)
    have hGood : CountablyGeneratedAC (fun _ : Unit => r 0) U₀ :=
      (CountablyGeneratedAC.generator (fun _ : Unit => r 0) ()).trans_ac hAC'
    have hDv : D.map v = U₀ := by
      let : IsFiniteMeasure (D.map (η B)) := D.finite _ (hGenη B)
      exact (hCorr.intertwine (fun _ : Unit => r 0) (η B) (hGenη B)).trans
        ((finiteDecoder_congr (D := finiteBandPart (fun _ : Unit => r 0)) _ _ hDecB).trans
          (finiteBandPart_eq_self_of_generated _ hGood))
    have hV : v = η B := Measure.eq_of_le_of_measure_univ_eq (finiteBandPart_le _ _)
      ((hD.imageMass _ hv).symm.trans ((congrArg (fun s : Measure S => s univ) (hDv.trans hDecB.symm)).trans
        (hD.imageMass _ (hGenη B))))
    have hv' : v ≤ finiteBandPart V (T y) := finiteBandPart_greatest _ (finiteBandPart_mem _ _)
      ((finiteBandPart_le _ _).trans ((finiteBandPart_le _ _).trans (finiteBandPart_le _ _)))
    have hEq : v = finiteBandPart V (T y) := Measure.eq_of_le_of_measure_univ_eq hv'
      ((hD.imageMass _ hv).symm.trans ((congrArg (fun s : Measure S => s univ) (hDv.trans hProj.symm)).trans
        (hCorr.readout (fun _ : Unit => r 0) y).symm))
    exact hEq.symm.trans hV
  have hWeight := secondMarginal_of_threeRows hp hq hF hs hT hM hMass hw hP hFull hD hCorr ν₀ hQ L hLone hLcut
    split.measurableB r split.rows split.singular 0 g split.weight.1 split.weight.2 y
      (hProj.trans split.represented.symm)
  let : IsFiniteMeasure ((μ.restrict B).withDensity g) := isFiniteMeasure_of_le _
    (boundedDensity_le_self (split.weight.2.trans (indicator_le_self' (fun _ _ => bot_le))))
  have hFirst : (η B).map q = L.map (U₀.map p) := (congrArg (Measure.map q) hΦ.symm).trans
    (hWeight.trans (finiteDecoder_congr (D := L.map) _ _ split.baseDensity.symm))
  have hF' : (θ F).map q = L.map ((u.restrict (p ⁻¹' F)).map p) := by
    have hMap : (u.restrict (p ⁻¹' F)).map p = μ.restrict F := by
      rw [split.fullOnF,← Measure.restrict_map hp split.measurableF,hP]
    exact (hLcut F split.measurableF y).symm.trans (finiteDecoder_congr (D := L.map) _ _ hMap.symm)
  have hMapAdd : U₀.map p + (u.restrict (p ⁻¹' F)).map p = u.map p :=
    (Measure.map_add _ _ hp).symm.trans (congrArg (Measure.map p) split.split)
  rw [hFam,recoveredBandProjection_eq]
  change (η A).map q = L.map (u.map p)
  rw [← hAdd,Measure.map_add _ _ hq,hFirst,hF']
  exact (L.add _ _).symm.trans (finiteDecoder_congr _ _ hMapAdd)

#print axioms companionRowIndicator_secondMarginal
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
noncomputable section
variable {X Ω Y J : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

theorem PositiveBandArrow.map_sum_of_mass {P : Y → Measure X} {T : Y → Measure Ω} (D : PositiveBandArrow T P)
    (hD : ∀ (ν : Measure Ω) [IsFiniteMeasure ν], CountablyGeneratedAC T ν → (D.map ν) univ = ν univ)
    (u : J → Measure Ω)
    [∀ j, IsFiniteMeasure (u j)] [IsFiniteMeasure (Measure.sum u)]
    (hu : CountablyGeneratedAC T (Measure.sum u)) :
    D.map (Measure.sum u) = Measure.sum (fun i => D.map (u i)) := by
  have hl : Measure.sum (fun i => D.map (u i)) ≤ D.map (Measure.sum u) := by
    apply Measure.le_iff.mpr
    intro C hC
    rw [Measure.sum_apply _ hC, ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro K
    have hK : (∑ i ∈ K, u i) ≤ Measure.sum u := by
      apply Measure.le_iff.mpr
      intro A hA
      rw [Measure.finsetSum_apply, Measure.sum_apply _ hA, ENNReal.tsum_eq_iSup_sum]
      exact le_iSup (fun K => ∑ i ∈ K, u i A) K
    have h1 := D.le_map hK
    rw [D.map_finsetSum] at h1
    have hh := h1 C
    rwa [Measure.finsetSum_apply] at hh
  let : IsFiniteMeasure (D.map (Measure.sum u)) := D.finite _ hu
  let : IsFiniteMeasure (Measure.sum (fun i => D.map (u i))) := isFiniteMeasure_of_le _ hl
  apply Eq.symm
  apply Measure.eq_of_le_of_measure_univ_eq hl
  rw [hD _ hu, Measure.sum_apply _ MeasurableSet.univ, Measure.sum_apply _ MeasurableSet.univ]
  exact tsum_congr (fun i => hD _ (hu.mono (Measure.le_sum u i)))
theorem massPreservingArrows_equal_ac_one_row {P : Y → Measure X} {T : Y → Measure Ω}
    {D E : PositiveBandArrow T P}
    (hD : ∀ (ν : Measure Ω) [IsFiniteMeasure ν], CountablyGeneratedAC T ν → (D.map ν) univ = ν univ)
    (hE : ∀ (ν : Measure Ω) [IsFiniteMeasure ν], CountablyGeneratedAC T ν → (E.map ν) univ = ν univ)
    (v : Measure Ω) [IsFiniteMeasure v] (hv : CountablyGeneratedAC T v)
    (hEq : ∀ (u : Measure Ω) [IsFiniteMeasure u], u ≤ v → D.map u = E.map u)
    (μ : Measure Ω) [IsFiniteMeasure μ] (hμ : μ ≪ v) : D.map μ = E.map μ := by
  let f := μ.rnDeriv v
  let C (n : ℕ) := {x | f x ≤ (↑(n + 1) : ℝ≥0∞)}
  let A (n : ℕ) := disjointed C n
  have hC (n : ℕ) : MeasurableSet (C n) := measurableSet_le (Measure.measurable_rnDeriv μ v) measurable_const
  have hA (n : ℕ) : MeasurableSet (A n) := MeasurableSet.disjointed hC n
  have hcover : ∀ᵐ x ∂μ, x ∈ ⋃ n, A n := by
    rw [show (⋃ n, A n) = ⋃ n, C n from iUnion_disjointed]
    filter_upwards [hμ.ae_le (Measure.rnDeriv_lt_top μ v)] with x hx
    apply mem_iUnion.mpr
    by_contra! hh
    have hz : (∞ : ℝ≥0∞) ≤ f x := by
      rw [← ENNReal.iSup_natCast]
      apply iSup_le
      intro n
      exact (show (↑n : ℝ≥0∞) ≤ ↑(n+1) from by exact_mod_cast Nat.le_succ n).trans
        (le_of_not_ge (show ¬ f x ≤ (↑(n+1) : ℝ≥0∞) from hh n))
    exact (not_lt_of_ge hz) hx
  let u (n : ℕ) := μ.restrict (A n)
  have hs : Measure.sum u = μ := (Measure.restrict_iUnion (disjoint_disjointed C) hA).symm.trans
    (Measure.restrict_eq_self_of_ae_mem hcover)
  let : IsFiniteMeasure (Measure.sum u) := by rw [hs]; infer_instance
  have hSum : CountablyGeneratedAC T (Measure.sum u) :=
    hs ▸ hv.trans_ac hμ
  have hN (n : ℕ) : D.map (u n) = E.map (u n) := by
    let c : ℝ≥0 := ↑(n + 1)
    have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    apply twoPositiveArrows_equal_of_below_scaled D E hEq hc
    have hm : v.withDensity f = μ := Measure.withDensity_rnDeriv_eq μ v hμ
    change μ.restrict (A n) ≤ c • v
    rw [← hm,restrict_withDensity (hA n)]
    have hle : (v.restrict (A n)).withDensity f ≤
        (v.restrict (A n)).withDensity (fun _ => (c : ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards [ae_restrict_mem (μ := v) (hA n)] with x hx
      have ht := (disjointed_le C n) hx
      change f x ≤ (↑(n + 1) : ℝ≥0∞) at ht
      simpa only [c,ENNReal.coe_natCast] using ht
    refine hle.trans ?_
    rw [withDensity_const]
    exact smul_le_smul_left (c : ℝ≥0∞) Measure.restrict_le_self
  exact (finiteDecoder_congr (D := D.map) _ _ hs.symm).trans
    ((D.map_sum_of_mass hD u hSum).trans ((congrArg Measure.sum (funext hN)).trans
      ((E.map_sum_of_mass hE u hSum).symm.trans (finiteDecoder_congr (D := E.map) _ _ hs))))
theorem massPreservingArrows_equal_ac_of_indicators {P : Y → Measure X} {T : Y → Measure Ω}
    {D E : PositiveBandArrow T P}
    (hD : ∀ (ν : Measure Ω) [IsFiniteMeasure ν], CountablyGeneratedAC T ν → (D.map ν) univ = ν univ)
    (hE : ∀ (ν : Measure Ω) [IsFiniteMeasure ν], CountablyGeneratedAC T ν → (E.map ν) univ = ν univ)
    (v : Measure Ω) [IsFiniteMeasure v] (hv : CountablyGeneratedAC T v)
    (hEq : ∀ C : Set Ω, MeasurableSet C → D.map (v.restrict C) = E.map (v.restrict C))
    (μ : Measure Ω) [IsFiniteMeasure μ] (hμ : μ ≪ v) : D.map μ = E.map μ := by
  apply massPreservingArrows_equal_ac_one_row hD hE v hv _ μ hμ
  intro u _ hu
  let f := u.rnDeriv v
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  let w (g : Ω → ℝ≥0∞) := v.withDensity (fun x => min 1 (g x))
  let instW (g : Ω → ℝ≥0∞) : IsFiniteMeasure (w g) := isFiniteMeasure_of_le v
    ((withDensity_mono (Eventually.of_forall (fun _ => min_le_left _ _))).trans_eq withDensity_one)
  have hW (g : Ω → ℝ≥0∞) (hg : g ≤ 1) : w g = v.withDensity g := by
    apply congrArg (fun g => v.withDensity g)
    funext x
    exact min_eq_right (hg x)
  have hWa (g : Ω → ℝ≥0∞) : CountablyGeneratedAC T (w g) :=
    hv.trans_ac (withDensity_absolutelyContinuous _ _)
  have hWle (g : Ω → ℝ≥0∞) : w g ≤ v := (withDensity_mono (Eventually.of_forall (fun _ => min_le_left _ _))).trans_eq withDensity_one
  have hAdd (a b : Ω → ℝ≥0∞) (ha : Measurable a) (hab : a+b ≤ 1) : w (a+b) = w a + w b := by
    rw [hW _ hab,hW _ ((le_add_right le_rfl).trans hab),hW _ ((le_add_left le_rfl).trans hab)]
    exact withDensity_add_left ha b
  have hWu : w f = u := by
    refine (withDensity_congr_ae ((Measure.rnDeriv_le_one_of_le hu).mono fun x hx => min_eq_right hx)).trans ?_
    exact Measure.withDensity_rnDeriv_eq _ _ hu.absolutelyContinuous
  have hFin (g : Ω → ℝ≥0∞) : IsFiniteMeasure (D.map (w g)) := D.finite _ (hWa g)
  have hFinE (g : Ω → ℝ≥0∞) : IsFiniteMeasure (E.map (w g)) := E.finite _ (hWa g)
  have hExact : D.map (w f) = E.map (w f) := by
    ext C hC
    let : ∀ g, IsFiniteMeasure (D.map (w g)) := hFin
    let : ∀ g, IsFiniteMeasure (E.map (w g)) := hFinE
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    have hInd : (univ : Set Ω).indicator (1 : Ω → ℝ≥0∞) = 1 := indicator_univ _
    have hTop : (min 1 ∘ f) ≤ (1 : Ω → ℝ≥0∞) := fun _ => min_le_left _ _
    let g := fun x => min 1 (f x)
    have hg : Measurable g := measurable_const.min hf
    have hg₁ : g ≤ 1 := fun _ => min_le_left _ _
    have hWfg : w f = w g := by
      change v.withDensity g = _
      exact (hW g hg₁).symm
    have hSame₀ := finiteDecoder_congr (D := D.map) _ _ hWfg
    have hSame₁ := finiteDecoder_congr (D := E.map) _ _ hWfg
    rw [hSame₀,hSame₁]
    apply boundedWeightAdditive_unique MeasurableSet.univ (fun a => (D.map (w a) C).toReal)
      (fun a => (E.map (w a) C).toReal) (v univ).toReal _ _ _ _ g hg (hInd.symm ▸ hg₁)
    · intro a b ha hb hab
      rw [hInd] at hab
      have he := finiteDecoder_congr (D := D.map) _ _ (hAdd a b ha hab)
      rw [he,D.add,Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    · intro a b ha hb hab
      rw [hInd] at hab
      have he := finiteDecoder_congr (D := E.map) _ _ (hAdd a b ha hab)
      rw [he,E.add,Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    · intro B _ hB
      have hh : w (B.indicator 1) = v.restrict B :=
        (hW _ (indicator_le_self' (fun _ _ => bot_le))).trans (withDensity_indicator_one hB)
      rw [finiteDecoder_congr (D := D.map) _ _ hh,finiteDecoder_congr (D := E.map) _ _ hh,hEq B hB]
    · intro a ha hle
      have haD : (D.map (w a) C).toReal ≤ (v univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _)
          ((measure_mono (subset_univ C)).trans ((hD _ (hWa a)).trans_le (hWle a univ)))
      have haE : (E.map (w a) C).toReal ≤ (v univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _)
          ((measure_mono (subset_univ C)).trans ((hE _ (hWa a)).trans_le (hWle a univ)))
      exact abs_le.mpr ⟨by linarith only [haE,(ENNReal.toReal_nonneg : 0 ≤ (D.map (w a) C).toReal)],
        by linarith only [haD,(ENNReal.toReal_nonneg : 0 ≤ (E.map (w a) C).toReal)]⟩
  exact (finiteDecoder_congr (D := D.map) _ _ hWu.symm).trans
    (hExact.trans (finiteDecoder_congr (D := E.map) _ _ hWu))


#print axioms massPreservingArrows_equal_ac_of_indicators
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
noncomputable section
universe us uo ux uz uy uk
variable {S : Type us} {Ω : Type uo} {X : Type ux} {Z : Type uz} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : S → X} {q : Ω → Z} (hp : Measurable p) (hq : Measurable q) {μ : Measure X} [IsFiniteMeasure μ]

/-- Positive and signed physical marginal operators on the generated
bands. The target principal signed band is the density model of L¹. -/
def fixedMarginalArrow {U V I : Type*} [MeasurableSpace U] [MeasurableSpace V] [Nonempty I]
    (G : I → Measure U) {k : U → V} (hk : Measurable k) (m : Measure V) (h : ∀ i, (G i).map k = m) :
    PositiveBandArrow G (fun _ : I => m) where
  map u _ := u.map k
  finite u _ _ := Measure.isFiniteMeasure_map _ _
  mem u _ hu := (CountablyGeneratedAC.generator (fun _ : I => m) (Classical.choice ‹Nonempty I›)).trans_ac
    (generatedAC_map_dominated hu hk h)
  add u v _ _ := Measure.map_add _ _ hk
  smul c u _ := Measure.map_smul _ hk.aemeasurable

theorem fixedMarginalArrow_mass {U V I : Type*} [MeasurableSpace U] [MeasurableSpace V] [Nonempty I]
    (G : I → Measure U) {k : U → V} (hk : Measurable k) (m : Measure V) (h : ∀ i, (G i).map k = m)
    (u : Measure U) [IsFiniteMeasure u] : ((fixedMarginalArrow G hk m h).map u) univ = u univ := by
  change (u.map k) univ = _
  rw [Measure.map_apply hk MeasurableSet.univ,preimage_univ]

include hp hq in
theorem companionGeneratingSection_secondMarginal [Nonempty Y]
    (hP : ∀ y, (P y).map p = μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (hF : PastingsClosed (measurablePullbackBase hp) P)
    (hs : ComplementaryCutSingular (measurablePullbackBase hp) P T)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z))
    (hM : CutMassReadout (measurablePullbackBase hp) P T) (hMass : ∀ y, (T y) univ = (P y) univ)
    (hw : EventOverlapWitness (measurablePullbackBase hp) P) {D : PositiveBandArrow T P}
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hCorr : CompleteSourceBandCorrespondence.{us,uo,ux,uy,0,uk}
      (unmarkedPartialRowRepresentation hp hF hs hT hM) D)
    (ν₀ : Measure Z) [IsFiniteMeasure ν₀] (hQ : ∀ y, (T y).map q = ν₀)
    (L : PositiveBandArrow (fun _ : Y => μ) (fun _ : Y => ν₀))
    (hLone : L.map μ = ν₀)
    (hLmass : ∀ a : Measure X, ∀ [IsFiniteMeasure a], CountablyGeneratedAC (fun _ : Y => μ) a →
      (L.map a) univ = a univ)
    (hLcut : ∀ (B : Set X), MeasurableSet B → ∀ y, L.map (μ.restrict B) =
      (partialHostRow P T (p ⁻¹' B) y).map q)
    {J : Set (SupportedPartialRow (measurablePullbackBase hp) P univ)}
    (hComp : ∀ r ∈ J, HasSingularPartialCompanion hp r)
    (hDis : J.Pairwise (Function.onFun Measure.MutuallySingular (sourcePartial (measurablePullbackBase hp) P)))
    (hSpan : ∀ (u : Measure S) [IsFiniteMeasure u], CountablyGeneratedAC P u →
      CountablyGeneratedAC (fun j : J => sourcePartial (measurablePullbackBase hp) P j.1) u)
    {I : (u : Measure S) → [IsFiniteMeasure u] → Measure Ω}
    (hI : OriginalPositiveSectionSpec (measurablePullbackBase hp) P T J D.map I)
    (u : Measure S) [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u) :
    (I u).map q = L.map (u.map p) := by
  let b := measurablePullbackBase hp
  let W : PositiveBandArrow P (fun _ : Y => ν₀) := {
    map := fun a _ => (I a).map q
    finite := by intro a _ ha; let := hI.finite a ha; exact Measure.isFiniteMeasure_map _ _
    mem := by
      intro a _ ha
      exact (CountablyGeneratedAC.generator (fun _ : Y => ν₀) (Classical.choice ‹Nonempty Y›)).trans_ac
        (generatedAC_map_dominated (hI.image a ha) hq hQ)
    add := by intro a d _ _; rw [hI.add,Measure.map_add _ _ hq]
    smul := by intro c a _; rw [hI.smul,Measure.map_smul _ hq.aemeasurable]
  }
  let V : PositiveBandArrow P (fun _ : Y => ν₀) := {
    map := fun a _ => L.map (a.map p)
    finite := by
      intro a _ ha
      exact L.finite _ ((CountablyGeneratedAC.generator (fun _ : Y => μ) (Classical.choice ‹Nonempty Y›)).trans_ac
        (generatedAC_map_dominated ha hp hP))
    mem := by
      intro a _ ha
      exact L.mem _ ((CountablyGeneratedAC.generator (fun _ : Y => μ) (Classical.choice ‹Nonempty Y›)).trans_ac
        (generatedAC_map_dominated ha hp hP))
    add := by
      intro a d _ _
      exact (finiteDecoder_congr (D := L.map) _ _ (Measure.map_add a d hp)).trans (L.add _ _)
    smul := by
      intro c a _
      exact (finiteDecoder_congr (D := L.map) _ _ (Measure.map_smul c hp.aemeasurable)).trans (L.smul _ _)
  }
  have hWM (a : Measure S) [IsFiniteMeasure a] (ha : CountablyGeneratedAC P a) : W.map a univ = a univ := by
    change ((I a).map q) univ = _
    rw [Measure.map_apply hq MeasurableSet.univ,preimage_univ,hI.mass a ha]
  have hVM (a : Measure S) [IsFiniteMeasure a] (ha : CountablyGeneratedAC P a) : V.map a univ = a univ := by
    change (L.map (a.map p)) univ = _
    rw [hLmass (a.map p) ((CountablyGeneratedAC.generator (fun _ : Y => μ) (Classical.choice ‹Nonempty Y›)).trans_ac
      (generatedAC_map_dominated ha hp hP)),Measure.map_apply hp MeasurableSet.univ,preimage_univ]
  let r (j : J) := sourcePartial b P j.1
  have hrD : Pairwise (Function.onFun Measure.MutuallySingular r) := by
    intro i j hij
    exact hDis i.2 j.2 (fun e => hij (Subtype.ext e))
  have hInd (j : J) (C : Set S) (hC : MeasurableSet C) : W.map ((r j).restrict C) = V.map ((r j).restrict C) := by
    obtain ⟨z,hz⟩ := hComp j.1 j.2
    let A := partialRowMark hp j.1
    have hAp : p ⁻¹' A.1 = j.1.patch := partialRowMark_preimage hp j.1
    have hh := hI.prescribedIndicators j.1 j.2 hC
    change I ((r j).restrict C) = recoveredBandProjection (eventBandReadoutFamily b P T C)
      (recoveredBandProjection (cutChanges P T j.1.patch) (T j.1.row)) at hh
    rw [← hAp] at hh
    have hInner := recoveredBandProjection_eq (cutChanges P T (p ⁻¹' A.1)) (T j.1.row)
    rw [hInner] at hh
    have hDone := companionRowIndicator_secondMarginal hp hq hF hs hT hM hMass hw hP hFull hD hCorr ν₀ hQ
      L hLone hLcut A.2 j.1.row z (hAp.symm ▸ hz) hC
    change (I ((r j).restrict C)).map q = L.map (((r j).restrict C).map p)
    exact (congrArg (Measure.map q) hh).trans (hDone.trans
      (finiteDecoder_congr (D := L.map) _ _ (congrArg (fun a : Set S =>
        ((((P j.1.row).restrict a).restrict C).map p)) hAp)))
  let a := principalRowPiece r u
  have hSum : Measure.sum a = u := principalRowPieces_sum r hrD u (hSpan u hu)
  let : IsFiniteMeasure (Measure.sum a) := by rw [hSum]; infer_instance
  have hSumAC : CountablyGeneratedAC P (Measure.sum a) := hSum ▸ hu
  have hEq (j : J) : W.map (a j) = V.map (a j) :=
    massPreservingArrows_equal_ac_of_indicators hWM hVM (r j)
      ((CountablyGeneratedAC.generator P j.1.row).mono Measure.restrict_le_self) (hInd j) _ (principalRowPiece_AC r u j)
  change W.map u = V.map u
  exact (finiteDecoder_congr (D := W.map) _ _ hSum.symm).trans
    ((W.map_sum_of_mass hWM a hSumAC).trans ((congrArg Measure.sum (funext hEq)).trans
      ((V.map_sum_of_mass hVM a hSumAC).symm.trans (finiteDecoder_congr (D := V.map) _ _ hSum))))

#print axioms companionGeneratingSection_secondMarginal
end
end InvariantsAndUniversality.MeasureGeometry
namespace InvariantsAndUniversality.MeasureGeometry
open MeasureTheory Set Filter InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators
noncomputable section
universe us uo ux uz uy uk
variable {S : Type us} {Ω : Type uo} {X : Type ux} {Z : Type uz} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
variable {P : Y → Measure S} {T : Y → Measure Ω} [∀ y, IsFiniteMeasure (P y)] [∀ y, IsFiniteMeasure (T y)]
variable {p : S → X} {q : Ω → Z} (hp : Measurable p) (hq : Measurable q) {μ : Measure X} [IsFiniteMeasure μ]
variable [Nonempty Y]
variable (hP : ∀ y, (P y).map p = μ)
variable {ν₀ : Measure Z} (hQ : ∀ y, (T y).map q = ν₀)

include hp hq hP hQ in
theorem secondMarginal_lift_to_signed [IsFiniteMeasure ν₀]
    (L : PositiveBandArrow (fun _ : Y => μ) (fun _ : Y => ν₀))
    {I : (u : Measure S) → [IsFiniteMeasure u] → Measure Ω}
    (hFin : ∀ (u : Measure S) [IsFiniteMeasure u], CountablyGeneratedAC P u → IsFiniteMeasure (I u))
    (hImg : ∀ (u : Measure S) [IsFiniteMeasure u], CountablyGeneratedAC P u → CountablyGeneratedAC T (I u))
    (SI : signedGeneratedBand P →ₗ[ℝ] signedGeneratedBand T)
    (hSI : ∀ (u : Measure S) [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u),
      letI := hFin u hu
      (SI ⟨u.toSignedMeasure,signed_toSignedMeasure_mem _ _ hu⟩).1 = (I u).toSignedMeasure)
    (hFac : ∀ (u : Measure S) [IsFiniteMeasure u], CountablyGeneratedAC P u → (I u).map q = L.map (u.map p)) :
    (fixedMarginalArrow T hq ν₀ hQ).toSignedLinear.comp SI =
      L.toSignedLinear.comp (fixedMarginalArrow P hp μ hP).toSignedLinear := by
  apply bandLinear_ext_on_positive
  intro u _ hu
  let S₀ := fixedMarginalArrow P hp μ hP
  let T₀ := fixedMarginalArrow T hq ν₀ hQ
  let : IsFiniteMeasure (I u) := hFin u hu
  have hE : SI ⟨u.toSignedMeasure,signed_toSignedMeasure_mem _ _ hu⟩ =
      ⟨(I u).toSignedMeasure,signed_toSignedMeasure_mem T _ (hImg u hu)⟩ := Subtype.ext (hSI u hu)
  apply Subtype.ext
  change (T₀.toSignedLinear (SI _)).1 = (L.toSignedLinear (S₀.toSignedLinear _)).1
  rw [hE]
  have hLeft := T₀.signedVal_positive (I u) (hImg u hu)
  have hRight := signedArrow_comp_on_positive S₀ L u hu
  let : IsFiniteMeasure ((I u).map q) := Measure.isFiniteMeasure_map _ _
  let : IsFiniteMeasure (L.map (u.map p)) := L.finite _ (S₀.mem u hu)
  exact hLeft.trans ((finite_signed_conversion_congr (hFac u hu)).trans hRight.symm)

include hp hq hP hQ in
/-- Theorem 11.3.2 (The second marginal), in the equivalent principal
signed measure bands. RN density identifies these bands with L¹ of the
two finite base measures. The factor holds for every prescribed
generating family with companions, and one such family exists. -/
theorem secondMarginalChannel [IsFiniteMeasure ν₀]
    (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ → Set X} (hRank : ∀ n, ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (h₂ : μ (R 2)ᶜ = 0)
    (hMass : ∀ y, T y univ = P y univ)
    (hT : ∀ y z, overlapDistance (T y) (T z) = overlapDistance (P y) (P z)) :
    ∃ (D : PositiveBandArrow T P)
      (L : PositiveBandArrow (fun _ : Y => μ) (fun _ : Y => ν₀))
      (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map),
      L.map μ = ν₀ ∧ SignedBandMapPositive L.toSignedLinear ∧
      (∀ a : signedGeneratedBand (fun _ : Y => μ), (L.toSignedLinear a).1 univ = a.1 univ) ∧
      (∀ (A : Set X), MeasurableSet A → ∀ y,
        L.map (μ.restrict A) = (partialHostRow P T (p ⁻¹' A) y).map q) ∧
      (∃ J : Set (SupportedPartialRow (measurablePullbackBase hp) P univ),
        (∀ r ∈ J, HasSingularPartialCompanion hp r ∧ sourcePartial (measurablePullbackBase hp) P r ≠ 0) ∧
        J.Pairwise (Function.onFun Measure.MutuallySingular (sourcePartial (measurablePullbackBase hp) P)) ∧
        (∀ (u : Measure S) [IsFiniteMeasure u], CountablyGeneratedAC P u →
          CountablyGeneratedAC (fun j : J => sourcePartial (measurablePullbackBase hp) P j.1) u) ∧
        ∃ (I : (u : Measure S) → [IsFiniteMeasure u] → Measure Ω)
          (hI : OriginalPositiveSectionSpec (measurablePullbackBase hp) P T J D.map I)
          (SI : signedGeneratedBand P →ₗ[ℝ] signedGeneratedBand T),
          OriginalSignedSectionSpec hD hI D.toSignedLinear SI ∧
            (fixedMarginalArrow T hq ν₀ hQ).toSignedLinear.comp SI =
              L.toSignedLinear.comp (fixedMarginalArrow P hp μ hP).toSignedLinear) ∧
      ∀ (J : Set (SupportedPartialRow (measurablePullbackBase hp) P univ)),
        (∀ r ∈ J, HasSingularPartialCompanion hp r) →
        J.Pairwise (Function.onFun Measure.MutuallySingular (sourcePartial (measurablePullbackBase hp) P)) →
        (∀ (u : Measure S) [IsFiniteMeasure u], CountablyGeneratedAC P u →
          CountablyGeneratedAC (fun j : J => sourcePartial (measurablePullbackBase hp) P j.1) u) →
        ∀ (I : (u : Measure S) → [IsFiniteMeasure u] → Measure Ω)
          (_hI : OriginalPositiveSectionSpec (measurablePullbackBase hp) P T J D.map I),
          ∀ (u : Measure S) [IsFiniteMeasure u], CountablyGeneratedAC P u → (I u).map q = L.map (u.map p) := by
  let hF := generatedComplete_implies_paste P hp μ hP hFull
  let hAC := hFull.acComplete hp
  have hS := singularRowsOnCuts_of_rank_two hp hFull hP hRank h₂
  let hs := complementaryCutSingular_of_isometry hF T hT
  let hM := cutMassReadout_of_branching_isometry hF T hT hMass
    (measurablePullbackBase_common_marginal hp μ hP) hS
  let hw := eventOverlapWitness_of_ACCompleteLiftFamily P hp μ hP hAC
  obtain ⟨D,hD,hCorr⟩ := original_abstract_source_band_correspondence_unmarked.{us,uo,ux,uy,0,0}
    (P := P) (T := T) hp μ hP hAC hF hS hT hMass
  obtain ⟨L,hLone,hLmass,hLcut⟩ := secondMarginalPrincipalChannel hp hq hD hP hF hs hT hM hMass hw ν₀ hQ
  refine ⟨D,L,hD,hLone,L.toSignedLinear_positive,L.toSignedLinear_mass hLmass,hLcut,?_,?_⟩
  · let b := measurablePullbackBase hp
    let J₀ : Set (SupportedPartialRow b P univ) := ∅
    obtain ⟨J,_,hJ,hdis,hspan⟩ := maximalDisjointPartialRows_with_property
      (B := HasSingularPartialCompanion hp)
      (fun ν _ hν hn => by
        obtain ⟨r,hr,hNZ,hACr⟩ := sourcePartial_exists_AC_with_companion hp hP hAC hS ν hν hn
        exact ⟨r,⟨hr,hNZ⟩,hACr⟩)
      J₀ (by simp [J₀]) (by simp [J₀])
    obtain ⟨I,hI⟩ := original_positive_section_given_decoder P hp μ hP hAC hF hS T hT hMass J
      (fun r hr => (hJ r hr).2) hdis hD
    obtain ⟨SD, SI, hS⟩ := originalSignedSection_of_positive hD hI
    have hSD : SD = D.toSignedLinear := by
      apply bandLinear_ext_on_positive
      intro a _ ha
      apply Subtype.ext
      exact (hS.decoderPositive a ha).trans (D.signedVal_positive a ha).symm
    exact ⟨J,hJ,hdis,hspan,I,hI,SI,hSD ▸ hS,
      secondMarginal_lift_to_signed hp hq hP hQ L hI.finite hI.image SI hS.sectionPositive
        (companionGeneratingSection_secondMarginal hp hq hP hFull hF hs hT hM hMass hw hD hCorr
          ν₀ hQ L hLone hLmass hLcut (J := J) (fun r hr => (hJ r hr).1) hdis hspan hI)⟩
  · intro J hJ hdis hspan I hI u _ hu
    exact companionGeneratingSection_secondMarginal hp hq hP hFull hF hs hT hM hMass hw hD hCorr
      ν₀ hQ L hLone hLmass hLcut (J := J) hJ hdis hspan hI u hu

#print axioms secondMarginalChannel
end
end InvariantsAndUniversality.MeasureGeometry
