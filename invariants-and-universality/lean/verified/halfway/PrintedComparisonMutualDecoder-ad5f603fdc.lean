module
public import PrintedLocalMultiplicity1141
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal NNReal Topology
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X W V Y I J K : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace V] [MeasurableSpace Y]
variable {G : I→Measure X} {H : J→Measure W} {R : K→Measure V} {p : X→Y} {q : W→Y} {r : V→Y}

def identityPositiveBandArrow (G : I→Measure X) : PositiveBandArrow G G :=
  ⟨fun v _=>v,fun _ t _=>t,fun _ _ h=>h,fun _ _ _ _=>rfl,fun _ _ _=>rfl⟩

def composeProjectedBandArrow [∀ i,IsFiniteMeasure (G i)]
    (A : PositiveBandArrow G H) (B : PositiveBandArrow H R) : PositiveBandArrow G R := by
  let z (u : Measure X) [IsFiniteMeasure u] := finiteBandPart G u
  have fz (u : Measure X) [IsFiniteMeasure u] : IsFiniteMeasure (z u) :=
    isFiniteMeasure_of_le u (finiteBandPart_le G u)
  have mz (u : Measure X) [IsFiniteMeasure u] : CountablyGeneratedAC G (z u) := finiteBandPart_mem G u
  let y (u : Measure X) [IsFiniteMeasure u] : Measure W :=
    let _ := fz u
    A.map (z u)
  have fy (u : Measure X) [IsFiniteMeasure u] : IsFiniteMeasure (y u) :=
    let _ := fz u
    A.finite _ (mz u)
  have my (u : Measure X) [IsFiniteMeasure u] : CountablyGeneratedAC H (y u) :=
    let _ := fz u
    A.mem _ (mz u)
  let m (u : Measure X) [IsFiniteMeasure u] := let _ := fy u; B.map (y u)
  refine ⟨m,fun u _ _=> let _ := fy u; B.finite _ (my u),fun u _ _=> let _ := fy u; B.mem _ (my u),?_,?_⟩
  · intro u v fu fv
    let _ := fu
    let _ := fv
    let _ := fz u
    let _ := fz v
    let _ := fz (u+v)
    have e : y (u+v)=y u+y v :=
      (finiteDecoder_congr (D:=A.map) _ _ (finiteBandPart_add G u v)).trans (A.add _ _)
    let _ := fy u
    let _ := fy v
    let _ := fy (u+v)
    exact (finiteDecoder_congr (D:=B.map) _ _ e).trans (B.add _ _)
  · intro c u fu
    let _ := fu
    let _ := fz u
    let _ := fz (c•u)
    have e : y (c•u)=c•y u :=
      (finiteDecoder_congr (D:=A.map) _ _ (finiteBandPart_smul_nnreal G u c)).trans (A.smul _ _)
    let _ := fy u
    let _ := fy (c•u)
    exact (finiteDecoder_congr (D:=B.map) _ _ e).trans (B.smul _ _)

theorem composeProjectedBandArrow_on [∀ i,IsFiniteMeasure (G i)]
    (A : PositiveBandArrow G H) (B : PositiveBandArrow H R)
    (u : Measure X) [IsFiniteMeasure u] (hu : CountablyGeneratedAC G u) :
    (composeProjectedBandArrow A B).map u= @B.map (A.map u) (A.finite u hu) := by
  let z := finiteBandPart G u
  let _ := isFiniteMeasure_of_le u (finiteBandPart_le G u)
  have hz : z=u := le_antisymm (finiteBandPart_le G u) (finiteBandPart_greatest G hu le_rfl)
  let _ : IsFiniteMeasure (A.map z) := A.finite _ (finiteBandPart_mem G u)
  let _ : IsFiniteMeasure (A.map u) := A.finite _ hu
  change B.map (A.map z)=_
  exact finiteDecoder_congr (D:=B.map) _ _ (finiteDecoder_congr (D:=A.map) _ _ hz)

theorem mutually_markedDecoders_inverse
    [Nonempty I] [∀ i,IsFiniteMeasure (G i)] (T : I→Measure W) [∀ i,IsFiniteMeasure (T i)]
    (mp : Measurable p) (μ : Measure Y) [IsFiniteMeasure μ]
    (hm : ∀ i,(G i).map p=μ)
    (hFull : GeneratedCompleteLiftFamily G p μ)
    {D : PositiveBandArrow T G} {A : PositiveBandArrow G T}
    (hD : MarkedPositiveArrowDecoder G T p q D) (hA : MarkedPositiveArrowDecoder T G q p A) :
    ∀ (u : Measure X) [IsFiniteMeasure u] (hu : CountablyGeneratedAC G u),
      @D.map (A.map u) (A.finite u hu)=u := by
  let C := composeProjectedBandArrow A D
  have he (u : Measure X) [IsFiniteMeasure u] (hu : CountablyGeneratedAC G u) :
      C.map u= @D.map (A.map u) (A.finite u hu) := composeProjectedBandArrow_on A D u hu
  have hC : MarkedPositiveArrowDecoder G G p p C := by
    constructor
    · intro i
      rw [he (G i) (CountablyGeneratedAC.generator G i)]
      let _ := A.finite _ (CountablyGeneratedAC.generator G i)
      exact (finiteDecoder_congr (D:=D.map) _ _ (hA.row i)).trans (hD.row i)
    · intro u _ hu
      rw [he u hu]
      let _ := A.finite u hu
      exact (hD.marginal _ (A.mem u hu)).trans (hA.marginal u hu)
  have hId : MarkedPositiveArrowDecoder G G p p (identityPositiveBandArrow G) :=
    ⟨fun _=>rfl,fun _ _ _=>rfl⟩
  intro u _ hu
  rw [← he u hu]
  exact original_marked_decoder_unique_on_generated_band G G mp mp μ hm hm (hFull.acComplete mp)
    (generatedComplete_implies_paste G mp μ hm hFull)
    (fun _ _ _ _ _ e=>e) (fun _ _=>rfl) hC hId u hu

#print axioms composeProjectedBandArrow_on
#print axioms mutually_markedDecoders_inverse
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
