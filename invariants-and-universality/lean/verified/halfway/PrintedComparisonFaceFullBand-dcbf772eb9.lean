module
public import PrintedComparisonFaceClosure
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal NNReal Topology
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
variable {X W Y I J : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]
variable {G : I→Measure X} {H : J→Measure W} {p : X→Y} {q : W→Y} {μ : Measure Y}

theorem decoder_overlap_nonexpanding
    [∀ i,IsFiniteMeasure (G i)] (T : I→Measure W) [∀ i,IsFiniteMeasure (T i)]
    (mp : Measurable p) (mq : Measurable q)
    {D : (ν : Measure W) → [IsFiniteMeasure ν] → Measure X}
    (hD : MarkedGlobalPositiveDecoderSpec G T p q D)
    (a b : Measure W) [IsFiniteMeasure a] [IsFiniteMeasure b] (ha : CountablyGeneratedAC T a) :
    overlapDistance (D a) (D b)≤overlapDistance a b := by
  let v := a⊓b
  have hv : v≤a := inf_le_left
  let _ : IsFiniteMeasure v := isFiniteMeasure_of_le a hv
  have hac := ha.mono hv
  let _ : IsFiniteMeasure (D v) := hD.finite mp mq v hac
  let _ : IsFiniteMeasure (D a) := hD.finite mp mq a ha
  have hle : D v≤D a⊓D b := le_inf (hD.mono hv) (hD.mono inf_le_right)
  have h1 : (D v univ).toReal≤((D a⊓D b) univ).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top (measure_ne_top (D a) _) ((inf_le_left : D a⊓D b≤D a) _)) (hle _)
  unfold overlapDistance
  rw [hD.mass mp mq a ha]
  rw [hD.mass mp mq v hac] at h1
  exact sub_le_sub_left h1 _

theorem face_isometric_image_is_full_band [Nonempty I]
    [∀ i,IsFiniteMeasure (G i)] (T : I→Measure W) [∀ i,IsFiniteMeasure (T i)]
    (mp : Measurable p) (mq : Measurable q) [IsFiniteMeasure μ]
    (ht : ∀ i,(T i).map q=μ)
    (hFull : GeneratedCompleteLiftFamily G p μ)
    (hiso : ∀ i j,overlapDistance (T i) (T j)=overlapDistance (G i) (G j))
    (hface : finiteConvexFace (actualLiftSet H q μ) (Set.range T))
    {D : (ν : Measure W) → [IsFiniteMeasure ν] → Measure X}
    (hD : MarkedGlobalPositiveDecoderSpec G T p q D) :
    GeneratedCompleteLiftFamily T q μ := by
  classical
  intro ρ hf hρ hr
  let _ := hf
  let _ : IsFiniteMeasure (D ρ) := hD.finite mp mq ρ hρ
  obtain ⟨i,hi⟩ := hFull (D ρ) (hD.mem ρ hρ) ((hD.base ρ hρ).trans hr)
  refine ⟨i,(overlapDistance_common_small_implies_equal ((finite_map_univ mq hr).trans
    (finite_map_univ mq (ht i)).symm) ?_).symm⟩
  intro ε he
  let i₀ : I := Classical.choice inferInstance
  obtain ⟨z,hz,hnear⟩ := face_dominated_approximations T mq _ hface (fun j=>⟨j,rfl⟩)
    (show T i₀∈Set.range T from ⟨i₀,rfl⟩) ρ hr hρ he
  obtain ⟨j,rfl⟩ := hz
  refine ⟨T j,inferInstance,(finite_map_univ mq (ht j)).trans (finite_map_univ mq hr).symm,hnear,?_⟩
  rw [hiso,hi,←hD.row j]
  exact (decoder_overlap_nonexpanding T mp mq hD ρ (T j) hρ).trans_lt hnear

#print axioms face_isometric_image_is_full_band
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
