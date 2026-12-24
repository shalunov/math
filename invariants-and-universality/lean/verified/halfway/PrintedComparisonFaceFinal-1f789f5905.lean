module
public import PrintedComparisonFaceOnto
public import PrintedComparisonExactTypeSufficiency
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal NNReal Topology
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
universe u
variable {X W : Type u} {Y I J : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]
variable {G : I→Measure X} {H : J→Measure W} {p : X→Y} {q : W→Y} {μ : Measure Y}

theorem subband_lifts_are_face {K : Type*} [IsFiniteMeasure μ]
    (R : K→Measure W) (mq : Measurable q) (h : ∀ k,CountablyGeneratedAC H (R k)) :
    finiteConvexFace (actualLiftSet H q μ) (actualLiftSet R q μ) := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    exact ⟨ha.1,ha.2.1.of_generators h,ha.2.2⟩
  · intro a ha b hb t ht
    have hab : (t•a+(1-t)•b).map q=μ := by
      rw [Measure.map_add _ _ mq,Measure.map_smul _ mq.aemeasurable,Measure.map_smul _ mq.aemeasurable,
        ha.2.2,hb.2.2,← add_smul,add_comm t,tsub_add_cancel_of_le ht,one_smul]
    exact ⟨measure_solidHull_finite mq hab.le,(ha.2.1.smul _).add (hb.2.1.smul _),hab⟩
  · intro a ha b hb t ht hu hz
    have h1 : a≪t•a+(1-t)•b :=
      (Measure.absolutelyContinuous_smul ht.ne').trans (Measure.le_add_right le_rfl).absolutelyContinuous
    have h2 : b≪t•a+(1-t)•b :=
      (Measure.absolutelyContinuous_smul (tsub_pos_of_lt hu).ne').trans (Measure.le_add_left le_rfl).absolutelyContinuous
    exact ⟨⟨ha.1,hz.2.1.trans_ac h1,ha.2.2⟩,⟨hb.1,hz.2.1.trans_ac h2,hb.2.2⟩⟩

theorem ActualMarkedOntoBand.isometricFace [∀ i,IsFiniteMeasure (G i)]
    (M : ActualMarkedOntoBand G H p q) (mp : Measurable p) (mq : Measurable q) [IsFiniteMeasure μ]
    (hm : ∀ i,(G i).map p=μ) (hFull : GeneratedCompleteLiftFamily G p μ) :
    ∃ T : I→Measure W,MarkedIsometricLawFamily G H p q μ T ∧
      finiteConvexFace (actualLiftSet H q μ) (Set.range T) := by
  let A := M.asTargetArrow
  let T (i : I) := A.arrow.map (G i)
  have m (i : I) := CountablyGeneratedAC.generator G i
  have hi (i : I) : (T i).map q=μ := (A.mark _ (m i)).trans (hm i)
  have he : Set.range T=actualLiftSet M.row q μ := by
    ext v
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨A.arrow.finite _ (m i),M.forward.arrow.mem _ (m i),hi i⟩
    · intro hv
      let _ := hv.1
      let a := M.reverse.arrow.map v
      let _ : IsFiniteMeasure a := M.reverse.arrow.finite _ hv.2.1
      obtain ⟨i,eq⟩ := hFull a (M.reverse.arrow.mem _ hv.2.1)
        ((M.reverse.mark _ hv.2.1).trans hv.2.2)
      exact ⟨i,(finiteDecoder_congr (D:=A.arrow.map) _ _ eq).trans (M.right v hv.2.1)⟩
  refine ⟨T,⟨fun i=>⟨A.arrow.finite _ (m i),A.arrow.mem _ (m i),hi i⟩,?_,?_⟩,?_⟩
  · intro E hE i j k ek
    change A.arrow.map (G k)=(A.arrow.map (G i)).restrict (q⁻¹' E)+
      (A.arrow.map (G j)).restrict (q⁻¹' Eᶜ)
    rw [finiteDecoder_congr (D:=A.arrow.map) _ _ ek,A.arrow.add,
      A.base_cut mp mq _ (m i) hE,A.base_cut mp mq _ (m j) hE.compl]
  · intro i j
    have ac := (m i).mono (inf_le_left : G i⊓G j≤G i)
    change (T i univ).toReal-((A.arrow.map (G i)⊓A.arrow.map (G j)) univ).toReal=_
    rw [← A.inf _ _ (m i) (m j),A.mass mp mq _ ac]
    unfold T overlapDistance
    rw [A.mass mp mq _ (m i)]
  · rw [he]
    exact subband_lifts_are_face M.row mq M.inside

theorem printed_11_4_2_b_iff_face [Nonempty I] [Nonempty J]
    [∀ i,IsFiniteMeasure (G i)] [∀ j,IsFiniteMeasure (H j)]
    (mp : Measurable p) (mq : Measurable q) (μ : Measure Y) [IsFiniteMeasure μ]
    (hm : ∀ i,(G i).map p=μ) (ht : ∀ j,(H j).map q=μ)
    (hFull : GeneratedCompleteLiftFamily G p μ)
    (bG bH : Cardinal.{u}→Y→Cardinal.{u})
    (hG : PrintedExactTypeFields p G μ bG) (hH : PrintedExactTypeFields q H μ bH) :
    (∀ τ,∀ᵐ x∂μ,bG τ x≤bH τ x)↔
    ∃ T : I→Measure W, MarkedIsometricLawFamily G H p q μ T ∧
      finiteConvexFace (actualLiftSet H q μ) (Set.range T) := by
  rw [printed_11_4_2_b_iff_onto_band mp mq hm ht bG bH hG hH]
  exact ⟨fun ⟨M⟩=>M.isometricFace mp mq hm hFull,
    fun ⟨T,M,hF⟩=>face_isometric_laws_yield_onto_band mp mq hm hFull T M hF⟩

#print axioms subband_lifts_are_face
#print axioms ActualMarkedOntoBand.isometricFace
#print axioms printed_11_4_2_b_iff_face
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
