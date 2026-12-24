module
public import PrintedComparisonMutualDecoder
public import PrintedComparisonExactTypeNecessity
public import PrintedComparisonFaceFullBand
public import PrintedComparisonCumulativeEquivalence
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal NNReal Topology
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.StatisticalExperiments
universe u
variable {X W : Type u} {Y I J K : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]
variable {G : I→Measure X} {H : J→Measure W} {p : X→Y} {q : W→Y} {μ : Measure Y}

theorem invertible_positive_arrows_preserve_singular
    (A : PositiveBandArrow G H) (D : PositiveBandArrow H G)
    (right : ∀ v [IsFiniteMeasure v] (hv : CountablyGeneratedAC H v),
      @A.map (D.map v) (D.finite v hv)=v)
    (a b : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b] (ha : CountablyGeneratedAC G a)
    (hb : CountablyGeneratedAC G b)
    (left : @D.map (A.map a) (A.finite a ha)=a)
    (left' : @D.map (A.map b) (A.finite b hb)=b)
    (hs : a⟂ₘ b) : A.map a⟂ₘ A.map b := by
  let _ := A.finite a ha
  let _ := A.finite b hb
  let v := A.map a⊓A.map b
  have hle : v≤A.map a := inf_le_left
  let _ := isFiniteMeasure_of_le (A.map a) hle
  have hv : CountablyGeneratedAC H v := (A.mem a ha).mono hle
  let _ := D.finite v hv
  have B : D.map v≤a⊓b := le_inf ((arrow_positive_mono_general D hle).trans_eq left)
    ((arrow_positive_mono_general D (inf_le_right : v≤A.map b)).trans_eq left')
  have hz : D.map v=0 := le_antisymm
    (B.trans_eq (Measure.mutuallySingular_iff_disjoint.1 hs).eq_bot) bot_le
  have he : v=0 := (right v hv).symm.trans ((finiteDecoder_congr (D:=A.map) _ _ hz).trans A.zero)
  exact Measure.mutuallySingular_iff_disjoint.2 (disjoint_iff.2 he)

theorem face_isometric_laws_yield_onto_band [Nonempty I] [∀ i,IsFiniteMeasure (G i)]
    (mp : Measurable p) (mq : Measurable q) [IsFiniteMeasure μ]
    (hm : ∀ i,(G i).map p=μ) (hFull : GeneratedCompleteLiftFamily G p μ)
    (T : I→Measure W) (M : MarkedIsometricLawFamily G H p q μ T)
    (hface : finiteConvexFace (actualLiftSet H q μ) (Set.range T)) :
    Nonempty (ActualMarkedOntoBand G H p q) := by
  classical
  let _ : ∀ i,IsFiniteMeasure (T i) := fun i=>(M.1 i).1
  let i₀ : I := Classical.choice inferInstance
  have ht (i : I) := (M.1 i).2.2
  obtain ⟨D,_,_,hD,_,_,_,_⟩ := original_marked_global_decoder_section_stitch G T mp mq μ hm ht hFull
    (generatedComplete_implies_paste G mp μ hm hFull) M.2.1 M.2.2 i₀
  have hTFull := face_isometric_image_is_full_band T mp mq ht hFull M.2.2 hface hD
  have hRev : MarkedBasePasting T G q p := by
    intro E hE i j k he
    obtain ⟨l,hl⟩ := generatedComplete_implies_paste G mp μ hm hFull (p⁻¹' E) ⟨E,hE,rfl⟩ i j
    have hl' : G l=(G i).restrict (p⁻¹' E)+(G j).restrict (p⁻¹' Eᶜ) := by simpa only [preimage_compl] using hl
    clear hl
    have ex : T l=T k := (M.2.1 E hE i j l hl').trans he.symm
    exact ((hD.row k).symm.trans (finiteDecoder_congr (D:=D) _ _ ex.symm)).trans ((hD.row l).trans hl')
  have hIso (i j : I) : overlapDistance (G i) (G j)=overlapDistance (T i) (T j) := (M.2.2 i j).symm
  obtain ⟨A,_,_,hA,_,_,_,_⟩ := original_marked_global_decoder_section_stitch T G mq mp μ ht hm hTFull
    (generatedComplete_implies_paste T mq μ ht hTFull) hRev hIso i₀
  let a := hA.toPositiveArrow mq mp
  let d := hD.toPositiveArrow mp mq
  have ap : MarkedPositiveArrowDecoder T G q p a := ⟨hA.row,hA.base⟩
  have dp : MarkedPositiveArrowDecoder G T p q d := ⟨hD.row,hD.base⟩
  have le (v : Measure X) [IsFiniteMeasure v] (hv : CountablyGeneratedAC G v) :
      @d.map (a.map v) (a.finite v hv)=v :=
    mutually_markedDecoders_inverse T mp μ hm hFull dp ap v hv
  have ri (v : Measure W) [IsFiniteMeasure v] (hv : CountablyGeneratedAC T v) :
      @a.map (d.map v) (d.finite v hv)=v :=
    mutually_markedDecoders_inverse G mq μ ht hTFull ap dp v hv
  let Slots := ULift.{u+1} (Set.range T)
  let U (s : Slots) := s.down.1
  have Rs (s : Slots) : ∃ i,T i=U s := s.down.2
  have Re (i : I) : ∃ s,U s=T i := ⟨⟨⟨T i,⟨i,rfl⟩⟩⟩,rfl⟩
  have l (v : Measure W) : CountablyGeneratedAC T v→CountablyGeneratedAC U v := by
    intro h
    exact h.of_generators fun i=>let ⟨s,hs⟩ := Classical.indefiniteDescription _ (Re i);
      hs ▸ CountablyGeneratedAC.generator U s
  have rr (v : Measure W) : CountablyGeneratedAC U v→CountablyGeneratedAC T v := by
    intro h
    exact h.of_generators fun s=>let ⟨i,hi⟩ := Classical.indefiniteDescription _ (Rs s);
      hi ▸ CountablyGeneratedAC.generator T i
  let a' : PositiveBandArrow G U :=
    ⟨a.map,a.finite,fun v _ hv=>l _ (a.mem v hv),a.add,a.smul⟩
  let d' : PositiveBandArrow U G :=
    ⟨d.map,fun v _ hv=>d.finite _ (rr _ hv),fun v _ hv=>d.mem _ (rr _ hv),d.add,d.smul⟩
  refine ⟨⟨Slots,U,?_,?_,⟨a',hA.base,?_⟩,⟨d',fun v _ hv=>hD.base v (rr _ hv),?_⟩,?_,?_⟩⟩
  · intro s
    obtain ⟨i,hi⟩ := Rs s
    exact hi ▸ inferInstanceAs (IsFiniteMeasure (T i))
  · intro s
    obtain ⟨i,hi⟩ := Rs s
    exact hi ▸ (M.1 i).2.1
  · intro v w _ _ hv hw hs
    exact invertible_positive_arrows_preserve_singular a d (fun b _ hb=>ri b hb) v w hv hw
      (le v hv) (le w hw) hs
  · intro v w _ _ hv hw hs
    exact invertible_positive_arrows_preserve_singular d a (fun b _ hb=>le b hb) v w (rr _ hv) (rr _ hw)
      (ri v (rr _ hv)) (ri w (rr _ hw)) hs
  · intro v _ hv
    exact le v hv
  · intro v _ hv
    exact ri v (rr _ hv)

#print axioms invertible_positive_arrows_preserve_singular
#print axioms face_isometric_laws_yield_onto_band
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
