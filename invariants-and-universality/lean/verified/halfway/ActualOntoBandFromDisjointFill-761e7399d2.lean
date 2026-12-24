module
public import PrintedComparisonExactTypeNecessity
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal NNReal
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
universe u
variable {X W : Type u} {Y I J : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]
variable {G : I→Measure X} {H : J→Measure W} {p : X→Y} {q : W→Y}
variable [∀ i,IsFiniteMeasure (G i)] [∀ j,IsFiniteMeasure (H j)]

/-- An actual disjoint complement decomposition certifies that the range
of a marked split is a band, not merely a relatively closed subset. -/
theorem actual_onto_band_from_disjoint_fill
    (mp : Measurable p) (mq : Measurable q) (A : ActualMarkedPositiveSplit G H p q)
    (fill : ∀ y : SourcePositiveL1 H,∃ x : SourcePositiveL1 G,∃ r : Measure W,
      y.1=(A.insert x).1+r ∧ ∀ t : SourcePositiveL1 G,r.MutuallySingular (A.insert t).1) :
    Nonempty (ActualMarkedOntoBand G H p q) := by
  let K := ULift.{u+1} (SourcePositiveL1 G)
  let R (i : K) : Measure W := (A.insert i.down).1
  let _ : ∀ i,IsFiniteMeasure (R i) := fun i=>(A.insert i.down).2.1
  let into (i : K) : CountablyGeneratedAC H (R i) := (A.insert i.down).2.2
  let f := A.toMarkedBandLatticeArrow
  let g := extendMarkedConeMap A.read A.read_add A.read_smul
  have f_on (v : Measure X) [IsFiniteMeasure v] (hv : CountablyGeneratedAC G v) :
      f.arrow.map v=(A.insert ⟨v,inferInstance,hv⟩).1 :=
    extendMarkedConeMap_on A.insert A.insert_add A.insert_smul v hv
  have g_on (v : Measure W) [IsFiniteMeasure v] (hv : CountablyGeneratedAC H v) :
      g.map v=(A.read ⟨v,inferInstance,hv⟩).1 :=
    extendMarkedConeMap_on A.read A.read_add A.read_smul v hv
  let F : MarkedBandLatticeArrow G R p q :=
    ⟨⟨f.arrow.map,f.arrow.finite,fun v _ hv=>
      (f_on v hv).symm ▸ CountablyGeneratedAC.generator R (ULift.up ⟨v,inferInstance,hv⟩),
      f.arrow.add,f.arrow.smul⟩, f.mark,f.singular⟩
  have right (y : SourcePositiveL1 H) (h : CountablyGeneratedAC R y.1) :
      A.insert (A.read y)=y := by
    obtain ⟨x,r,e,sep⟩ := fill y
    have hs : r.MutuallySingular r := (h.mono (e.symm ▸ Measure.le_add_left le_rfl)).singular_of_each
      (fun i=>(sep i.down).symm)
    have z : r=0 := (Measure.MutuallySingular.self_iff r).1 hs
    rw [z,add_zero] at e
    have ey : y=A.insert x := Subtype.ext e
    rw [ey,A.read_insert x]
  have arrowRight (w : Measure W) [IsFiniteMeasure w] (hw : CountablyGeneratedAC R w) :
      let _ := g.finite w (hw.of_generators into)
      f.arrow.map (g.map w)=w := by
    let hwH := hw.of_generators into
    let _ := g.finite w hwH
    have hg := g.mem w hwH
    change f.arrow.map (g.map w)=w
    rw [f_on _ hg]
    have e := g_on w hwH
    have et : (⟨g.map w,inferInstance,hg⟩ : SourcePositiveL1 G)=A.read ⟨w,inferInstance,hwH⟩ :=
      Subtype.ext e
    rw [et,right _ hw]
  let B : MarkedBandLatticeArrow R G q p := by
    refine ⟨⟨g.map,fun v _ hv=>g.finite v (hv.of_generators into),
          fun v _ hv=>g.mem v (hv.of_generators into),g.add,g.smul⟩,?_,?_⟩
    · intro v _ hv
      rw [g_on v (hv.of_generators into)]
      exact A.read_mark ⟨v,inferInstance,hv.of_generators into⟩
    · intro a b _ _ ha hb h
      let _ := g.finite a (ha.of_generators into)
      let _ := g.finite b (hb.of_generators into)
      let r := g.map a⊓g.map b
      have hr := (g.mem a (ha.of_generators into)).mono (show r≤g.map a from inf_le_left)
      have e1 := (arrow_positive_mono_general f.arrow (show r≤g.map a from inf_le_left)).trans_eq (arrowRight a ha)
      have e2 := (arrow_positive_mono_general f.arrow (show r≤g.map b from inf_le_right)).trans_eq (arrowRight b hb)
      have hz : f.arrow.map r=0 :=
        le_antisymm ((le_inf e1 e2).trans_eq (Measure.mutuallySingular_iff_disjoint.1 h).eq_bot) bot_le
      apply Measure.mutuallySingular_iff_disjoint.2
      apply disjoint_iff.2
      exact Measure.measure_univ_eq_zero.1 ((f.mass mp mq r hr).symm.trans (by rw [hz]; simp))
  refine ⟨⟨K,R,inferInstance,into,F,B,?_,?_⟩⟩
  · intro a _ ha
    let _ := f.arrow.finite a ha
    have e : (⟨f.arrow.map a,inferInstance,f.arrow.mem a ha⟩ : SourcePositiveL1 H)=
        A.insert ⟨a,inferInstance,ha⟩ := Subtype.ext (f_on a ha)
    change g.map (f.arrow.map a)=a
    rw [g_on _ (f.arrow.mem a ha),e,A.read_insert]
  · exact arrowRight

#print axioms actual_onto_band_from_disjoint_fill
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
