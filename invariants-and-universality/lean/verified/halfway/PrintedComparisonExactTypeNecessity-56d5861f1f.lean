module
public import PrintedComparisonCumulativeEquivalence
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal NNReal ENNReal
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
universe u
variable {X W : Type u} {Y I J : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]
variable {G : I→Measure X} {H : J→Measure W} {p : X→Y} {q : W→Y}

/-- A real marked lattice isomorphism onto a generated band of the target,
given by its two positive maps. The reverse map is defined on that band
only (its total cone realization can be zero off the band). -/
structure ActualMarkedOntoBand (G : I→Measure X) (H : J→Measure W) (p : X→Y) (q : W→Y) where
  slots : Type (u+1)
  row : slots→Measure W
  finite : ∀ i,IsFiniteMeasure (row i)
  inside : ∀ i,CountablyGeneratedAC H (row i)
  forward : MarkedBandLatticeArrow G row p q
  reverse : MarkedBandLatticeArrow row G q p
  left : ∀ a [IsFiniteMeasure a] (ha : CountablyGeneratedAC G a),
    @reverse.arrow.map (forward.arrow.map a) (forward.arrow.finite a ha)=a
  right : ∀ b [IsFiniteMeasure b] (hb : CountablyGeneratedAC row b),
    @forward.arrow.map (reverse.arrow.map b) (reverse.arrow.finite b hb)=b

variable (M : ActualMarkedOntoBand G H p q) (mp : Measurable p) (mq : Measurable q)
variable {μ : Measure Y}

def ActualMarkedOntoBand.asTargetArrow : MarkedBandLatticeArrow G H p q where
  arrow := ⟨M.forward.arrow.map,M.forward.arrow.finite,fun a _ ha=>(M.forward.arrow.mem a ha).of_generators M.inside,
    M.forward.arrow.add,M.forward.arrow.smul⟩
  mark := M.forward.mark
  singular := M.forward.singular

include mp mq in
theorem ActualMarkedOntoBand.projected_type_eq (a : Measure X) (ξ : Measure W)
    [IsFiniteMeasure a] [IsFiniteMeasure ξ] (ha : CountablyGeneratedAC G a) {σ τ : Cardinal.{u}}
    (sa : RelativelyHomogeneous a (OriginalObservableSpace p) univ σ)
    (st : RelativelyHomogeneous ξ (OriginalObservableSpace q) univ τ)
    (C : Set W) (mC : MeasurableSet C) (ac : (M.forward.arrow.map a).restrict C≪ξ)
    (hp : (M.forward.arrow.map a).restrict C≠0) : σ=τ := by
  apply le_antisymm (M.forward.projected_relative_type_le mp mq a ξ ha sa st C mC ac hp)
  let b := M.forward.arrow.map a
  let β := b.restrict C
  let _ : IsFiniteMeasure b := M.forward.arrow.finite a ha
  let _ : IsFiniteMeasure β := inferInstanceAs (IsFiniteMeasure (b.restrict C))
  have hm := M.forward.arrow.mem a ha
  have hb := hm.mono (show β≤b from Measure.restrict_le_self)
  let c := M.reverse.arrow.map β
  let _ : IsFiniteMeasure c := M.reverse.arrow.finite β hb
  have hle : c≤a :=
    (arrow_positive_mono_general M.reverse.arrow (show β≤b from Measure.restrict_le_self)).trans_eq
      (M.left a ha)
  have h0 : c≠0 := by
    intro hz
    apply hp
    exact Measure.measure_univ_eq_zero.1 ((M.reverse.mass mq mp β hb).symm.trans
      (show c univ=0 by rw [hz]; simp))
  have sC := homogeneous_ac_same_relative_type a c (OriginalObservableSpace p) sa h0 hle.absolutelyContinuous
  have tC := homogeneous_ac_same_relative_type ξ β (OriginalObservableSpace q) st hp ac
  have e : (M.reverse.arrow.map β).restrict univ=c := Measure.restrict_univ
  exact M.reverse.projected_relative_type_le mq mp β c hb tC sC univ MeasurableSet.univ
    (e.symm ▸ Measure.AbsolutelyContinuous.refl _) (e.symm ▸ h0)

include mp mq in
theorem ActualMarkedOntoBand.homogeneous_maps_to_equal_types
    (R : OriginalFibreBank q mq μ)
    (hR : ∀ w : Measure W,IsFiniteMeasure w→(CountablyGeneratedAC H w↔CountablyGeneratedAC R.row w))
    (a : Measure X) [IsFiniteMeasure a] (ha : CountablyGeneratedAC G a)
    {σ : Cardinal.{u}} (hs : RelativelyHomogeneous a (OriginalObservableSpace p) univ σ) :
    CountablyGeneratedAC (fun j : {j : R.slots // R.type j=σ}=>R.row j.1) (M.forward.arrow.map a) := by
  let b := M.forward.arrow.map a
  let _ : IsFiniteMeasure b := M.forward.arrow.finite a ha
  let _ : ∀ j,IsFiniteMeasure (R.row j) := R.finite
  have hb := (hR b (M.forward.arrow.finite a ha)).1 (M.asTargetArrow.arrow.mem a ha)
  have sep (j : R.slots) (h : R.type j≠σ) : b.MutuallySingular (R.row j) := by
    let V (_ : Unit) := R.row j
    let P := finiteBandPart V b
    have h0 : P=0 := by
      by_contra ne
      have ac : P≪R.row j := by
        obtain ⟨A,_,hP⟩ := finiteBandPart_mem V b
        exact hP.trans (Measure.absolutelyContinuous_sum_left fun _=>Measure.AbsolutelyContinuous.refl _)
      exact h (M.projected_type_eq mp mq a (R.row j) ha hs (R.homogeneous j)
        (bandCarrier V b) (bandCarrier_measurable V b) ac ne).symm
    have e := finiteBandPart_add_rest V b
    change P+finiteBandRest V b=b at e
    rw [h0,zero_add] at e
    exact e ▸ finiteBandRest_singular V b ()
  let V (j : {j : R.slots // R.type j=σ}) := R.row j.1
  let _ : ∀ j,IsFiniteMeasure (V j) := fun j=>R.finite j.1
  let r := finiteBandRest V b
  have hrr : r.MutuallySingular r := by
    apply ((hb.mono (finiteBandRest_le V b)).singular_of_each)
    intro j
    by_cases hj : R.type j=σ
    · exact (finiteBandRest_singular V b ⟨j,hj⟩).symm
    · exact ((sep j hj).mono (finiteBandRest_le V b) le_rfl).symm
  have zr := (Measure.MutuallySingular.self_iff r).1 hrr
  have eq := finiteBandPart_add_rest V b
  change finiteBandPart V b+r=b at eq
  rw [zr,add_zero] at eq
  change CountablyGeneratedAC V b
  rw [← eq]
  exact finiteBandPart_mem V b

include M mp mq in
theorem printed_11_4_2_b_necessity [IsFiniteMeasure μ] [Nonempty J] (hH : ∀ j,(H j).map q=μ)
    (bG bH : Cardinal.{u}→Y→Cardinal.{u})
    (hbG : PrintedExactTypeFields p G μ bG) (hbH : PrintedExactTypeFields q H μ bH)
    (κ : Cardinal.{u}) : ∀ᵐ x∂μ,bG κ x≤bH κ x := by
  obtain ⟨R,hR⟩ := actual_original_fibre_bank q mq μ H hH
  let U (i : IntrinsicGeneratedTypeFamily p G (fun a=>a=κ)) := i.1
  let E (j : IntrinsicGeneratedTypeFamily q H (fun a=>a=κ)) := j.1
  let _ : ∀ i,IsFiniteMeasure (U i) := fun i=>i.2.1
  have uG (i : IntrinsicGeneratedTypeFamily p G (fun a=>a=κ)) : CountablyGeneratedAC G (U i) :=
    i.2.2.1
  have all (i : IntrinsicGeneratedTypeFamily p G (fun a=>a=κ)) :
      CountablyGeneratedAC E (M.forward.arrow.map (U i)) := by
    obtain ⟨σ,rfl,hs⟩ := i.2.2.2
    exact (intrinsicTypeBand_eq_selected_original_bank H R hR (fun a=>a=σ) _).mp
      (M.homogeneous_maps_to_equal_types mp mq R hR (U i) (uG i) hs)
  apply actual_printed_fields_order_of_rows (hbG κ) (hbH κ)
  intro A _ k
  rintro ⟨K,w,ww,hw,d⟩
  let _ : ∀ i,IsFiniteMeasure (w i) := fun i=>(hw i).1
  have wt (i : K) := (hw i).2.1
  have wg (i : K) := (wt i).of_generators uG
  exact ⟨K,fun i=>M.forward.arrow.map (w i),ww,fun i=>⟨M.forward.arrow.finite _ (wg i),
    (M.forward.maps_generating_control mp mq U uG _ (wt i)).of_generators all,
    (M.forward.mark (w i) (wg i)).trans (hw i).2.2⟩,
    fun i j hij=>M.forward.singular _ _ (wg i) (wg j) (d hij)⟩

#print axioms printed_11_4_2_b_necessity
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
