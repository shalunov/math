module
public import ProjectedMarkedEventLedger
public import PrincipalEventTypeTransport
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal MeasureTheory
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
universe u
variable {X W : Type u} {Y I J : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]
variable {G : I→Measure X} {H : J→Measure W} {p : X→Y} {q : W→Y}

theorem homogeneous_ac_same_relative_type {X' : Type u} [mX' : MeasurableSpace X']
    (α θ : Measure X') [IsFiniteMeasure α] [IsFiniteMeasure θ]
    (base : MeasurableSpace X') {κ : Cardinal.{u}}
    (hα : RelativelyHomogeneous (large:=mX') α base univ κ) (hθ : θ≠0) (ac : θ≪α) :
    RelativelyHomogeneous (large:=mX') θ base univ κ := by
  let _ : MeasurableSpace X' := mX'
  obtain ⟨A,mA,a,b⟩ := measure_equivalent_to_density_support α θ ac
  have hpos : α A≠0 := by
    intro he
    have z : α.restrict A=0 := Measure.restrict_eq_zero.2 he
    exact hθ (Measure.measure_univ_eq_zero.1 (a (by rw [z]; simp)))
  have h : RelativelyHomogeneous (large:=mX') α base A κ :=
    ⟨mA,hpos,fun D _ mD eD=>hα.2.2 D (subset_univ _) mD eD⟩
  exact h.restrict.equivalent b a

variable (M : MarkedBandLatticeArrow G H p q) (mp : Measurable p) (mq : Measurable q)
include mp mq in
theorem MarkedBandLatticeArrow.projected_relative_type_le (α : Measure X) (ξ : Measure W)
    [IsFiniteMeasure α] [IsFiniteMeasure ξ] (hG : CountablyGeneratedAC G α)
    {σ τ : Cardinal.{u}}
    (hα : RelativelyHomogeneous α (OriginalObservableSpace p) univ σ)
    (hξ : RelativelyHomogeneous ξ (OriginalObservableSpace q) univ τ)
    (C : Set W) (mC : MeasurableSet C)
    (ac : (M.arrow.map α).restrict C≪ξ) (pos : (M.arrow.map α).restrict C≠0) :
    σ≤τ := by
  let β := (M.arrow.map α).restrict C
  let _ : IsFiniteMeasure (M.arrow.map α) := M.arrow.finite _ hG
  let _ : IsFiniteMeasure β := inferInstanceAs (IsFiniteMeasure ((M.arrow.map α).restrict C))
  let R := M.principalLedger mp mq α hG C mC
  have h0 : R.sourceLaw≠0 := by
    intro hz
    apply pos
    apply Measure.measure_univ_eq_zero.1
    have e := R.sourceLaw_event univ MeasurableSet.univ
    rw [hz,R.top] at e
    exact e.symm.trans (by simp)
  let _ : IsFiniteMeasure R.sourceLaw := isFiniteMeasure_of_le _ R.sourceLaw_le
  have sHom := homogeneous_ac_same_relative_type α R.sourceLaw (OriginalObservableSpace p) hα h0
    R.sourceLaw_le.absolutelyContinuous
  have tHom := homogeneous_ac_same_relative_type ξ β (OriginalObservableSpace q) hξ pos ac
  have hw : OriginalObservableSpace q≤R.intermediate := by
    intro B hB
    obtain ⟨U,mU,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
    exact ⟨mq mU,p⁻¹' U,mp mU,M.ledger_base_cut mp mq α hG C mC U mU⟩
  have back : ∀ B : Set W,@MeasurableSet W (OriginalObservableSpace q) B→
      ∃ A : Set X,@MeasurableSet X (OriginalObservableSpace p) A ∧ R.out A=β.restrict B := by
    intro B hB
    obtain ⟨U,mU,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
    exact ⟨p⁻¹' U,MeasurableSpace.measurableSet_comap.mpr ⟨U,mU,rfl⟩,
      M.ledger_base_cut mp mq α hG C mC U mU⟩
  have sType := sHom.2.2 univ subset_rfl MeasurableSet.univ sHom.2.1
  have tType := tHom.2.2 univ subset_rfl MeasurableSet.univ tHom.2.1
  exact sType ▸ R.source_relative_type_bound (actualBase_le p mp) hw back τ
    (homogeneous_type_zero_or_infinite hξ) tType.le

#print axioms MarkedBandLatticeArrow.projected_relative_type_le
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
