module
public import PrincipalEventLedger
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal MeasureTheory
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
universe u
variable {X W : Type u} {Y I J : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Y]
variable {G : I→Measure X} {H : J→Measure W} {p : X→Y} {q : W→Y}

structure MarkedBandLatticeArrow (G : I→Measure X) (H : J→Measure W) (p : X→Y) (q : W→Y) where
  arrow : PositiveBandArrow G H
  mark : ∀ (μ : Measure X) [IsFiniteMeasure μ],CountablyGeneratedAC G μ→
    (arrow.map μ).map q=μ.map p
  singular : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    CountablyGeneratedAC G μ→CountablyGeneratedAC G ν→μ.MutuallySingular ν→
    (arrow.map μ).MutuallySingular (arrow.map ν)

variable (M : MarkedBandLatticeArrow G H p q) (mp : Measurable p) (mq : Measurable q)

include mp mq in
theorem MarkedBandLatticeArrow.mass (μ : Measure X) [IsFiniteMeasure μ] (hμ : CountablyGeneratedAC G μ) :
    M.arrow.map μ univ=μ univ := by
  simpa only [Measure.map_apply mp MeasurableSet.univ,Measure.map_apply mq MeasurableSet.univ,preimage_univ]
    using congrArg (fun e : Measure Y=>e univ) (M.mark μ hμ)

theorem arrow_positive_mono_general (D : PositiveBandArrow G H)
    {a b : Measure X} [IsFiniteMeasure a] [IsFiniteMeasure b] (h : a≤b) :
    D.map a≤D.map b := by
  have e := D.add (b-a) a
  have hh := finiteDecoder_congr (D:=D.map) _ _ (Measure.sub_add_cancel_of_le h)
  exact (Measure.le_add_left le_rfl).trans_eq (e.symm.trans hh)

theorem arrow_map_finset_sum_general (D : PositiveBandArrow G H) {K : Type*}
    (u : K→Measure X) [∀ i,IsFiniteMeasure (u i)] (s : Finset K) :
    let _ := finiteMeasure_finsetSum u s
    D.map (∑ i∈s,u i)=∑ i∈s,D.map (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let _ := finiteMeasure_finsetSum u ∅
    change D.map (∑ i∈(∅ : Finset K),u i)=∑ i∈(∅ : Finset K),D.map (u i)
    rw [finiteDecoder_congr (D:=D.map) _ _ Finset.sum_empty,D.zero,Finset.sum_empty]
  | @insert i s hi ih =>
    let _ := finiteMeasure_finsetSum u s
    let _ := finiteMeasure_finsetSum u (insert i s)
    change D.map (∑ j∈insert i s,u j)=∑ j∈insert i s,D.map (u j)
    rw [finiteDecoder_congr (D:=D.map) _ _ (Finset.sum_insert hi),D.add,ih,Finset.sum_insert hi]

include mp mq in
theorem MarkedBandLatticeArrow.map_sum {K : Type*} (u : K→Measure X) [∀ i,IsFiniteMeasure (u i)]
    [IsFiniteMeasure (Measure.sum u)] (hu : CountablyGeneratedAC G (Measure.sum u)) :
    M.arrow.map (Measure.sum u)=Measure.sum (fun i=>M.arrow.map (u i)) := by
  have hl : Measure.sum (fun i=>M.arrow.map (u i))≤M.arrow.map (Measure.sum u) := by
    apply Measure.le_iff.mpr
    intro A mA
    rw [Measure.sum_apply _ mA,ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro K
    have hK : (∑ i∈K,u i)≤Measure.sum u := by
      refine Measure.le_iff.2 fun V mV=>?_
      rw [Measure.finsetSum_apply,Measure.sum_apply _ mV,ENNReal.tsum_eq_iSup_sum]
      exact le_iSup (fun K=>∑ i∈K,u i V) K
    have h := arrow_positive_mono_general M.arrow hK
    rw [arrow_map_finset_sum_general M.arrow] at h
    have hh := h A
    rwa [Measure.finsetSum_apply] at hh
  let _ := M.arrow.finite _ hu
  let _ := isFiniteMeasure_of_le _ hl
  symm
  apply Measure.eq_of_le_of_measure_univ_eq hl
  rw [M.mass mp mq _ hu,Measure.sum_apply _ MeasurableSet.univ,Measure.sum_apply _ MeasurableSet.univ]
  exact tsum_congr (fun i=>M.mass mp mq _ (hu.mono (Measure.le_sum u i)))

include mp mq in
theorem MarkedBandLatticeArrow.base_cut (μ : Measure X) [IsFiniteMeasure μ]
    (hμ : CountablyGeneratedAC G μ) {A : Set Y} (mA : MeasurableSet A) :
    M.arrow.map (μ.restrict (p⁻¹' A))=(M.arrow.map μ).restrict (q⁻¹' A) := by
  let ν := μ.restrict (p⁻¹' A)
  let η := μ.restrict (p⁻¹' Aᶜ)
  have hν := hμ.mono (show ν≤μ from Measure.restrict_le_self)
  have hη := hμ.mono (show η≤μ from Measure.restrict_le_self)
  have hv : (M.arrow.map ν).map q=(μ.map p).restrict A := by
    rw [M.mark ν hν,← Measure.restrict_map mp mA]
  have he : (M.arrow.map η).map q=(μ.map p).restrict Aᶜ := by
    rw [M.mark η hη,← Measure.restrict_map mp mA.compl]
  have hν0 : (M.arrow.map ν) (q⁻¹' A)ᶜ=0 := by
    rw [← preimage_compl,← Measure.map_apply mq mA.compl,hv,
      Measure.restrict_apply mA.compl,compl_inter_self,measure_empty]
  have hη0 : (M.arrow.map η) (q⁻¹' A)=0 := by
    rw [← Measure.map_apply mq mA,he,Measure.restrict_apply mA,inter_compl_self,measure_empty]
  have hs : ν+η=μ := by
    unfold ν η
    rw [preimage_compl,Measure.restrict_add_restrict_compl (mp mA)]
  have heq := (M.arrow.add ν η).symm.trans (finiteDecoder_congr (D:=M.arrow.map) _ _ hs)
  rw [← heq,Measure.restrict_add,Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hν0),
    Measure.restrict_eq_zero.2 hη0,add_zero]

theorem carrier_partition_of_singular {ν η : Measure W} (h : ν.MutuallySingular η) :
    ∃ B : Set W,MeasurableSet B ∧ ν=(ν+η).restrict B := by
  refine ⟨h.nullSetᶜ,h.measurableSet_nullSet.compl,?_⟩
  rw [Measure.restrict_add,h.restrict_compl_nullSet',h.restrict_compl_nullSet,add_zero]

include mp mq in
def MarkedBandLatticeArrow.principalLedger (α : Measure X) [IsFiniteMeasure α]
    (hα : CountablyGeneratedAC G α) (C : Set W) (mC : MeasurableSet C) :
    PrincipalEventLedger α ((M.arrow.map α).restrict C) where
  out E := (M.arrow.map (α.restrict E)).restrict C
  empty := by
    rw [finiteDecoder_congr (D:=M.arrow.map) _ _ (Measure.restrict_empty (μ:=α)),
      M.arrow.zero]
    simp
  top := congrArg (fun v : Measure W=>v.restrict C)
    (finiteDecoder_congr (D:=M.arrow.map) _ _ (Measure.restrict_univ (μ:=α)))
  le_mass E mE := by
    exact (Measure.restrict_le_self (μ:=M.arrow.map (α.restrict E)) (s:=C) univ).trans_eq
      ((M.mass mp mq _ (hα.mono Measure.restrict_le_self)).trans (Measure.restrict_apply_univ E))
  add E F mE mF h := by
    rw [finiteDecoder_congr (D:=M.arrow.map) _ _ (Measure.restrict_union (μ:=α) h mF),
      M.arrow.add,Measure.restrict_add]
  union E mE h := by
    have e : α.restrict (⋃ n,E n)=Measure.sum (fun n=>α.restrict (E n)) :=
      Measure.restrict_iUnion h mE
    let _ : IsFiniteMeasure (Measure.sum (fun n=>α.restrict (E n))) :=
      e ▸ (inferInstance : IsFiniteMeasure (α.restrict (⋃ n,E n)))
    have g : CountablyGeneratedAC G (Measure.sum (fun n=>α.restrict (E n))) :=
      e ▸ hα.mono Measure.restrict_le_self
    rw [finiteDecoder_congr (D:=M.arrow.map) _ _ e,M.map_sum mp mq _ g,Measure.restrict_sum _ mC]
  carried E mE := by
    have ha := hα.mono (Measure.restrict_le_self (μ:=α) (s:=E))
    have hb := hα.mono (Measure.restrict_le_self (μ:=α) (s:=Eᶜ))
    have hsep : (α.restrict E).MutuallySingular (α.restrict Eᶜ) := by
      refine ⟨Eᶜ,mE.compl,?_,?_⟩
      · rw [Measure.restrict_apply mE.compl,compl_inter_self,measure_empty]
      · rw [compl_compl,Measure.restrict_apply mE,inter_compl_self,measure_empty]
    have sep := (M.singular _ _ ha hb hsep).mono
      (Measure.restrict_le_self (s:=C)) (Measure.restrict_le_self (s:=C))
    have eq : (M.arrow.map (α.restrict E)).restrict C+
         (M.arrow.map (α.restrict Eᶜ)).restrict C=(M.arrow.map α).restrict C := by
      rw [← Measure.restrict_add,← M.arrow.add,
        finiteDecoder_congr (D:=M.arrow.map) _ _ (Measure.restrict_add_restrict_compl mE)]
    obtain ⟨B,mB,he⟩ := carrier_partition_of_singular sep
    exact ⟨B,mB,he.trans (congrArg (fun u : Measure W=>u.restrict B) eq)⟩

include mp mq in
theorem MarkedBandLatticeArrow.ledger_base_cut (α : Measure X) [IsFiniteMeasure α]
    (hα : CountablyGeneratedAC G α) (C : Set W) (mC : MeasurableSet C) (U : Set Y)
    (mU : MeasurableSet U) :
    (M.principalLedger mp mq α hα C mC).out (p⁻¹' U)=((M.arrow.map α).restrict C).restrict (q⁻¹' U) := by
  change (M.arrow.map (α.restrict (p⁻¹' U))).restrict C=_
  rw [M.base_cut mp mq α hα mU,Measure.restrict_restrict mC,
    Measure.restrict_restrict (mq mU),inter_comm]

#print axioms MarkedBandLatticeArrow.principalLedger
#print axioms MarkedBandLatticeArrow.ledger_base_cut
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
