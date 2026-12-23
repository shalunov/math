
module
public import ObservationWeightedRecovery
import all ObservationWeightedRecovery
public import AdditionalMomentConstraints
import all AdditionalMomentConstraints
public import PurificationSequences
import all PurificationGeometry
import all PurificationSequences
public section
open MeasureTheory Set Filter Function Topology
open InvariantsAndUniversality.MeasureExtensions InvariantsAndUniversality.StatisticalExperiments
open scoped ENNReal NNReal BigOperators Topology
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 650000

section PrincipalAssembly
variable {S V Y : Type*} [MeasurableSpace S] [MeasurableSpace V]
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)] {q : S→V}
variable (hq : Measurable q) (K : MaximalObservationControllers P q)

theorem generated_arbitrary_sum_of_countable_support {a : K.probes→Measure S}
    (ha : ∀ i,CountablyGeneratedAC P (a i)) (hc : {i | a i≠0}.Countable) :
    CountablyGeneratedAC P (Measure.sum a) := by
  let D := {i | a i≠0}
  letI : Countable D := hc.to_subtype
  have hz (i : ↥(Dᶜ : Set K.probes)) : a i=0 := not_not.mp i.2
  rw [← Measure.sum_add_sum_compl D a,show (fun i : ↥(Dᶜ : Set K.probes) => a i.1)=(fun _ => 0) from funext hz,
    Measure.sum_zero,add_zero]
  exact CountablyGeneratedAC.sum fun i : D => ha i

variable (c : ∀ i : K.probes, ObservationFibre P (q:=q) i.1.1)

def principalSelectedPart (ν : Measure V) (i : K.probes) : Measure S :=
  (observationFibreLaw P i.1.1 (c i)).withDensity ((ν.rnDeriv i.1.1)∘q)

include hq in
theorem principalSelectedPart_map (ν : Measure V) (i : K.probes) :
    (principalSelectedPart K c ν i).map q=K.component ν i := by
  unfold principalSelectedPart MaximalObservationControllers.component
  have hm : (observationFibreLaw P i.1.1 (c i)).map q=i.1.1 := (c i).2.2
  rw [density_map_comp hq _ (Measure.measurable_rnDeriv _ _),hm]

def principalSelectedLaw (ν : Measure V) : Measure S := Measure.sum (principalSelectedPart K c ν)

include hq in
theorem principalSelectedLaw_map (ν : Measure V) [IsFiniteMeasure ν] (hν : PositiveObservationImage P q ν) :
    (principalSelectedLaw K c ν).map q=ν := by
  unfold principalSelectedLaw
  rw [Measure.map_sum hq.aemeasurable,show (fun i => (principalSelectedPart K c ν i).map q)=K.component ν
    from funext (principalSelectedPart_map hq K c ν),K.component_sum_eq hq ν hν]

include hq in
theorem principalSelectedLaw_generated (ν : Measure V) [IsFiniteMeasure ν] :
    CountablyGeneratedAC P (principalSelectedLaw K c ν) := by
  unfold principalSelectedLaw
  apply generated_arbitrary_sum_of_countable_support K
  · intro i
    exact countablyGeneratedAC_of_absCont (c i).2.1 (withDensity_absolutelyContinuous _ _)
  · apply (K.nonzero_components_countable ν).mono
    intro i hi h
    apply hi
    apply Measure.measure_univ_eq_zero.mp
    have h' := congrArg (fun a : Measure V => a univ) (principalSelectedPart_map hq K c ν i)
    rw [h,Measure.map_apply hq MeasurableSet.univ,preimage_univ] at h'
    exact h'

include hq in
theorem principalSelectedLaw_add (ν ξ : Measure V) [IsFiniteMeasure ν] [IsFiniteMeasure ξ] :
    principalSelectedLaw K c (ν+ξ)=principalSelectedLaw K c ν+principalSelectedLaw K c ξ := by
  have he (i : K.probes) :
      principalSelectedPart K c (ν+ξ) i=principalSelectedPart K c ν i+principalSelectedPart K c ξ i := by
    unfold principalSelectedPart
    letI : IsFiniteMeasure i.1.1 := i.1.2
    have hm : (observationFibreLaw P i.1.1 (c i)).map q=i.1.1 := (c i).2.2
    have h₀ : (ν+ξ).rnDeriv i.1.1 =ᵐ[(observationFibreLaw P i.1.1 (c i)).map q]
        ν.rnDeriv i.1.1+ξ.rnDeriv i.1.1 := by rw [hm]; exact Measure.rnDeriv_add ν ξ i.1.1
    have h := ae_of_ae_map hq.aemeasurable h₀
    refine (withDensity_congr_ae (show ((ν+ξ).rnDeriv i.1.1 ∘ q) =ᵐ[observationFibreLaw P i.1.1 (c i)]
      (ν.rnDeriv i.1.1 ∘ q)+(ξ.rnDeriv i.1.1 ∘ q) from h)).trans ?_
    exact withDensity_add_left ((Measure.measurable_rnDeriv _ _).comp hq) _
  ext1 E hE
  rw [Measure.add_apply]
  simp_rw [principalSelectedLaw,Measure.sum_apply _ hE,he,Measure.add_apply,ENNReal.tsum_add]

include hq in
theorem principalSelectedLaw_smul (a : ℝ≥0) (ν : Measure V) [IsFiniteMeasure ν] :
    principalSelectedLaw K c (a•ν)=a•principalSelectedLaw K c ν := by
  have he (i : K.probes) :
      principalSelectedPart K c (a•ν) i=a•principalSelectedPart K c ν i := by
    unfold principalSelectedPart
    letI : IsFiniteMeasure i.1.1 := i.1.2
    have hm : (observationFibreLaw P i.1.1 (c i)).map q=i.1.1 := (c i).2.2
    have h₀ : (a•ν).rnDeriv i.1.1 =ᵐ[(observationFibreLaw P i.1.1 (c i)).map q]
        a•ν.rnDeriv i.1.1 := by rw [hm]; exact Measure.rnDeriv_smul_left ν i.1.1 a
    have h := ae_of_ae_map hq.aemeasurable h₀
    refine (withDensity_congr_ae (show ((a•ν).rnDeriv i.1.1 ∘ q) =ᵐ[observationFibreLaw P i.1.1 (c i)]
      (a:ℝ≥0∞)•(ν.rnDeriv i.1.1 ∘ q) from h)).trans ?_
    exact withDensity_smul (↑a) ((Measure.measurable_rnDeriv _ _).comp hq)
  ext1 E hE
  rw [Measure.smul_apply]
  simp_rw [principalSelectedLaw,Measure.sum_apply _ hE,he,Measure.smul_apply]
  exact ENNReal.tsum_mul_left

include hq in
def principalRecoveryArrow :
    PositiveBandArrow (observationBandGenerators P q) P where
  map ν := principalSelectedLaw K c ν
  finite ν _ hν := measure_solidHull_finite hq
    (principalSelectedLaw_map hq K c ν ((positiveObservationImage_iff_generated P q hq ν).mpr hν)).le
  mem ν _ _ := principalSelectedLaw_generated hq K c ν
  add := principalSelectedLaw_add hq K c
  smul := principalSelectedLaw_smul hq K c

include hq in
theorem principalRecoveryArrow_rightInverse (ν : Measure V) [IsFiniteMeasure ν]
    (hν : CountablyGeneratedAC (observationBandGenerators P q) ν) :
    ((principalRecoveryArrow hq K c).map ν).map q=ν :=
  principalSelectedLaw_map hq K c ν ((positiveObservationImage_iff_generated P q hq ν).mpr hν)

#print axioms principalRecoveryArrow_rightInverse
end PrincipalAssembly

section ObservationSplit
variable {S V Y : Type*} [MeasurableSpace S] [MeasurableSpace V]
variable {P : Y→Measure S} {q : S→V} (hq : Measurable q) (K : MaximalObservationControllers P q)
variable (ν : Measure V) [IsFiniteMeasure ν]

theorem observation_component_is_restriction (i : K.probes) :
    ∃ C : Set V, MeasurableSet C ∧ ν.restrict C=K.component ν i := by
  letI : IsFiniteMeasure i.1.1 := i.1.2
  let h := Measure.mutuallySingular_singularPart ν i.1.1
  let C := h.nullSet
  have hC := h.measurableSet_nullSet
  have hS : (ν.singularPart i.1.1).restrict C=0 := h.restrict_nullSet
  have hO : (K.component ν i) Cᶜ=0 :=
    (withDensity_absolutelyContinuous _ _) h.measure_compl_nullSet
  have he : (K.component ν i).restrict C=K.component ν i :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hO)
  refine ⟨C,hC,?_⟩
  conv_lhs => rw [← Measure.rnDeriv_add_singularPart ν i.1.1,Measure.restrict_add]
  change (K.component ν i).restrict C+(ν.singularPart i.1.1).restrict C=_
  rw [he,hS,add_zero]

noncomputable def observationComponentCarrier (i : K.probes) : Set V :=
  (observation_component_is_restriction K ν i).choose

theorem observationComponentCarrier_measurable (i : K.probes) :
    MeasurableSet (observationComponentCarrier K ν i) :=
  (observation_component_is_restriction K ν i).choose_spec.1

theorem observationComponentCarrier_spec (i : K.probes) :
    ν.restrict (observationComponentCarrier K ν i)=K.component ν i :=
  (observation_component_is_restriction K ν i).choose_spec.2

def observation_split (a : Measure S) (i : K.probes) : Measure S :=
  a.restrict (q⁻¹' observationComponentCarrier K ν i)

include hq in
theorem observation_split_map (a : Measure S) (ha : a.map q=ν) (i : K.probes) :
    (observation_split K ν a i).map q=K.component ν i := by
  rw [observation_split,← Measure.restrict_map hq (observationComponentCarrier_measurable K ν i),ha,
    observationComponentCarrier_spec]

include hq in
theorem observation_split_of_paste (νs : K.probes → Measure S)
    (hM : ∀ i,(νs i).map q=K.component ν i) (i : K.probes) :
    observation_split K ν (Measure.sum νs) i=νs i := by
  classical
  let C := observationComponentCarrier K ν i
  have hC := observationComponentCarrier_measurable K ν i
  have he : νs i (q⁻¹' C)ᶜ=0 := by
    rw [← preimage_compl,← Measure.map_apply hq hC.compl,hM,← observationComponentCarrier_spec K ν i,
      Measure.restrict_apply hC.compl,compl_inter_self,measure_empty]
  have hz (j : K.probes) (hj : j≠i) : νs j (q⁻¹' C)=0 := by
    rw [← Measure.map_apply hq hC,hM]
    have h := (K.component_singular ν hj)
    have hR : (K.component ν j).restrict C≤K.component ν i :=
      (Measure.restrict_mono_measure (K.component_le ν j) _).trans_eq (observationComponentCarrier_spec K ν i)
    have hZ : (K.component ν j).restrict C=0 := by
      apply bot_unique
      refine (le_inf (Measure.restrict_le_self) hR).trans_eq ?_
      exact disjoint_iff.mp (Measure.mutuallySingular_iff_disjoint.mp h)
    have hZ' := Measure.restrict_eq_zero.mp hZ
    exact hZ'
  rw [observation_split,Measure.restrict_sum _ (hq hC)]
  ext1 E hE
  rw [Measure.sum_apply _ hE,tsum_eq_single i]
  · exact congrArg (fun m : Measure S => m E) (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr he))
  · intro j hji
    rw [Measure.restrict_eq_zero.mpr (hz j hji)]
    rfl

set_option linter.deprecated false in
include hq in
theorem observation_split_reassemble (hν : PositiveObservationImage P q ν)
    (a : Measure S) [IsFiniteMeasure a] (ha : a.map q≤ν) :
    Measure.sum (observation_split K ν a)=a := by
  classical
  let D := {i | K.component ν i≠0}
  letI : Countable D := (K.nonzero_components_countable ν).to_subtype
  have hR (i : ↥(Dᶜ : Set K.probes)) : observation_split K ν a i.1=0 := by
    apply Measure.restrict_eq_zero.mpr
    rw [← Measure.map_apply hq (observationComponentCarrier_measurable K ν i.1)]
    exact nonpos_iff_eq_zero.mp ((ha _).trans_eq
      (Measure.restrict_eq_zero.mp ((observationComponentCarrier_spec K ν i.1).trans (not_not.mp i.2))))
  let f (i : D) : V→ℝ≥0∞ := (observationComponentCarrier K ν i.1).indicator 1
  have hfm (i : D) : Measurable (f i) :=
    measurable_const.indicator (observationComponentCarrier_measurable K ν i.1)
  have hS : ν.withDensity (∑' i, f i)=ν.withDensity 1 := by
    rw [withDensity_tsum hfm,withDensity_one]
    have he (i : D) : ν.withDensity (f i)=K.component ν i.1 := by
      dsimp only [f]
      rw [withDensity_indicator (observationComponentCarrier_measurable K ν i.1),
        ← restrict_withDensity (observationComponentCarrier_measurable K ν i.1),withDensity_one,
        observationComponentCarrier_spec]
    simp_rw [he]
    have hZ : Measure.sum (fun j : ↥(Dᶜ : Set K.probes) => K.component ν j.1)=0 := by
      rw [show (fun j : ↥(Dᶜ : Set K.probes) => K.component ν j.1)=(fun _ => 0)
        from funext (fun j => not_not.mp j.2),Measure.sum_zero]
    exact ((add_zero _).symm.trans (hZ ▸ Measure.sum_add_sum_compl D (K.component ν))).trans
      (K.component_sum_eq hq ν hν)
  have hFM : Measurable (∑' i, f i) := by
    convert Measurable.ennreal_tsum hfm using 1
    exact funext fun _ => Pi.tsum_apply (Pi.summable.mpr fun _ => ENNReal.summable)
  have hEa := (withDensity_eq_iff_of_sigmaFinite hFM.aemeasurable measurable_const.aemeasurable).mp hS
  have hA := ae_of_ae_map hq.aemeasurable ((Measure.absolutelyContinuous_of_le ha).ae_le hEa)
  rw [← Measure.sum_add_sum_compl D,show (fun i : ↥(Dᶜ : Set K.probes) => observation_split K ν a i.1)=(fun _ => 0)
    from funext hR,Measure.sum_zero,add_zero]
  let g (i : D) : S→ℝ≥0∞ := f i∘q
  have hG (i : D) : a.withDensity (g i)=observation_split K ν a i.1 := by
    have hh := hq (observationComponentCarrier_measurable K ν i.1)
    change a.withDensity ((q⁻¹' observationComponentCarrier K ν i.1).indicator 1)=_
    rw [withDensity_indicator hh,← restrict_withDensity hh,withDensity_one,observation_split]
  rw [show (fun i : D => observation_split K ν a i.1)=(fun i : D => a.withDensity (g i))
    from funext (fun i => (hG i).symm),← withDensity_tsum (fun i => (hfm i).comp hq)]
  have h' : (∑' i,g i) =ᵐ[a] (1:S→ℝ≥0∞) := hA.mono fun x hx => by
    calc
      (∑' i, g i) x = ∑' i, g i x := Pi.tsum_apply (Pi.summable.mpr fun _ => ENNReal.summable)
      _ = ∑' i, f i (q x) := rfl
      _ = (∑' i,f i) (q x) := (Pi.tsum_apply (Pi.summable.mpr fun _ => ENNReal.summable)).symm
      _ = 1 := hx
  exact (withDensity_congr_ae h').trans withDensity_one

include hq in
theorem observation_split_meet (hν : PositiveObservationImage P q ν) (a b : Measure S)
    [IsFiniteMeasure a] [IsFiniteMeasure b] (ha : a.map q≤ν) :
    a⊓b=Measure.sum (fun i => observation_split K ν a i⊓observation_split K ν b i) := by
  rw [← observation_split_reassemble hq K ν hν (a⊓b) ((Measure.map_mono inf_le_left hq).trans ha)]
  apply congrArg Measure.sum
  funext i
  exact finite_measure_restrict_meet a b (hq (observationComponentCarrier_measurable K ν i))

#print axioms observation_split_reassemble
#print axioms observation_split_meet
end ObservationSplit

section ExactFibreAssembly
variable {S V Y : Type*} [MeasurableSpace S] [MeasurableSpace V]
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)] {q : S→V}
variable (hq : Measurable q) (K : MaximalObservationControllers P q)
variable (ν : Measure V) [IsFiniteMeasure ν]

theorem finite_summand_tsub {I : Type*} (a b : I→ℝ≥0∞) (hb : b≤a) (hFin : (∑' i,b i)≠∞) :
    (∑' i : I, (a i-b i))=(∑' i : I, a i)-(∑' i : I, b i) := by
  have hf : (fun i : I => (a i-b i)+b i)=a := funext fun i => tsub_add_cancel_of_le (hb i)
  have h := ENNReal.tsum_add (f:=fun i : I => a i-b i) (g:=b)
  rw [hf] at h
  rw [h,ENNReal.add_sub_cancel_right hFin]

def observationLoss (a b : Measure S) : ℝ≥0∞ := a univ-(a⊓b) univ

theorem observationLoss_real (a b : Measure S) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (hm : a univ=b univ) :
    (observationLoss a b).toReal=overlapDistance b a := by
  rw [observationLoss,← dominationExcess_eq a b]
  exact dominationExcess_toReal_metric b a hm.symm

include hq in
theorem observationLoss_splits (hν : PositiveObservationImage P q ν) (a b : Measure S)
    [IsFiniteMeasure a] [IsFiniteMeasure b] (ha : a.map q≤ν) :
    observationLoss a b = ∑' i, observationLoss (observation_split K ν a i) (observation_split K ν b i) := by
  have hm := congrArg (fun m : Measure S => m univ) (observation_split_meet hq K ν hν a b ha)
  have hs := congrArg (fun m : Measure S => m univ) (observation_split_reassemble hq K ν hν a ha)
  change a univ-(a⊓b) univ=_
  rw [hs.symm,hm,Measure.sum_apply _ MeasurableSet.univ,Measure.sum_apply _ MeasurableSet.univ]
  exact (finite_summand_tsub _ _ (fun i => (show observation_split K ν a i⊓observation_split K ν b i ≤ observation_split K ν a i from inf_le_left) univ)
    (by rw [← Measure.sum_apply _ MeasurableSet.univ,← observation_split_meet hq K ν hν a b ha]
        exact measure_ne_top _ _)).symm

include hq in
theorem observationFibre_paste (hν : PositiveObservationImage P q ν)
    (u : ∀ i : K.probes, ObservationFibre P (q:=q) (K.component ν i)) :
    ∃ a : ObservationFibre P (q:=q) ν, ∀ i,
      observation_split K ν (observationFibreLaw P ν a) i=observationFibreLaw P (K.component ν i) (u i) := by
  let s i := observationFibreLaw P (K.component ν i) (u i)
  have hM (i) : (s i).map q=K.component ν i := (u i).2.2
  let a := Measure.sum s
  have hA : a.map q=ν := by
    unfold a
    rw [Measure.map_sum hq.aemeasurable,funext hM,K.component_sum_eq hq ν hν]
  have hB : CountablyGeneratedAC P a := by
    have hc : {i | s i≠0}.Countable := by
      apply (K.nonzero_components_countable ν).mono
      intro i hi h
      apply hi
      apply Measure.measure_univ_eq_zero.mp
      have h' := congrArg (fun m : Measure V => m univ) (hM i)
      rw [h,Measure.map_apply hq MeasurableSet.univ,preimage_univ] at h'
      exact h'
    exact generated_arbitrary_sum_of_countable_support K (fun i => (u i).2.1) hc
  letI : IsFiniteMeasure a := measure_solidHull_finite hq hA.le
  exact ⟨⟨⟨a,inferInstance⟩,hB,hA⟩,observation_split_of_paste hq K ν s hM⟩

theorem independent_iSup_tsum {I : Type*} {Z : I→Type*} [∀ i, Nonempty (Z i)]
    (f : ∀ i, Z i→ℝ≥0∞) : (∑' i, ⨆ z, f i z) = ⨆ u : (∀ i, Z i), ∑' i, f i (u i) := by
  classical
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    let u₀ (i : I) : Z i := Classical.choice inferInstance
    have hOne (i : I) : (⨆ z, f i z) = ⨆ u : (∀ j, Z j),f i (u i) := by
      refine le_antisymm (iSup_le fun z => ?_) (iSup_le fun u => le_iSup (f i) (u i))
      have h := le_iSup (fun u : (∀ j, Z j) => f i (u i)) (Function.update u₀ i z)
      rwa [Function.update_self] at h
    simp_rw [hOne]
    rw [ENNReal.finsetSum_iSup (f:=fun i (u : ∀ j, Z j) => f i (u i)) ?_]
    · exact iSup_le fun u => (ENNReal.sum_le_tsum (f:=fun i=>f i (u i)) F).trans
        (le_iSup (fun u : ∀ i,Z i => ∑' i,f i (u i)) u)
    · intro u v
      refine ⟨fun i => if f i (u i)≤f i (v i) then v i else u i,?_⟩
      intro i
      dsimp only
      split_ifs with h
      · exact ⟨h,le_rfl⟩
      · exact ⟨le_rfl,le_of_not_ge h⟩
  · exact iSup_le fun u => ENNReal.tsum_le_tsum fun i => le_iSup (f i) (u i)

def fibreRadiusENN (b : ObservationFibre P (q:=q) ν) : ℝ≥0∞ :=
  ⨆ a : ObservationFibre P (q:=q) ν,observationLoss (observationFibreLaw P ν a) (observationFibreLaw P ν b)

include hq in
theorem fibreRadiusENN_finite (b : ObservationFibre P (q:=q) ν) :
    fibreRadiusENN ν b ≠ ∞ := by
  apply ne_top_of_le_ne_top (measure_ne_top ν univ)
  refine iSup_le fun a => tsub_le_self.trans_eq ?_
  have h := congrArg (fun m : Measure V => m univ) a.2.2
  rw [Measure.map_apply hq MeasurableSet.univ,preimage_univ] at h
  exact h

include hq in
theorem fibreRadiusENN_real (b : ObservationFibre P (q:=q) ν) :
    (fibreRadiusENN ν b).toReal =
      liftRadiusAt (observationFibreLaw P (q:=q) ν) (observationFibreLaw P ν b) := by
  unfold fibreRadiusENN liftRadiusAt
  have hFin (a : ObservationFibre P (q:=q) ν) :
      observationLoss (observationFibreLaw P ν a) (observationFibreLaw P ν b) ≠ ∞ :=
    ne_top_of_le_ne_top (measure_ne_top (observationFibreLaw P ν a) univ) tsub_le_self
  rw [ENNReal.toReal_iSup hFin]
  apply congrArg iSup
  funext a
  have hM (c : ObservationFibre P (q:=q) ν) : (observationFibreLaw P ν c) univ=ν univ := by
    have h := congrArg (fun m : Measure V => m univ) c.2.2
    rwa [Measure.map_apply hq MeasurableSet.univ,preimage_univ] at h
  exact observationLoss_real _ _ ((hM a).trans (hM b).symm)

include hq in
def fibreSplitRow (a : ObservationFibre P (q:=q) ν) (i : K.probes) :
    ObservationFibre P (q:=q) (K.component ν i) :=
  ⟨⟨observation_split K ν (observationFibreLaw P ν a) i,
    isFiniteMeasure_of_le _ (Measure.restrict_le_self)⟩,a.2.1.mono Measure.restrict_le_self,
    observation_split_map hq K ν _ a.2.2 i⟩

include hq in
theorem fibreRadiusENN_splits (b : ObservationFibre P (q:=q) ν) :
    fibreRadiusENN ν b = ∑' i, fibreRadiusENN (K.component ν i) (fibreSplitRow hq K ν b i) := by
  classical
  let hν : PositiveObservationImage P q ν := ⟨b.1,b.2⟩
  letI (i : K.probes) : Nonempty (ObservationFibre P (q:=q) (K.component ν i)) :=
    ⟨fibreSplitRow hq K ν b i⟩
  let F (i : K.probes) (a : ObservationFibre P (q:=q) (K.component ν i)) : ℝ≥0∞ :=
    observationLoss (observationFibreLaw P _ a)
      (observationFibreLaw P _ (fibreSplitRow hq K ν b i))
  change fibreRadiusENN ν b=∑' i,⨆ a,F i a
  rw [independent_iSup_tsum]
  apply le_antisymm
  · refine iSup_le fun a => ?_
    have h := observationLoss_splits hq K ν hν
      (observationFibreLaw P ν a) (observationFibreLaw P ν b) a.2.2.le
    rw [h]
    exact le_iSup (fun u : ∀ i, ObservationFibre P (q:=q) (K.component ν i) =>
      ∑' i,F i (u i)) (fibreSplitRow hq K ν a)
  · refine iSup_le fun u => ?_
    obtain ⟨a,ha⟩ := observationFibre_paste hq K ν hν u
    have h := observationLoss_splits hq K ν hν
      (observationFibreLaw P ν a) (observationFibreLaw P ν b) a.2.2.le
    refine Eq.trans_le ?_ (le_iSup (fun a : ObservationFibre P (q:=q) ν =>
      observationLoss (observationFibreLaw P ν a) (observationFibreLaw P ν b)) a)
    rw [h]
    simp only [F,ha]
    rfl

#print axioms fibreRadiusENN_splits
end ExactFibreAssembly

section PrincipalOptimality
variable {S X V Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace V]
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {p : S→X} {q : S→V} {t : V→X} {μ : Measure X} [IsFiniteMeasure μ]
variable (hp : Measurable p) (hq : Measurable q) (ht : Measurable t) (hpt : p=t∘q)
variable (hP : ∀ i,(P i).map p=μ) (R : ObservationRankProfile P p q μ)

def observationRecoveryIntegrand (x : X) : ℝ≥0∞ := 1-(dominationRank R.levels x)⁻¹

set_option linter.deprecated false in
theorem observationRecoveryIntegrand_measurable : Measurable (observationRecoveryIntegrand R) :=
  measurable_const.sub ((Measurable.ennreal_tsum (fun j : ℕ =>
    measurable_const.indicator (R.witness (j+1)).1)).inv)

structure PrincipalFibreChoice (ν : Measure V) where
  levels : ℕ→Set V
  anti : Antitone levels
  level_spec : ∀ j, ObservationRankLevel (observationFibreLaw P (q:=q) ν)
    q ν {C | MeasurableSet C} j (levels j)
  n : V→ℕ
  n_spec : ∀ v∈⋃ j, levels j \ levels (j+1), v∈levels (n v) \ levels (n v+1)
  model : DominationModel (observationFibreLaw P (q:=q) ν) q ν
    (⋃ j, levels j \ levels (j+1)) (⋂ j,levels j) n
  center : ObservationFibre P (q:=q) ν
  uniform : (observationFibreLaw P ν center).restrict (q⁻¹'(⋃ j, levels j \ levels (j+1)))=model.uniformLaw

include hq in
theorem principal_fibre_choice (ν : Measure V) [IsFiniteMeasure ν] (hν : PositiveObservationImage P q ν) :
    Nonempty (PrincipalFibreChoice (P:=P) (q:=q) ν) := by
  letI := observationFibre_nonempty P ν hν
  have hQ (a : ObservationFibre P (q:=q) ν) : (observationFibreLaw P ν a).map q=ν := a.2.2
  have hF := observationFibre_complete P (q:=q) ν
  obtain ⟨L,hLa,hL,n,hn,⟨M⟩⟩ := dominationModel_exists (observationFibreLaw P (q:=q) ν) hq ν hQ hF
  obtain ⟨a,_,ha,_⟩ := M.uniformLaw_hasExtension hq hF 0
  exact ⟨⟨L,hLa,hL,n,hn,M,a,ha⟩⟩

include hp hq ht hpt hP in
theorem principal_fibre_weighted_bound {ν : Measure V} [IsFiniteMeasure ν]
    (F : PrincipalFibreChoice (P:=P) (q:=q) ν)
    (w : V→ℝ≥0∞) (hw : Measurable w) (hwf : ∀ᵐ v ∂ν,w v≠∞)
    (hFin : IsFiniteMeasure (ν.withDensity w)) :
    let a := weightedObservationBase P hq F.center hw hFin
    fibreRadiusENN (ν.withDensity w) a ≤
      ∫⁻ v, observationRecoveryIntegrand R (t v) ∂(ν.withDensity w) ∧
    ∀ b : ObservationFibre P (q:=q) (ν.withDensity w),
      fibreRadiusENN (ν.withDensity w) a≤fibreRadiusENN (ν.withDensity w) b := by
  letI : IsFiniteMeasure (ν.withDensity w) := hFin
  let a := weightedObservationBase P hq F.center hw hFin
  let M := weightedObservationModel P hq F.center hw hwf F.model hFin
  have h := weightedObservationModel_center P hq F.center hw hwf F.model hFin F.uniform
  have hr := (dominationModel_integrals F.levels F.anti F.n F.n_spec M).2
  have hR : (fibreRadiusENN (ν.withDensity w) a).toReal=M.radius.toReal :=
    (fibreRadiusENN_real hq _ a).trans h.1
  have hT : M.radius≤∫⁻ v, observationRecoveryIntegrand R (t v) ∂(ν.withDensity w) := by
    rw [← hr]
    apply lintegral_mono_ae
    have hAe : ∀ᵐ v ∂(ν.withDensity w), dominationRank F.levels v≤dominationRank R.levels (t v) :=
      (withDensity_absolutelyContinuous _ _).ae_le
        (observation_vertical_rank hp hq ht hpt hP R F.levels F.level_spec)
    refine hAe.mono fun x hx => ?_
    exact tsub_le_tsub_left (ENNReal.inv_le_inv.mpr hx) _
  have hFini : (∫⁻ v, observationRecoveryIntegrand R (t v) ∂(ν.withDensity w))≠∞ := by
    have he : (∫⁻ _ : V, (1:ℝ≥0∞) ∂(ν.withDensity w))=(ν.withDensity w) univ := by simp
    exact ne_top_of_le_ne_top (measure_ne_top _ univ)
      ((lintegral_mono (μ:=ν.withDensity w) (fun _ => tsub_le_self)).trans_eq he)
  have hMFin := ne_top_of_le_ne_top hFini hT
  have hExact : fibreRadiusENN (ν.withDensity w) a=M.radius :=
    (ENNReal.toReal_eq_toReal_iff' (fibreRadiusENN_finite hq _ a) hMFin).mp hR
  refine ⟨hExact.trans_le hT,fun b => ?_⟩
  rw [hExact,← ENNReal.toReal_le_toReal hMFin (fibreRadiusENN_finite hq _ b),
    fibreRadiusENN_real hq _ b]
  exact h.2 b

include hp hq ht hpt hP in
theorem exact_positive_simultaneous_recovery :
    ∃ J : PositiveBandArrow (observationBandGenerators P q) P,
      ∀ ν : Measure V, ∀ [IsFiniteMeasure ν],
        ∀ _hν : CountablyGeneratedAC (observationBandGenerators P q) ν,
        ∃ a : ObservationFibre P (q:=q) ν, observationFibreLaw P ν a=J.map ν ∧
          fibreRadiusENN ν a≤∫⁻ v, observationRecoveryIntegrand R (t v) ∂ν ∧
          ∀ b : ObservationFibre P (q:=q) ν, fibreRadiusENN ν a≤fibreRadiusENN ν b := by
  classical
  obtain ⟨K⟩ := maximal_observation_controllers P q
  let F (i : K.probes) : PrincipalFibreChoice (P:=P) (q:=q) i.1.1 :=
    letI : IsFiniteMeasure i.1.1 := i.1.2
    Classical.choice (principal_fibre_choice hq i.1.1 (K.image i.1 i.2))
  let c := fun i => (F i).center
  let J := principalRecoveryArrow hq K c
  refine ⟨J,fun ν _ hν => ?_⟩
  let hV := (positiveObservationImage_iff_generated P q hq ν).mpr hν
  letI : IsFiniteMeasure (J.map ν) := J.finite ν hν
  let a : ObservationFibre P (q:=q) ν := ⟨⟨J.map ν,inferInstance⟩,J.mem ν hν,
    principalRecoveryArrow_rightInverse hq K c ν hν⟩
  have hI (i : K.probes) : fibreRadiusENN (K.component ν i) (fibreSplitRow hq K ν a i) ≤
      ∫⁻ v, observationRecoveryIntegrand R (t v) ∂(K.component ν i) ∧
    ∀ b : ObservationFibre P (q:=q) (K.component ν i),
      fibreRadiusENN (K.component ν i) (fibreSplitRow hq K ν a i)≤fibreRadiusENN (K.component ν i) b := by
    letI : IsFiniteMeasure i.1.1 := i.1.2
    let w := ν.rnDeriv i.1.1
    have hw := Measure.measurable_rnDeriv ν i.1.1
    have hwf := Measure.rnDeriv_ne_top ν i.1.1
    have hFin : IsFiniteMeasure (i.1.1.withDensity w) := inferInstanceAs (IsFiniteMeasure (K.component ν i))
    have he : fibreSplitRow hq K ν a i = weightedObservationBase P hq (F i).center hw hFin := by
      apply Subtype.ext
      apply Subtype.ext
      change observation_split K ν (Measure.sum (principalSelectedPart K c ν)) i=principalSelectedPart K c ν i
      exact observation_split_of_paste hq K ν _ (principalSelectedPart_map hq K c ν) i
    rw [he]
    exact principal_fibre_weighted_bound hp hq ht hpt hP R (F i) w hw hwf hFin
  refine ⟨a,rfl,?_,?_⟩
  · rw [fibreRadiusENN_splits hq K ν a]
    have he := congrArg (fun m : Measure V => ∫⁻ v, observationRecoveryIntegrand R (t v) ∂m)
      (K.component_sum_eq hq ν hV)
    rw [lintegral_sum_measure] at he
    exact (ENNReal.tsum_le_tsum fun i => (hI i).1).trans_eq he
  · intro b
    rw [fibreRadiusENN_splits hq K ν a,fibreRadiusENN_splits hq K ν b]
    exact ENNReal.tsum_le_tsum fun i => (hI i).2 (fibreSplitRow hq K ν b i)

#print axioms exact_positive_simultaneous_recovery
end PrincipalOptimality

end
end InvariantsAndUniversality.MeasureGeometry
