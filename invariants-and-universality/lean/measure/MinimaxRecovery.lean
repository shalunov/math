
module
public import ObservationSimultaneousPositive
import all ObservationSimultaneousPositive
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

section SignedObservationRecovery
variable {S X V Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace V]
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {p : S→X} {q : S→V} {t : V→X} {μ : Measure X} [IsFiniteMeasure μ]
variable (hp : Measurable p) (hq : Measurable q) (ht : Measurable t) (hpt : p=t∘q)
variable (hP : ∀ i,(P i).map p=μ) (R : ObservationRankProfile P p q μ)

include hq in
def actualObservationArrow : PositiveBandArrow P (observationBandGenerators P q) where
  map a := a.map q
  finite a _ _ := inferInstanceAs (IsFiniteMeasure (a.map q))
  mem a _ ha := (positiveObservationImage_iff_generated P q hq (a.map q)).mp
    ⟨⟨a,inferInstance⟩,ha,rfl⟩
  add a b _ _ := Measure.map_add a b hq
  smul c _ _ := Measure.map_smul c hq.aemeasurable

instance observationBandGenerators_finite (i : Y) : IsFiniteMeasure (observationBandGenerators P q i) :=
  inferInstanceAs (IsFiniteMeasure ((P i).map q))

variable {T W I K : Type*} [MeasurableSpace T] [MeasurableSpace W]
variable {G : I→Measure T} {H : K→Measure W}

def signedBandPositiveTest (a : Measure T) [IsFiniteMeasure a] (ha : CountablyGeneratedAC G a) :
    signedGeneratedBand G := ⟨a.toSignedMeasure,signed_toSignedMeasure_mem G a ha⟩

def SignedRecoveryLatticeIsometry (F : signedGeneratedBand G→ₗ[ℝ] signedGeneratedBand H) : Prop :=
  (∀ s,
      (F (signedBandPositiveTest s.1.toJordanDecomposition.posPart
        ((signed_parts_sum G s.1).mp s.2).1)).1=(F s).1.toJordanDecomposition.posPart.toSignedMeasure ∧
      (F (signedBandPositiveTest s.1.toJordanDecomposition.negPart
        ((signed_parts_sum G s.1).mp s.2).2)).1=(F s).1.toJordanDecomposition.negPart.toSignedMeasure) ∧
  ∀ s, (F s).1.totalVariation univ=s.1.totalVariation univ

theorem positive_arrow_signed_lattice_isometry (D : PositiveBandArrow G H)
    (hD : ∀ (a b : Measure T) [IsFiniteMeasure a] [IsFiniteMeasure b],
      CountablyGeneratedAC G a → CountablyGeneratedAC G b →
      a ⟂ₘ b → D.map a ⟂ₘ D.map b)
    (hM : ∀ (a : Measure T) [IsFiniteMeasure a], CountablyGeneratedAC G a → (D.map a) univ=a univ) :
    SignedRecoveryLatticeIsometry D.toSignedLinear := by
  have hJ (s : signedGeneratedBand G) :
      ∃ J : JordanDecomposition W, (D.toSignedLinear s).1.toJordanDecomposition=J ∧
        J.posPart=D.map s.1.toJordanDecomposition.posPart ∧
        J.negPart=D.map s.1.toJordanDecomposition.negPart := by
    let a := s.1.toJordanDecomposition.posPart
    let b := s.1.toJordanDecomposition.negPart
    have ha := ((signed_parts_sum G s.1).mp s.2).1
    have hb := ((signed_parts_sum G s.1).mp s.2).2
    letI : IsFiniteMeasure (D.map a) := D.finite a ha
    letI : IsFiniteMeasure (D.map b) := D.finite b hb
    let J : JordanDecomposition W := ⟨D.map a,D.map b,hD a b ha hb s.1.toJordanDecomposition.mutuallySingular⟩
    refine ⟨J,SignedMeasure.toJordanDecomposition_eq ?_,rfl,rfl⟩
    change D.signedVal s=(D.map a).toSignedMeasure-(D.map b).toSignedMeasure
    exact D.signedVal_diff s a b ha hb (signed_eq_diff_parts s.1)
  refine ⟨fun s => ?_, fun s => ?_⟩
  · obtain ⟨J,hJ,ha,hb⟩ := hJ s
    constructor
    · have hA := ((signed_parts_sum G s.1).mp s.2).1
      letI := D.finite _ hA
      change D.signedVal _=_
      unfold signedBandPositiveTest
      rw [D.signedVal_positive _ hA]
      exact finite_signed_conversion_congr ((congrArg JordanDecomposition.posPart hJ).trans ha).symm
    · have hB := ((signed_parts_sum G s.1).mp s.2).2
      letI := D.finite _ hB
      change D.signedVal _=_
      unfold signedBandPositiveTest
      rw [D.signedVal_positive _ hB]
      exact finite_signed_conversion_congr ((congrArg JordanDecomposition.negPart hJ).trans hb).symm
  · obtain ⟨J,hJ,ha,hb⟩ := hJ s
    unfold SignedMeasure.totalVariation
    rw [hJ,ha,hb,Measure.add_apply,Measure.add_apply,hM _ ((signed_parts_sum G s.1).mp s.2).1,
      hM _ ((signed_parts_sum G s.1).mp s.2).2]

include hq in
theorem actual_observation_section_signed (J : PositiveBandArrow (observationBandGenerators P q) P)
    (hJ : ∀ (ν : Measure V) [IsFiniteMeasure ν],CountablyGeneratedAC (observationBandGenerators P q) ν →
      (J.map ν).map q=ν) :
    (∀ s, (actualObservationArrow hq).toSignedLinear (J.toSignedLinear s)=s) ∧
      SignedBandMapPositive J.toSignedLinear ∧
      SignedBandMapBase J.toSignedLinear (id : V→V) q ∧
      SignedRecoveryLatticeIsometry J.toSignedLinear := by
  have hMass (ν : Measure V) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC (observationBandGenerators P q) ν) :
      (J.map ν) univ=ν univ := by
    have h := congrArg (fun n : Measure V => n univ) (hJ ν hν)
    rwa [Measure.map_apply hq MeasurableSet.univ,preimage_univ] at h
  refine ⟨PositiveBandArrow.signedVal_recover J (actualObservationArrow hq) hJ,
    J.toSignedLinear_positive,J.toSignedLinear_base hq measurable_id (fun ν _ hν => by rw [hJ ν hν,Measure.map_id]),
    positive_arrow_signed_lattice_isometry J ?_ hMass⟩
  intro a b _ _ ha hb hs
  rw [Measure.mutuallySingular_iff_disjoint,disjoint_iff]
  let d := J.map a⊓J.map b
  have hl : d.map q≤a⊓b :=
    le_inf ((Measure.map_mono inf_le_left hq).trans_eq (hJ a ha))
      ((Measure.map_mono inf_le_right hq).trans_eq (hJ b hb))
  have hz : d.map q=0 := bot_unique (hl.trans_eq (disjoint_iff.mp (Measure.mutuallySingular_iff_disjoint.mp hs)))
  apply Measure.measure_univ_eq_zero.mp
  have h := congrArg (fun m : Measure V => m univ) hz
  rwa [Measure.map_apply hq MeasurableSet.univ,preimage_univ,Measure.coe_zero,Pi.zero_apply] at h

include hp hq ht hpt hP in
theorem rank_one_observation_singular (hz : μ (R.levels 2)=0)
    (a b : Measure S) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (ha : CountablyGeneratedAC P a) (hb : CountablyGeneratedAC P b) (hS : a ⟂ₘ b) :
    a.map q ⟂ₘ b.map q := by
  let ν := a.map q⊓b.map q
  letI : IsFiniteMeasure ν := isFiniteMeasure_of_le _ (show ν≤a.map q from inf_le_left)
  obtain ⟨a',ha',hA⟩ := observationSubLift hq a ν inf_le_left
  obtain ⟨b',hb',hB⟩ := observationSubLift hq b ν inf_le_right
  let u : Fin 2→Measure S := Fin.cases a' (fun _ => b')
  letI (j : Fin 2) : IsFiniteMeasure (u j) :=
    Fin.cases (isFiniteMeasure_of_le _ ha') (fun _ => isFiniteMeasure_of_le _ hb') j
  have hGen (i : Fin 2) : CountablyGeneratedAC P (u i) :=
    Fin.cases (ha.mono ha') (fun _ => hb.mono hb') i
  have hQ (i : Fin 2) : (u i).map q=ν := Fin.cases hA (fun _ => hB) i
  have hs : Pairwise (fun i j => u i ⟂ₘ u j) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hS.mono ha' hb'
    · exact (hS.mono ha' hb').symm
    · exact (hij rfl).elim
  have hZ := common_observation_carried_rank hp hq ht hpt hP R ν u hGen hs hQ
  have hM : ν.map t≪μ := by
    rw [← hQ 0,Measure.map_map ht hq,← hpt]
    exact generated_base_mass_ac hp hP _ (hGen 0)
  have hZero : ν (t⁻¹' R.levels 2)=0 := by
    rw [← Measure.map_apply ht (R.witness 2).1]
    exact hM hz
  have hs' := measure_add_measure_compl (μ:=ν) (ht (R.witness 2).1)
  rw [hZero,← preimage_compl,hZ,add_zero] at hs'
  exact Measure.mutuallySingular_iff_disjoint.mpr
    (disjoint_iff.mpr (Measure.measure_univ_eq_zero.mp hs'.symm))

include hp hq ht hpt hP in
theorem rank_one_actual_observation_lattice (hz : μ (R.levels 2)=0) :
    SignedRecoveryLatticeIsometry (actualObservationArrow (P:=P) hq).toSignedLinear :=
  positive_arrow_signed_lattice_isometry (actualObservationArrow (P:=P) hq)
    (fun a b _ _ ha hb hd => rank_one_observation_singular hp hq ht hpt hP R hz a b ha hb hd)
    (fun a _ _ => by change (a.map q) univ=a univ; rw [Measure.map_apply hq MeasurableSet.univ,preimage_univ])

include hq in
theorem actual_observation_push_event :
    SignedBandMapBase (actualObservationArrow (P:=P) hq).toSignedLinear q (id : V→V) :=
  (actualObservationArrow (P:=P) hq).toSignedLinear_base measurable_id hq
    (fun _ _ _ => Measure.map_id)

#print axioms actual_observation_section_signed
#print axioms rank_one_actual_observation_lattice
end SignedObservationRecovery

section MinimaxRecoveryEndpoint
variable {S X V Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace V]
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {p : S→X} {q : S→V} {t : V→X} {μ : Measure X} [IsFiniteMeasure μ]
variable (hp : Measurable p) (hq : Measurable q) (ht : Measurable t) (hpt : p=t∘q)
variable (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)

abbrev RawObservedEstimator :=
  Set.range (fun i => (P i).map q) → Set.range P

def rawObservation (i : Y) : Set.range (fun i => (P i).map q) :=
  ⟨(P i).map q,⟨i,rfl⟩⟩

def rawEstimatorRisk (T : RawObservedEstimator (P:=P) (q:=q)) : ℝ :=
  ⨆ i, overlapDistance (P i) (T (rawObservation (P:=P) (q:=q) i)).1

include hp hP in
theorem rawEstimatorRisk_bounded (T : RawObservedEstimator (P:=P) (q:=q)) :
    BddAbove (range fun i => overlapDistance (P i) (T (rawObservation (P:=P) (q:=q) i)).1) := by
  refine ⟨μ.real univ,?_⟩
  rintro z ⟨i,rfl⟩
  letI : Nonempty Y := ⟨i⟩
  have h := domination_liftMass P hp μ hP i
  change ((P i) univ).toReal-(((P i)⊓(T (rawObservation (P:=P) (q:=q) i)).1) univ).toReal≤(μ univ).toReal
  rw [h]
  exact sub_le_self _ ENNReal.toReal_nonneg

include hp hq ht hpt hP hFull in
theorem exact_minimax_raw_estimator_lower
    (i₀ : Y)
    (R : ObservationRankProfile P p q μ) (T : RawObservedEstimator (P:=P) (q:=q)) :
    R.recoveryRadius≤rawEstimatorRisk T := by
  classical
  let E := Set.range (fun i => (P i).map q)
  let A (a : Measure V) := if h : a∈E then (T ⟨a,h⟩).2.choose else i₀
  apply R.recoveryRadius_lower hp hq ht hpt hP hFull A
  intro i
  have he : P (A ((P i).map q)) = (T (rawObservation (P:=P) (q:=q) i)).1 := by
    have hi : (P i).map q∈E := ⟨i,rfl⟩
    dsimp only [A]
    rw [dite_eq_left hi]
    exact (T (rawObservation (P:=P) (q:=q) i)).2.choose_spec
  rw [he]
  exact le_ciSup (rawEstimatorRisk_bounded hp hP T) i

theorem observation_rank_one_iff {R : ObservationRankProfile P p q μ} :
    (∀ᵐ x ∂μ, dominationRank R.levels x=1) ↔ μ (R.levels 2)=0 := by
  constructor
  · intro h
    have hh : ∀ᵐ x ∂μ, x∉R.levels 2 := h.mono fun x hx hm => by
      have h1 : x∈R.levels 1 := R.antitone (by decide : 1≤2) hm
      have hv : (2:ℝ≥0∞) ≤ dominationRank R.levels x := by
        unfold dominationRank
        calc
          (2:ℝ≥0∞) = ∑ i∈Finset.range 2,(R.levels (i+1)).indicator (1:X→ℝ≥0∞) x := by
            simp [Finset.sum_range_succ,h1,hm]; norm_num
          _ ≤ _ := ENNReal.sum_le_tsum _
      norm_num [hx] at hv
    simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp hh
  · intro h
    have hh : ∀ᵐ x ∂μ, x∉R.levels 2 := ae_iff.mpr (by simpa only [not_not,Set.ofPred_mem_eq] using h)
    refine hh.mono fun x hx => ?_
    simpa using dominationRank_at_finite R.antitone (n:=1) (x:=x)
      (show x∈R.levels 1\R.levels 2 from ⟨by rw [R.one]; exact mem_univ _,hx⟩)

theorem overlapDistance_eq_zero_same_mass (a b : Measure S) [IsFiniteMeasure a] [IsFiniteMeasure b]
    (hM : a univ=b univ) (h : overlapDistance a b=0) : a=b := by
  have hE : (dominationExcess b a).toReal=0 := (dominationExcess_toReal_metric a b hM).trans h
  have hE' : dominationExcess b a=0 := by
    apply (ENNReal.toReal_eq_zero_iff _).mp hE |>.resolve_right
    rw [dominationExcess_eq]
    exact ne_top_of_le_ne_top (measure_ne_top b univ) tsub_le_self
  exact (Measure.eq_of_le_of_measure_univ_eq ((dominationExcess_zero_iff b a).mp hE') hM.symm).symm

include hp hq ht hpt hP hFull in
/-- Chapter 11.8.1, with estimators on the literal observation range
and the positive fiber-center and signed-lattice conclusions for the whole bands. -/
theorem printed_minimax_recovery (i₀ : Y) :
    ∃ R : ObservationRankProfile P p q μ,
      (⨅ T : RawObservedEstimator (P:=P) (q:=q),rawEstimatorRisk T)=R.recoveryRadius ∧
      (∃ J : PositiveBandArrow (observationBandGenerators P q) P,
        (∀ s, (actualObservationArrow (P:=P) hq).toSignedLinear (J.toSignedLinear s)=s) ∧
        SignedBandMapPositive J.toSignedLinear ∧ SignedBandMapBase J.toSignedLinear t p ∧
        SignedRecoveryLatticeIsometry J.toSignedLinear ∧
        (∀ ν : Measure V, ∀ [IsFiniteMeasure ν],
          CountablyGeneratedAC (observationBandGenerators P q) ν →
          ∃ a : ObservationFibre P (q:=q) ν,
            observationFibreLaw P ν a=J.map ν ∧
            ∀ b : ObservationFibre P (q:=q) ν, fibreRadiusENN ν a≤fibreRadiusENN ν b) ∧
        ∃ T : RawObservedEstimator (P:=P) (q:=q),
          (∀ i,(T (rawObservation (P:=P) (q:=q) i)).1=J.map ((P i).map q)) ∧
            rawEstimatorRisk T=R.recoveryRadius) ∧
      IsGreatest {z : ℝ | ∃ i j, z=overlapDistance (P i) (P j)-
        overlapDistance ((P i).map q) ((P j).map q)} (μ.real (R.levels 2)) ∧
      IsGreatest {z : ℝ | ∃ i j, (P i).map q=(P j).map q ∧ z=overlapDistance (P i) (P j)}
        (μ.real (R.levels 2)) ∧
      ((∃ T : RawObservedEstimator (P:=P) (q:=q),
          ∀ i,(T (rawObservation (P:=P) (q:=q) i)).1=P i) ↔
          ∀ᵐ x ∂μ, dominationRank R.levels x=1) ∧
      ((∀ᵐ x ∂μ, dominationRank R.levels x=1) →
        SignedRecoveryLatticeIsometry (actualObservationArrow (P:=P) hq).toSignedLinear) := by
  classical
  letI : Nonempty Y := ⟨i₀⟩
  obtain ⟨R⟩ := actual_observation_rank_profile hp hq ht hpt hP i₀
  obtain ⟨J,hJ⟩ := exact_positive_simultaneous_recovery hp hq ht hpt hP R
  have hSec (ν : Measure V) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC (observationBandGenerators P q) ν) :
      (J.map ν).map q=ν := by
    obtain ⟨a,ha,_,_⟩ := hJ ν hν
    rw [← ha]
    exact a.2.2
  obtain ⟨hRight,hPositive,_,hLattice⟩ := actual_observation_section_signed hq J hSec
  have hBase : SignedBandMapBase J.toSignedLinear t p := by
    refine J.toSignedLinear_base hp ht fun ν _ hν => ?_
    rw [hpt,← Measure.map_map ht hq,hSec ν hν]
  let Est := RawObservedEstimator (P:=P) (q:=q)
  let νG := fun i : Y => (P i).map q
  let F (ν : Set.range νG) : IsFiniteMeasure ν.1 := ν.2.choose_spec ▸ inferInstanceAs (IsFiniteMeasure (νG ν.2.choose))
  let T : Est := fun ν => by
    letI := F ν
    have he : (P ν.2.choose).map q=ν.1 := ν.2.choose_spec
    have hM : ν.1.map t=μ := by rw [← he,Measure.map_map ht hq,← hpt,hP]
    have hG : CountablyGeneratedAC (observationBandGenerators P q) ν.1 := by
      rw [← he]
      exact CountablyGeneratedAC.generator _ _
    letI : IsFiniteMeasure (J.map ν.1) := J.finite ν.1 hG
    exact ⟨J.map ν,hFull _ (J.mem ν hG) (by rw [hpt,← Measure.map_map ht hq,hSec _ hG,hM])⟩
  have hT (i : Y) : (T (rawObservation (P:=P) (q:=q) i)).1=J.map ((P i).map q) := rfl
  have hUpper : rawEstimatorRisk T≤R.recoveryRadius := by
    refine ciSup_le fun i => ?_
    let ν := (P i).map q
    have hν : CountablyGeneratedAC (observationBandGenerators P q) ν := CountablyGeneratedAC.generator _ i
    obtain ⟨a,ha,hB,_⟩ := hJ ν hν
    let b : ObservationFibre P (q:=q) ν := ⟨⟨P i,inferInstance⟩,CountablyGeneratedAC.generator _ i,rfl⟩
    have hw : observationLoss (observationFibreLaw P ν b) (observationFibreLaw P ν a)≤fibreRadiusENN ν a :=
      le_iSup (fun b : ObservationFibre P (q:=q) ν =>
        observationLoss (observationFibreLaw P ν b) (observationFibreLaw P ν a)) b
    have hObs : ν.map t=μ := by change ((P i).map q).map t=μ; rw [Measure.map_map ht hq,← hpt,hP]
    have hMass : (observationFibreLaw P ν a) univ=P i univ := by
      have h := congrArg (fun z : Measure V => z univ) a.2.2
      rwa [Measure.map_apply hq MeasurableSet.univ,Measure.map_apply hq MeasurableSet.univ,preimage_univ] at h
    have hI := (lintegral_map (observationRecoveryIntegrand_measurable R) ht (μ:=ν)).symm
    rw [hObs] at hI
    rw [hI] at hB
    have hFin : (∫⁻ x,observationRecoveryIntegrand R x ∂μ)≠∞ := by
      apply ne_top_of_le_ne_top (measure_ne_top μ univ)
      calc
        _ ≤ ∫⁻ _ : X, (1:ℝ≥0∞) ∂μ := lintegral_mono fun _ => tsub_le_self
        _ = _ := by simp
    have hD := ENNReal.toReal_mono hFin (hw.trans hB)
    change (observationLoss (P i) (observationFibreLaw P ν a)).toReal≤_ at hD
    rw [observationLoss_real _ _ hMass.symm] at hD
    change overlapDistance (observationFibreLaw P ν a) (P i)≤R.recoveryRadius at hD
    rw [hT,← ha]
    exact (show overlapDistance (P i) (observationFibreLaw P ν a)=
      overlapDistance (observationFibreLaw P ν a) (P i) by simp [overlapDistance,hMass,inf_comm]).trans_le hD
  have hLower (U : Est) : R.recoveryRadius≤rawEstimatorRisk U :=
    exact_minimax_raw_estimator_lower hp hq ht hpt hP hFull i₀ R U
  have hTT := le_antisymm hUpper (hLower T)
  have hVal : (⨅ U : Est,rawEstimatorRisk U)=R.recoveryRadius := by
    letI : Nonempty Est := ⟨T⟩
    exact le_antisymm ((ciInf_le ⟨R.recoveryRadius,fun z ⟨U,hU⟩ => hU ▸ hLower U⟩ T).trans_eq hTT)
      (le_ciInf hLower)
  have hPair := exact_observation_pair_loss_maxima hp hq ht hpt hP hFull
    (R.witness 2) (R.maximal 2) i₀
  refine ⟨R,hVal,⟨J,hRight,hPositive,hBase,hLattice,?_,T,hT,hTT⟩,hPair.1,hPair.2,?_,?_⟩
  · intro ν _ hν
    obtain ⟨a,ha,_,hb⟩ := hJ ν hν
    exact ⟨a,ha,hb⟩
  · rw [observation_rank_one_iff]
    constructor
    · rintro ⟨U,hU⟩
      obtain ⟨i,j,he,hm⟩ := hPair.2.1
      have hEq : P i=P j := (hU i).symm.trans
        ((congrArg (fun z => (U z).1) (Subtype.ext he)).trans (hU j))
      rw [hEq,show overlapDistance (P j) (P j)=0 by simp [overlapDistance],Measure.real] at hm
      exact ((ENNReal.toReal_eq_zero_iff _).mp hm).resolve_right (measure_ne_top μ _)
    · intro hz
      have hE (i j : Y) (he : (P i).map q=(P j).map q) : P i=P j := by
        have hb := hPair.2.2 (show overlapDistance (P i) (P j)∈_ from ⟨i,j,he,rfl⟩)
        have hM := (domination_liftMass P hp μ hP i).trans (domination_liftMass P hp μ hP j).symm
        have h0 : 0≤overlapDistance (P i) (P j) :=
          sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top _ _) (show ((P i)⊓(P j)) univ≤(P i) univ
            from (show P i⊓P j≤P i from inf_le_left) univ))
        rw [Measure.real,hz,ENNReal.toReal_zero] at hb
        exact overlapDistance_eq_zero_same_mass _ _ hM (le_antisymm hb h0)
      let U : Est := fun v => ⟨P v.2.choose,⟨v.2.choose,rfl⟩⟩
      exact ⟨U,fun i => hE _ i (rawObservation (P:=P) (q:=q) i).2.choose_spec⟩
  · intro he
    exact rank_one_actual_observation_lattice hp hq ht hpt hP R (observation_rank_one_iff.mp he)

#print axioms printed_minimax_recovery
end MinimaxRecoveryEndpoint

end
end InvariantsAndUniversality.MeasureGeometry
