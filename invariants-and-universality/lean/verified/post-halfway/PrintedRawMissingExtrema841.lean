import PrintedRawMissingRecovery841

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology BigOperators
namespace InvariantsUniversality.Chapter8.MissingMass
noncomputable section

theorem same_common_exception {Y : Type*} {q : Tape→QuotientCarrier Y} {T : RawHitTest}
    {κ : Measure (QuotientCarrier Y)} {D : Set (QuotientCarrier Y)}
    (eq : ∀ᵐ r ∂fairHaar,SameModLaw κ (testImage q T r) D) :
    ∃ Z : Set Tape,MeasurableSet Z ∧ fairHaar Z=0 ∧
      ∀ r∉Z,∀ η : Measure (QuotientCarrier Y),η ≪ κ→SameModLaw η (testImage q T r) D := by
  let bad : Set Tape := {r | ¬SameModLaw κ (testImage q T r) D}
  have b0 : fairHaar bad=0 := ae_iff.mp eq
  refine ⟨toMeasurable fairHaar bad,measurableSet_toMeasurable _ _,by rw [measure_toMeasurable,b0],?_⟩
  intro r hr η ac
  have h : SameModLaw κ (testImage q T r) D :=
    not_not.mp (fun b=>hr (subset_toMeasurable _ _ b))
  exact h.absolutelyContinuous ac

theorem testScore_of_commonD {Y : Type*} (q : Tape→QuotientCarrier Y)
    (η : Measure (QuotientCarrier Y)) (T : RawHitTest) (D : Set (QuotientCarrier Y))
    (eq : ∀ᵐ r ∂fairHaar,SameModLaw η (testImage q T r) D) :
    testScore q η T=η D := by
  calc
    testScore q η T = ∫⁻ _r,η D ∂fairHaar := lintegral_congr_ae (eq.mono fun _ h=>h.measure_eq)
    _ = _ := by simp

theorem commonD_is_best_for_AC (ad : RawTapeDeterminacy) {Y : Type*}
    (q : Tape→QuotientCarrier Y) (κ : Measure (QuotientCarrier Y)) [IsFiniteMeasure κ]
    (T : RawHitTest) (best : ∀ U,testScore q κ U≤testScore q κ T)
    (D : Set (QuotientCarrier Y)) (eq : ∀ᵐ r ∂fairHaar,SameModLaw κ (testImage q T r) D)
    (η : Measure (QuotientCarrier Y)) (ac : η ≪ κ) :
    ∀ U,testScore q η U≤testScore q η T := by
  intro U
  rw [testScore_of_commonD q η T D (eq.mono fun _ h=>h.absolutelyContinuous ac)]
  apply fair_lintegral_bounded_ae (fun r=>η (testImage q U r))
  filter_upwards [tests_contained_mod_law ad q κ T best D eq U] with r h
  rw [←measure_sdiff_add_inter (testImage q U r) (quotient_measurable D),ac h,zero_add]
  exact measure_mono inter_subset_right

theorem compact_mass_max (ad : RawTapeDeterminacy) {Y : Type*}
    (q : Tape→QuotientCarrier Y) (κ R : Measure (QuotientCarrier Y)) [IsFiniteMeasure κ]
    (lr : LargestRepresented q κ R) :
    IsGreatest {s : ℝ | ∃ ρ : Measure Tape,IsFiniteMeasure ρ ∧
      (∀ K : Set Tape,IsCompact K→ρ K≤κ (q '' K)) ∧ ρ.real univ=s} (R.real univ) := by
  rcases lr with ⟨⟨ρ,fr,e⟩,l,g⟩
  let _ : IsFiniteMeasure ρ := fr
  constructor
  · refine ⟨ρ,fr,(raw_compact_quota_iff ad q κ ρ).mpr (e.symm ▸ l),?_⟩
    rw [←e,MeasureTheory.measureReal_def,MeasureTheory.measureReal_def,
      rawPush_apply q (rawTrace_of_tape_game ad q) ρ,preimage_univ]
  · rintro _ ⟨ν,fn,h,rfl⟩
    let _ : IsFiniteMeasure ν := fn
    have p := g _ ⟨ν,fn,rfl⟩ ((raw_compact_quota_iff ad q κ ν).mp h) univ
    let _ : IsFiniteMeasure R := isFiniteMeasure_of_le κ l
    apply ENNReal.toReal_mono (measure_ne_top R univ)
    rwa [rawPush_apply q (rawTrace_of_tape_game ad q) ν,preimage_univ] at p

def rawSetDistance {Y : Type*} (κ η : Measure (QuotientCarrier Y)) : ℝ :=
  ⨆ A : Set (QuotientCarrier Y),|κ.real A-η.real A|

theorem raw_distance_lower (ad : RawTapeDeterminacy) {Y : Type*}
    (q : Tape→QuotientCarrier Y) (count : ∀ y,(q⁻¹' {y}).Countable)
    (κ ν : Measure (QuotientCarrier Y)) [IsProbabilityMeasure κ] [IsProbabilityMeasure ν]
    (rep : RawRepresented q ν) (T : RawHitTest) (D : Set (QuotientCarrier Y))
    (eq : ∀ᵐ r ∂fairHaar,SameModLaw κ (testImage q T r) D) :
    κ.real D≤rawSetDistance κ ν := by
  obtain ⟨r,hr,h0⟩ := (eq.and (represented_raw_tests_null ad q count ν rep T)).exists
  have a : |κ.real (testImage q T r)-ν.real (testImage q T r)|=κ.real D := by
    unfold Measure.real
    change ν (testImage q T r)=0 at h0
    rw [hr.measure_eq,h0,ENNReal.toReal_zero,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg]
  rw [←a]
  have ub : BddAbove (range fun A : Set (QuotientCarrier Y)=>|κ.real A-ν.real A|) := by
    refine ⟨1,?_⟩
    rintro _ ⟨A,rfl⟩
    have k := (measureReal_mono (μ:=κ) (subset_univ A)).trans_eq probReal_univ
    have n := (measureReal_mono (μ:=ν) (subset_univ A)).trans_eq probReal_univ
    exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ:=κ) (s:=A)],
      by linarith [measureReal_nonneg (μ:=ν) (s:=A)]⟩
  exact le_ciSup ub _

theorem raw_distance_min (ad : RawTapeDeterminacy) {Y : Type*}
    (q : Tape→QuotientCarrier Y) (count : ∀ y,(q⁻¹' {y}).Countable)
    (κ : Measure (QuotientCarrier Y)) [IsProbabilityMeasure κ]
    (T : RawHitTest) (D : Set (QuotientCarrier Y))
    (eq : ∀ᵐ r ∂fairHaar,SameModLaw κ (testImage q T r) D)
    (rep : RawRepresented q (κ.restrict Dᶜ)) :
    IsLeast {x : ℝ | ∃ ν : Measure (QuotientCarrier Y), IsProbabilityMeasure ν ∧
      RawRepresented q ν ∧ rawSetDistance κ ν=x} (κ.real D) := by
  let R := κ.restrict Dᶜ
  let θ := κ.restrict D
  let fill := κ D • Measure.dirac (q (fun _=>false))
  let ν := R+fill
  have p : R+θ=κ := (add_comm _ _).trans (Measure.restrict_add_restrict_compl (quotient_measurable D))
  have tm : θ univ=κ D := Measure.restrict_apply_univ _
  have fm : fill univ=κ D := by simp [fill,Measure.smul_apply]
  let _ : IsFiniteMeasure fill := (Measure.dirac (q (fun _=>false))).smul_finite (measure_ne_top κ D)
  have rv : RawRepresented q ν := rawRepresented_add q (rawTrace_of_tape_game ad q) rep
    (rawRepresented_smul_of_finite q (rawTrace_of_tape_game ad q)
      (rawRepresented_dirac q (rawTrace_of_tape_game ad q) _) _ (measure_ne_top κ D))
  let pv : IsProbabilityMeasure ν := ⟨by
    change (R+fill) univ=1
    rw [Measure.add_apply,fm,←tm,←Measure.add_apply,p,measure_univ]⟩
  have upper : rawSetDistance κ ν≤κ.real D := by
    apply ciSup_le
    intro A
    have kt : θ.real A≤κ.real D := (measureReal_mono (subset_univ A)).trans_eq (congrArg ENNReal.toReal tm)
    have kf : fill.real A≤κ.real D := (measureReal_mono (subset_univ A)).trans_eq (congrArg ENNReal.toReal fm)
    rw [congrArg (fun μ : Measure (QuotientCarrier Y)=>μ.real A) p.symm,
      show ν=R+fill from rfl,measureReal_add_apply,measureReal_add_apply]
    exact abs_le.mpr ⟨by linarith [measureReal_nonneg (μ:=θ) (s:=A)],
      by linarith [measureReal_nonneg (μ:=fill) (s:=A)]⟩
  constructor
  · exact ⟨ν,pv,rv,upper.antisymm (raw_distance_lower ad q count κ ν rv T D eq)⟩
  · rintro _ ⟨μ,pp,rμ,rfl⟩
    let _ : IsProbabilityMeasure μ := pp
    exact raw_distance_lower ad q count κ μ rμ T D eq

def fairActorIntegral {Y : Type*} (κ : Measure (QuotientCarrier Y))
    (H : Set (Tape×QuotientCarrier Y)) : ℝ :=
  ∫ r,κ.real (vertical H r) ∂fairHaar

def fairClassIntegral {Y : Type*} (κ : Measure (QuotientCarrier Y))
    (H : Set (Tape×QuotientCarrier Y)) : ℝ :=
  ∫ y,fairHaar.real (horizontal H y) ∂κ

def fairIterateGap {Y : Type*} (κ : Measure (QuotientCarrier Y))
    (H : Set (Tape×QuotientCarrier Y)) : ℝ :=
  |fairActorIntegral κ H-fairClassIntegral κ H|

theorem fairActorIntegral_eq (ad : RawTapeDeterminacy) {Y : Type*}
    (κ : Measure (QuotientCarrier Y)) [IsFiniteMeasure κ] (H : Set (Tape×QuotientCarrier Y)) :
    fairActorIntegral κ H=(∫⁻ r,κ (vertical H r) ∂fairHaar).toReal :=
  integral_toReal (rawTapeDet_aemeasurable ad fairHaar _)
    (Eventually.of_forall fun _=>measure_lt_top _ _)

theorem fairClassIntegral_eq {Y : Type*} (κ : Measure (QuotientCarrier Y))
    (H : Set (Tape×QuotientCarrier Y)) :
    fairClassIntegral κ H=(∫⁻ y,fairHaar (horizontal H y) ∂κ).toReal := by
  refine integral_toReal (Measurable.aemeasurable (fun B _=>quotient_measurable ((fun y=>fairHaar (horizontal H y)) ⁻¹' B))) ?_
  exact Eventually.of_forall fun _=>measure_lt_top _ _

theorem fairActorIntegral_add (ad : RawTapeDeterminacy) {Y : Type*}
    (R S : Measure (QuotientCarrier Y)) [IsFiniteMeasure R] [IsFiniteMeasure S]
    (H : Set (Tape×QuotientCarrier Y)) :
    fairActorIntegral (R+S) H=fairActorIntegral R H+fairActorIntegral S H := by
  have finite (η : Measure (QuotientCarrier Y)) [IsFiniteMeasure η] :
      (∫⁻ r,η (vertical H r) ∂fairHaar)≠∞ :=
    ne_top_of_le_ne_top (measure_ne_top η univ) (fair_lintegral_bounded _ fun _=>measure_mono (subset_univ _))
  rw [fairActorIntegral_eq ad,fairActorIntegral_eq ad,fairActorIntegral_eq ad]
  simp only [Measure.add_apply]
  rw [lintegral_add_left' (rawTapeDet_aemeasurable ad fairHaar (fun r=>R (vertical H r))),
    ENNReal.toReal_add (finite R) (finite S)]

theorem fairClassIntegral_add {Y : Type*}
    (R S : Measure (QuotientCarrier Y)) [IsFiniteMeasure R] [IsFiniteMeasure S]
    (H : Set (Tape×QuotientCarrier Y)) :
    fairClassIntegral (R+S) H=fairClassIntegral R H+fairClassIntegral S H := by
  have finite (η : Measure (QuotientCarrier Y)) [IsFiniteMeasure η] :
      (∫⁻ y,fairHaar (horizontal H y) ∂η)≠∞ :=
    ne_top_of_le_ne_top (measure_ne_top η univ) ((lintegral_mono (g:=fun _=>1) fun y=>(measure_mono (μ:=fairHaar)
      (subset_univ (horizontal H y))).trans_eq measure_univ).trans_eq (by simp))
  rw [fairClassIntegral_eq,fairClassIntegral_eq,fairClassIntegral_eq,lintegral_add_measure,
    ENNReal.toReal_add (finite R) (finite S)]

theorem raw_iterated_gap_bound (ad : RawTapeDeterminacy) {Y : Type*}
    (q : Tape→QuotientCarrier Y) (κ : Measure (QuotientCarrier Y)) [IsFiniteMeasure κ]
    (D : Set (QuotientCarrier Y)) (rep : RawRepresented q (κ.restrict Dᶜ))
    (H : Set (Tape×QuotientCarrier Y)) : fairIterateGap κ H≤κ.real D := by
  let R := κ.restrict Dᶜ
  let S := κ.restrict D
  have p : κ=R+S := ((add_comm _ _).trans (Measure.restrict_add_restrict_compl (quotient_measurable D))).symm
  have er : fairActorIntegral R H=fairClassIntegral R H := by
    rw [fairActorIntegral_eq ad,fairClassIntegral_eq,represented_fubini ad q R rep H]
  have boundA : fairActorIntegral S H≤κ.real D := by
    rw [fairActorIntegral_eq ad,←measureReal_restrict_apply_univ]
    exact ENNReal.toReal_mono (measure_ne_top S univ)
      (fair_lintegral_bounded _ (fun _=>measure_mono (subset_univ _)))
  have boundC : fairClassIntegral S H≤κ.real D := by
    rw [fairClassIntegral_eq,←measureReal_restrict_apply_univ]
    exact ENNReal.toReal_mono (measure_ne_top S univ)
      ((lintegral_mono (g:=fun _=>1) fun y=>(measure_mono (μ:=fairHaar)
      (subset_univ (horizontal H y))).trans_eq measure_univ).trans_eq (by simp [S]))
  have posA : 0≤fairActorIntegral S H := by rw [fairActorIntegral_eq ad]; exact ENNReal.toReal_nonneg
  have posC : 0≤fairClassIntegral S H := by rw [fairClassIntegral_eq]; exact ENNReal.toReal_nonneg
  unfold fairIterateGap
  rw [congrArg (fun μ=>fairActorIntegral μ H) p,congrArg (fun μ=>fairClassIntegral μ H) p,
    fairActorIntegral_add ad,fairClassIntegral_add,er]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem raw_iterated_gap_max (ad : RawTapeDeterminacy) {Y : Type*}
    (q : Tape→QuotientCarrier Y) (count : ∀ y,(q⁻¹' {y}).Countable)
    (κ : Measure (QuotientCarrier Y)) [IsFiniteMeasure κ]
    (T : RawHitTest) (D : Set (QuotientCarrier Y))
    (eq : ∀ᵐ r ∂fairHaar,SameModLaw κ (testImage q T r) D)
    (rep : RawRepresented q (κ.restrict Dᶜ)) :
    IsGreatest (range (fairIterateGap κ)) (κ.real D) := by
  constructor
  · let H : Set (Tape×QuotientCarrier Y) := {z | z.2∈testImage q T z.1}
    have v : fairActorIntegral κ H=κ.real D := by
      rw [fairActorIntegral_eq ad]
      exact congrArg ENNReal.toReal (testScore_of_commonD q κ T D eq)
    have h : fairClassIntegral κ H=0 := by
      rw [fairClassIntegral_eq]
      have hn (y) : fairHaar (horizontal H y)=0 := testImage_each_class_null q count T y
      simp only [hn,lintegral_zero,ENNReal.toReal_zero]
    exact ⟨H,by rw [fairIterateGap,v,h,sub_zero,abs_of_nonneg measureReal_nonneg]⟩
  · rintro _ ⟨H,rfl⟩
    exact raw_iterated_gap_bound ad q κ D rep H

theorem printed_test_score_is_actual_integral (ad : RawTapeDeterminacy) {Y : Type*}
    (q : Tape→QuotientCarrier Y) (κ : Measure (QuotientCarrier Y)) [IsFiniteMeasure κ]
    (T : RawHitTest) : (∫ r,κ.real (q '' vertical T.carrier r) ∂fairHaar)=(testScore q κ T).toReal :=
  integral_toReal (rawTapeDet_aemeasurable ad fairHaar _)
    (Eventually.of_forall fun _=>measure_lt_top _ _)

#print axioms same_common_exception
#print axioms compact_mass_max
#print axioms raw_distance_min
#print axioms raw_iterated_gap_max
#print axioms printed_test_score_is_actual_integral
end
end InvariantsUniversality.Chapter8.MissingMass
