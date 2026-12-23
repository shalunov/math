module
public import PrintedOddsSubgroupCriterion
import all PrintedOddsSubgroupCriterion
import all MetricDecoding

public section
open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section

section OddsForcedOnlyCarrier
universe us uo uy ub
variable {S : Type us} {Ω : Type uo} {Y : Type uy} {B : Type ub}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y→Measure S} {T : Y→Measure Ω} {p : S→B} {q : Ω→B} {μ : Measure B}
variable [IsFiniteMeasure μ] [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)] [Nonempty Y]
open InvariantsAndUniversality.StatisticalExperiments
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1400000

theorem oddsLatticeExtension_sub {F : PositiveBandArrow P T} (hF : OddsLatticeExtension F)
    (u v : Measure S) [IsFiniteMeasure u] [IsFiniteMeasure v]
    (hu : CountablyGeneratedAC P u) (hv : CountablyGeneratedAC P v) :
    F.map (u-v)=F.map u-F.map v := by
  let x : signedGeneratedBand P := ⟨u.toSignedMeasure,signed_toSignedMeasure_mem P u hu⟩
  let y : signedGeneratedBand P := ⟨v.toSignedMeasure,signed_toSignedMeasure_mem P v hv⟩
  letI := F.finite u hu
  letI := F.finite v hv
  have h := (hF.jordan (x-y)).1
  have hU : (F.toSignedLinear x).1=(F.map u).toSignedMeasure := F.signedVal_positive u hu
  have hV : (F.toSignedLinear y).1=(F.map v).toSignedMeasure := F.signedVal_positive v hv
  let L : signedGeneratedBand P→ₗ[ℝ] signedGeneratedBand T := F.toSignedLinear
  have hLs : L (x-y)=L x-L y := map_sub L x y
  have hSub : (F.toSignedLinear (x-y)).1=(F.toSignedLinear x).1-(F.toSignedLinear y).1 :=
    congrArg (fun t : signedGeneratedBand T=>t.1) hLs
  change (F.toSignedLinear (x-y)).1.toJordanDecomposition.posPart =
    F.map ((u.toSignedMeasure-v.toSignedMeasure).toJordanDecomposition.posPart) at h
  rw [hSub,hU,hV,Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart] at h
  have he : (u.toSignedMeasure-v.toSignedMeasure).toJordanDecomposition.posPart=u-v := by
    rw [Measure.toJordanDecomposition_toSignedMeasure_sub,
      Measure.jordanDecompositionOfToSignedMeasureSub_posPart]
  exact (finiteDecoder_congr (D:=F.map) _ _ he.symm).trans h.symm

theorem oddsMeasure_sub_agree_off {W : Type*} [MeasurableSpace W]
    (u v : Measure W) {C : Set W} (hC : MeasurableSet C)
    (h : u.restrict Cᶜ=v.restrict Cᶜ) : u-v=u.restrict C-v.restrict C := by
  calc
    _ = (u-v).restrict C+(u-v).restrict Cᶜ := (Measure.restrict_add_restrict_compl hC).symm
    _ = _ := by
      rw [Measure.restrict_sub_eq_restrict_sub_restrict hC,
        Measure.restrict_sub_eq_restrict_sub_restrict hC.compl,h,Measure.sub_self,add_zero]

theorem oddsRow_sub_mapped_carried {F : PositiveBandArrow P T} (hF : OddsLatticeExtension F)
    (hq : Measurable q) (hM : MarkedBasePasting P T p q)
    {C : Set B} (hC : MeasurableSet C) {i j : Y}
    (he : P i=(P i).restrict (p ⁻¹' C)+(P j).restrict (p ⁻¹' Cᶜ)) :
    F.map (P i-P j) ((q ⁻¹' C)ᶜ)=0 := by
  rw [oddsLatticeExtension_sub hF _ _ (CountablyGeneratedAC.generator P i)
    (CountablyGeneratedAC.generator P j),hF.row,hF.row]
  have hf := hM C hC i j i he
  apply Measure.sub_apply_eq_zero_of_restrict_le_restrict _ (hq hC).compl
  rw [hf,preimage_compl,Measure.restrict_add,Measure.restrict_restrict (hq hC).compl,compl_inter_self,
    Measure.restrict_empty,zero_add,Measure.restrict_restrict (hq hC).compl,inter_self]

theorem oddsMeasure_singular_sub {W : Type*} [MeasurableSpace W]
    {u v : Measure W} (h : u⟂ₘv) : u-v=u := by
  have e := Measure.add_sub_of_mutuallySingular (ν:=0) h
  simpa only [Measure.zero_sub,add_zero] using e.symm

theorem oddsBranching_restricted_row (hp : Measurable p) (hq : Measurable q)
    (hP : ∀ i,(P i).map p=μ) (hQ : ∀ i,(T i).map q=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (hM : MarkedBasePasting P T p q)
    {F : PositiveBandArrow P T} (hF : OddsLatticeExtension F)
    {C : Set B} (hC : MeasurableSet C) {e f : Y}
    (hSing : (P e).restrict (p ⁻¹' C)⟂ₘ(P f).restrict (p ⁻¹' C))
    (i : Y) :
    F.map ((P i).restrict (p ⁻¹' C))=(T i).restrict (q ⁻¹' C) := by
  let A := p ⁻¹' C
  let U := q ⁻¹' C
  have hA : MeasurableSet A := hp hC
  have hU : MeasurableSet U := hq hC
  have hPaste := generatedComplete_implies_paste P hp μ hP hFull
  have hStep (j k : Y) : ∃ z : Y, P z=(P j).restrict A+(P k).restrict Aᶜ := by
    exact hPaste A ⟨C,hC,rfl⟩ j k
  have hDiff {j k z : Y} (h : P z=(P j).restrict A+(P k).restrict Aᶜ) :
      (P z-P k = (P j).restrict A-(P k).restrict A) ∧ F.map (P z-P k) Uᶜ=0 := by
    have hOn : (P z).restrict A=(P j).restrict A := by
      rw [h,Measure.restrict_add,Measure.restrict_restrict hA,inter_self,
        Measure.restrict_restrict hA,inter_compl_self,Measure.restrict_empty,add_zero]
    have hOff : (P z).restrict Aᶜ=(P k).restrict Aᶜ := by
      rw [h,Measure.restrict_add,Measure.restrict_restrict hA.compl,compl_inter_self,
        Measure.restrict_empty,Measure.restrict_restrict hA.compl,inter_self,zero_add]
    refine ⟨(oddsMeasure_sub_agree_off (P z) (P k) hA hOff).trans (by rw [hOn]),?_⟩
    exact oddsRow_sub_mapped_carried hF hq hM hC (h.trans
      (congrArg (fun u : Measure S=>u+(P k).restrict Aᶜ) hOn.symm))
  obtain ⟨z,hz⟩ := hStep f e
  obtain ⟨hDiff₁,hNull₁⟩ := hDiff hz
  rw [oddsMeasure_singular_sub hSing.symm] at hDiff₁
  have hNullF : F.map ((P f).restrict A) Uᶜ=0 := by
    exact (congrArg (fun a : Measure Ω=>a Uᶜ)
      (finiteDecoder_congr (D:=F.map) _ _ hDiff₁)).symm.trans hNull₁
  obtain ⟨w,hw⟩ := hStep i f
  obtain ⟨hDiff₂,hNull₂⟩ := hDiff hw
  have hle : (P i).restrict A≤(P w-P f)+(P f).restrict A := by
    rw [hDiff₂]
    exact (Measure.sub_le_iff_le_add).mp le_rfl
  have hNull : F.map ((P i).restrict A) Uᶜ=0 := by
    have hh := (F.le_map hle) Uᶜ
    rw [F.add,Measure.add_apply,hNull₂,hNullF,add_zero] at hh
    exact le_antisymm hh zero_le
  have hb : F.map ((P i).restrict A)≤T i := (F.le_map Measure.restrict_le_self).trans_eq (hF.row i)
  have hB : CountablyGeneratedAC P ((P i).restrict A) := (CountablyGeneratedAC.generator P i).mono Measure.restrict_le_self
  letI := F.finite ((P i).restrict A) hB
  apply Measure.eq_of_le_of_measure_univ_eq _ ?_
  · have he := Measure.restrict_eq_self_of_ae_mem (μ:=F.map ((P i).restrict A)) (by rwa [ae_iff])
    exact he ▸ Measure.restrict_mono Subset.rfl hb
  · rw [hF.arrow_mass _ hB,Measure.restrict_apply_univ,Measure.restrict_apply_univ]
    rw [←Measure.map_apply hp hC,←Measure.map_apply hq hC,hP,hQ]

#print axioms oddsLatticeExtension_sub
#print axioms oddsBranching_restricted_row
end OddsForcedOnlyCarrier

section OddsForcedOnlyAssembly
universe us uo uy ub
variable {S : Type us} {Ω : Type uo} {Y : Type uy} {B : Type ub}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y→Measure S} {T : Y→Measure Ω} {p : S→B} {q : Ω→B} {μ : Measure B}
variable [IsFiniteMeasure μ] [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)] [Nonempty Y]
open InvariantsAndUniversality.StatisticalExperiments
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000

def OddsPreservesForcedBase (F : PositiveBandArrow P T) (p : S→B) (q : Ω→B) : Prop :=
  ∀ A : Set B,MeasurableSet A→UniformForcedTrace P p A→
    ∀ (u : Measure S) [IsFiniteMeasure u],CountablyGeneratedAC P u→
      u.restrict (p ⁻¹' A)=u→(F.map u).map q=u.map p

theorem oddsBranching_restriction_carried (hp : Measurable p) (hq : Measurable q)
    (hP : ∀ i,(P i).map p=μ) (hQ : ∀ i,(T i).map q=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (hM : MarkedBasePasting P T p q)
    {F : PositiveBandArrow P T} (hF : OddsLatticeExtension F)
    {C : Set B} (hC : MeasurableSet C) {e f : Y}
    (hSing : (P e).restrict (p ⁻¹' C)⟂ₘ(P f).restrict (p ⁻¹' C))
    (u : Measure S) [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u) :
    F.map (u.restrict (p ⁻¹' C)) ((q ⁻¹' C)ᶜ)=0 := by
  obtain ⟨j,hj⟩ := fair_exists_dominating_nominal hp hP hFull u hu
  have hNom := oddsBranching_restricted_row hp hq hP hQ hFull hM hF hC hSing j
  have h := oddsArrow_map_ac F hF.arrow_mass
    ((CountablyGeneratedAC.generator P j).mono (Measure.restrict_le_self (s:=p ⁻¹' C)))
    (hj.restrict (p ⁻¹' C))
  rw [hNom] at h
  exact h (by rw [Measure.restrict_apply (hq hC).compl,compl_inter_self,measure_empty])

theorem oddsBranching_positive_base (hp : Measurable p) (hq : Measurable q)
    (hP : ∀ i,(P i).map p=μ) (hQ : ∀ i,(T i).map q=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (hM : MarkedBasePasting P T p q)
    {F : PositiveBandArrow P T} (hF : OddsLatticeExtension F)
    {A : Set B} (hA : MeasurableSet A) {e f : Y}
    (hSing : (P e).restrict (p ⁻¹' A)⟂ₘ(P f).restrict (p ⁻¹' A))
    (u : Measure S) [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u)
    (huA : u.restrict (p ⁻¹' A)=u) :
    (F.map u).map q=u.map p := by
  have hSing' {C : Set B} (hC : MeasurableSet C) (hCA : C⊆A) :
      (P e).restrict (p ⁻¹' C)⟂ₘ(P f).restrict (p ⁻¹' C) :=
    hSing.mono (Measure.restrict_mono (preimage_mono hCA) le_rfl)
      (Measure.restrict_mono (preimage_mono hCA) le_rfl)
  have hCarried {C : Set B} (hC : MeasurableSet C) :
      F.map (u.restrict (p ⁻¹' C)) ((q ⁻¹' C)ᶜ)=0 := by
    have h := oddsBranching_restriction_carried hp hq hP hQ hFull hM hF (hC.inter hA)
      (hSing' (hC.inter hA) inter_subset_right) u hu
    have he : u.restrict (p ⁻¹' (C∩A))=u.restrict (p ⁻¹' C) := by
      rw [preimage_inter,←Measure.restrict_restrict (hp hC),huA]
    rw [finiteDecoder_congr (D:=F.map) _ _ he] at h
    apply measure_mono_null _ h
    exact compl_subset_compl.mpr (preimage_mono (inter_subset_left : C∩A⊆C))
  ext C hC
  rw [Measure.map_apply hp hC,Measure.map_apply hq hC]
  let A₁ := p ⁻¹' C
  let U := q ⁻¹' C
  let v := u.restrict A₁
  let w := u.restrict A₁ᶜ
  have hv : CountablyGeneratedAC P v := hu.mono Measure.restrict_le_self
  have hw : CountablyGeneratedAC P w := hu.mono Measure.restrict_le_self
  letI := F.finite v hv
  letI := F.finite w hw
  have hV : F.map v Uᶜ=0 := hCarried hC
  have hW : F.map w U=0 := by simpa only [preimage_compl,compl_compl] using hCarried hC.compl
  have hMass : F.map v U=v univ := by
    calc
      F.map v U = F.map v U+F.map v Uᶜ := by rw [hV,add_zero]
      _ = F.map v univ := measure_add_measure_compl (hq hC)
      _ = v univ := hF.arrow_mass _ hv
  have hu' : v+w=u := Measure.restrict_add_restrict_compl (hp hC)
  have hOut := (finiteDecoder_congr (D:=F.map) _ _ hu').symm.trans (F.add v w)
  change (F.map u) U=u A₁
  rw [hOut,Measure.add_apply,hW,add_zero]
  exact hMass.trans (Measure.restrict_apply_univ _)

theorem oddsForcedOnly_implies_marked (hp : Measurable p) (hq : Measurable q)
    (hP : ∀ i,(P i).map p=μ) (hQ : ∀ i,(T i).map q=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (hM : MarkedBasePasting P T p q)
    (hT : ∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j))
    {F : PositiveBandArrow P T} (hF : OddsLatticeExtension F)
    (hForced : OddsPreservesForcedBase F p q) :
    SignedBandMapBase F.toSignedLinear p q := by
  obtain ⟨_,_,E,j,_,_,_,_,_,_,_,hPres,_⟩ :=
    metricDecodingMarked.{us,uo,ub,uy,uy,uy} P T hp hq μ hP hQ hFull hM hT
  obtain ⟨J,_,hA,_,hTrace,⟨r,s,hr,hs,hR⟩,_,_,_,_,_,_⟩ := hPres
  let A := ⋃ i : J,availabilityCross P p μ i.1
  obtain ⟨e,he⟩ := oddsComplete_partialRow hp hP hFull hA hr
  obtain ⟨f,hf⟩ := oddsComplete_partialRow hp hP hFull hA hs
  have hSing : (P e).restrict (p ⁻¹' A)⟂ₘ(P f).restrict (p ⁻¹' A) := by rw [he,hf]; exact hR
  apply F.toSignedLinear_base hq hp
  intro u _ hu
  let v := u.restrict (p ⁻¹' A)
  let w := u.restrict (p ⁻¹' Aᶜ)
  have hv : CountablyGeneratedAC P v := hu.mono Measure.restrict_le_self
  have hw : CountablyGeneratedAC P w := hu.mono Measure.restrict_le_self
  have hvA : v.restrict (p ⁻¹' A)=v := Measure.restrict_restrict_of_subset subset_rfl
  have hwA : w.restrict (p ⁻¹' Aᶜ)=w := Measure.restrict_restrict_of_subset subset_rfl
  have hvb := oddsBranching_positive_base hp hq hP hQ hFull hM hF hA hSing v hv hvA
  have hwb := hForced Aᶜ hA.compl hTrace w hw hwA
  have hu' : v+w=u := Measure.restrict_add_restrict_compl (hp hA)
  rw [(finiteDecoder_congr (D:=F.map) _ _ hu').symm,F.add,Measure.map_add _ _ hq,hvb,hwb,
    ←Measure.map_add _ _ hp,hu']

#print axioms oddsBranching_positive_base
#print axioms oddsForcedOnly_implies_marked
end OddsForcedOnlyAssembly

section PrintedOddsForcedOnly
universe us uo uy ub
variable {S : Type us} {Ω : Type uo} {Y : Type uy} {B : Type ub}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y→Measure S} {T : Y→Measure Ω} {p : S→B} {q : Ω→B} {μ : Measure B}
variable [IsFiniteMeasure μ] [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)] [Nonempty Y]
open InvariantsAndUniversality.StatisticalExperiments
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

theorem oddsMarked_implies_preservesForced (hp : Measurable p) (hq : Measurable q)
    {F : PositiveBandArrow P T} (hF : SignedBandMapBase F.toSignedLinear p q) :
    OddsPreservesForcedBase F p q := by
  intro _ _ _ u _ hu _
  letI := F.finite u hu
  ext C hC
  rw [Measure.map_apply hp hC,Measure.map_apply hq hC]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have h := hF ⟨u.toSignedMeasure,signed_toSignedMeasure_mem P u hu⟩ C hC
  change F.signedVal ⟨u.toSignedMeasure,signed_toSignedMeasure_mem P u hu⟩ (q ⁻¹' C)=
    u.toSignedMeasure (p ⁻¹' C) at h
  rw [F.signedVal_positive u hu] at h
  simpa only [PositiveBandArrow.asSigned,Measure.toSignedMeasure_apply_measurable (hp hC),
    Measure.toSignedMeasure_apply_measurable (hq hC),measureReal_def] using h

def OddsMarkedForcedOnlyExtension (P : Y→Measure S) (T : Y→Measure Ω)
    [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)] (p : S→B) (q : Ω→B) : Prop :=
  ∃ (D : MarkedBandPositiveDecoder P T p q) (F : PositiveBandArrow P T),
    FairExactSameAmbientSection D.toArrow F ∧ SignedBandMapBase F.toSignedLinear p q ∧
    ∀ E : PositiveBandArrow P T,OddsLatticeExtension E→OddsPreservesForcedBase E p q→
      E.toSignedLinear=F.toSignedLinear

theorem oddsMarked_forcedOnly_extension_iff (hp : Measurable p) (hq : Measurable q)
    (hP : ∀ i,(P i).map p=μ) (hQ : ∀ i,(T i).map q=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (hM : MarkedBasePasting P T p q)
    (hT : ∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j)) :
    OddsMarkedForcedOnlyExtension P T p q ↔ OddsMarkedCanonicalExtension P T p q := by
  constructor
  · rintro ⟨D,F,hF,hFb,hU⟩
    exact ⟨D,F,hF,hFb,fun E hE hEb=>hU E hE (oddsMarked_implies_preservesForced hp hq hEb)⟩
  · rintro ⟨D,F,hF,hFb,hU⟩
    exact ⟨D,F,hF,hFb,fun E hE hEb=>hU E hE (oddsForcedOnly_implies_marked hp hq hP hQ hFull hM hT hE hEb)⟩

theorem printedOdds_marked_forcedOnly_four_way (hp : Measurable p) (hq : Measurable q)
    (hP : ∀ y,(P y).map p=μ) (hQ : ∀ y,(T y).map q=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (hMarked : MarkedBasePasting P T p q)
    (hT : ∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j)) :
    (OddsTwoAndThree (P:=P) (T:=T) ↔ OddsNominalAffine P T) ∧
    (OddsNominalAffine P T ↔ OddsMarkedForcedOnlyExtension P T p q) ∧
    (OddsMarkedForcedOnlyExtension P T p q ↔ OddsInformationEquiv (P:=P) (T:=T)) ∧
    (OddsInformationEquiv (P:=P) (T:=T) ↔ ∀ c : ℝ≥0,0<c→ExactOddsTest P T c) := by
  rw [oddsMarked_forcedOnly_extension_iff hp hq hP hQ hFull hMarked hT]
  exact printedOdds_marked_four_way hp hq hP hQ hFull hMarked hT

theorem printedOdds_marked_multiplicative_forcedOnly (Scales : Set OddsPositive)
    (hDense : Dense (oddsMultiplicativeGenerated Scales))
    (hp : Measurable p) (hq : Measurable q)
    (hP : ∀ y,(P y).map p=μ) (hQ : ∀ y,(T y).map q=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (hMarked : MarkedBasePasting P T p q)
    (hT : ∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j))
    (hTest : ∀ a∈Scales,ExactOddsTest P T (oddsPhysicalNN a)) :
    OddsMarkedForcedOnlyExtension P T p q := by
  rw [oddsMarked_forcedOnly_extension_iff hp hq hP hQ hFull hMarked hT]
  exact printedOdds_marked_multiplicative Scales hDense hp hq hP hQ hFull hMarked hT hTest

#print axioms printedOdds_marked_forcedOnly_four_way
#print axioms printedOdds_marked_multiplicative_forcedOnly
end PrintedOddsForcedOnly

section OddsForcedOnlyCriterion
open InvariantsAndUniversality.StatisticalExperiments
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

def OddsTestsForceMarkedForcedOnly (Scales : Set OddsPositive) : Prop :=
  ∀ (X Ω B Y : Type) [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B] [Nonempty Y]
    (P : Y→Measure X) (T : Y→Measure Ω) [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
    (p : X→B) (q : Ω→B) (μ : Measure B) [IsFiniteMeasure μ],
    Measurable p→Measurable q→(∀ i,(P i).map p=μ)→(∀ i,(T i).map q=μ)→
    GeneratedCompleteLiftFamily P p μ→MarkedBasePasting P T p q→
    (∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j))→
    (∀ a∈Scales,ExactOddsTest P T (oddsPhysicalNN a))→ OddsMarkedForcedOnlyExtension P T p q

theorem oddsForceMarked_forcedOnly_iff (Scales : Set OddsPositive) :
    OddsTestsForceMarkedForcedOnly Scales ↔ OddsTestsForceMarked Scales := by
  constructor
  · intro h X Ω B Y _ _ _ _ P T _ _ p q μ _ hp hq hP hQ hFull hM hTV ht
    exact (oddsMarked_forcedOnly_extension_iff hp hq hP hQ hFull hM hTV).mp
      (h X Ω B Y P T p q μ hp hq hP hQ hFull hM hTV ht)
  · intro h X Ω B Y _ _ _ _ P T _ _ p q μ _ hp hq hP hQ hFull hM hTV ht
    exact (oddsMarked_forcedOnly_extension_iff hp hq hP hQ hFull hM hTV).mpr
      (h X Ω B Y P T p q μ hp hq hP hQ hFull hM hTV ht)

theorem printed_odds_subgroup_criterion_forcedOnly (Scales : Set OddsPositive) :
    (OddsTestsForceUnmarked Scales ∧ OddsTestsForceMarkedForcedOnly Scales) ↔
    Dense (oddsMultiplicativeGenerated Scales) := by
  rw [oddsForceMarked_forcedOnly_iff,printed_odds_subgroup_criterion]

theorem printed_odds_one_scale_fails_forcedOnly (a : OddsPositive) :
    ¬ (OddsTestsForceUnmarked {a} ∧ OddsTestsForceMarkedForcedOnly {a}) := by
  rw [oddsForceMarked_forcedOnly_iff]
  exact printed_odds_single_scale_never_forces a

#print axioms printed_odds_subgroup_criterion_forcedOnly
#print axioms printed_odds_one_scale_fails_forcedOnly
end OddsForcedOnlyCriterion

end
end InvariantsAndUniversality.MeasureGeometry
