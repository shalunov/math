
module
public import MomentAssignment
import all MomentAssignment
public import PurificationSequences
import all PurificationGeometry
import all PurificationSequences
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dual.Lemmas
public section
open MeasureTheory Set Filter Function Topology TopologicalSpace
open InvariantsAndUniversality.MeasureExtensions
open scoped ENNReal NNReal BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 700000

section Availability
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

/-- Exact A_d=A expressed without representatives of base equivalence classes:
every trace-availability set also satisfies full conditional availability. -/
def FullTraceAvailability (P : Y→Measure S) (p : S→X) (μ : Measure X) : Prop :=
    ∀ (C : Set S), MeasurableSet C → ∀ A,
      ConditionalAvailability (traceLift P p) p μ C A →
      ConditionalAvailability P p μ C A

include hp hP in
theorem fullTraceAvailability_iff_null :
    FullTraceAvailability P p μ ↔ ∀ i, TraceNullLaw P p (P i) := by
  constructor
  · intro H i C hC
    obtain ⟨A,hA⟩ := conditionalAvailability_exists (traceLift P p) hp μ (fun e => hP e.1) hC.1
    obtain ⟨ρ,hρ,hCarr⟩ := hA.realize
    have hZ : ρ C=0 := traceBand_traceNullLaw ρ hρ.1 C hC
    have h0 : ρ=0 := Measure.measure_univ_eq_zero.mp (by
      rw [← measure_add_measure_compl hC.1,hZ,hCarr,zero_add])
    have hM : μ.restrict A=0 := by rw [← hρ.2,h0,Measure.map_zero]
    have hu := ((H C hC.1 A hA).upper i) univ
    rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ,
      hM] at hu
    exact nonpos_iff_eq_zero.mp (by simpa using hu)
  · intro H C hC A hA
    refine ⟨hA.measurable,fun i => ?_,?_⟩
    · let γ := ((P i).restrict C).map p
      have hz : γ Aᶜ=0 := by
        unfold γ
        rw [Measure.map_apply hp hA.measurable.compl,Measure.restrict_apply (hp hA.measurable.compl),
          preimage_compl,inter_comm,← Set.sdiff_eq]
        exact H i _ (traceAvailability_complement_is_null hp hC hA)
      have he := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hz)
      change γ≤μ.restrict A
      rw [← he]
      exact Measure.restrict_mono_measure ((Measure.map_mono Measure.restrict_le_self hp).trans_eq (hP i)) A
    · obtain ⟨ρ,hρ,hC⟩ := hA.realize
      exact ⟨ρ,⟨hρ.1.of_generators (fun i => CountablyGeneratedAC.generator P i.1),hρ.2⟩,hC⟩

abbrev SupportedLifts (P : Y→Measure S) (T : Set S) := {i : Y // P i Tᶜ=0}

def supportedLiftLaw (P : Y→Measure S) (T : Set S) (i : SupportedLifts P T) : Measure S := P i.1

instance (T : Set S) (i : SupportedLifts P T) : IsFiniteMeasure (supportedLiftLaw P T i) :=
  inferInstanceAs (IsFiniteMeasure (P i.1))

include hFull in
theorem supportedLiftLaw_complete (T : Set S) (hT : MeasurableSet T) :
    GeneratedCompleteLiftFamily (supportedLiftLaw P T) p μ := by
  intro ρ _ hρ hm
  obtain ⟨i,hi⟩ := hFull ρ
    (hρ.of_generators (fun j => CountablyGeneratedAC.generator P j.1)) hm
  have hz : ρ Tᶜ=0 := by
    obtain ⟨J,hJ,hAC⟩ := hρ
    have hnull : (Measure.sum (fun j : J => supportedLiftLaw P T j.1)) Tᶜ=0 := by
      rw [Measure.sum_apply _ hT.compl,ENNReal.tsum_eq_zero]
      exact fun j => j.1.2
    exact hAC hnull
  exact ⟨⟨i,hi ▸ hz⟩,hi⟩

include hp hP hFull in
theorem supportedLiftLaw_original_trace_exists
    (e₀ : TraceLiftIndex P p) (H : ∀ i, TraceNullLaw P p (P i))
    (T : Set S) (hT : MeasurableSet T) (i₀ : SupportedLifts P T) :
    ∃ d : TraceLiftIndex P p, P d.1 Tᶜ=0 := by
  obtain ⟨A,hA,d,hd⟩ := traceAvailability_extreme_attains hp hP hFull e₀ hT
  have hz : (P i₀.1).restrict T=P i₀.1 :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr i₀.2)
  have hA' := (fullTraceAvailability_iff_null hp hP).2 H T hT A hA
  have h₁ := hA'.upper i₀.1
  rw [hz,hP] at h₁
  have hm : μ.restrict A=μ := le_antisymm Measure.restrict_le_self h₁
  have hd' : ((P d.1).restrict T).map p=(P d.1).map p := by rw [hd,hm,hP]
  have he : (P d.1).restrict T univ=P d.1 univ := by
    have hh := congrArg (fun v : Measure X => v univ) hd'
    simpa only [Measure.map_apply hp MeasurableSet.univ,preimage_univ] using hh
  have hR := Measure.eq_of_le_of_measure_univ_eq Measure.restrict_le_self he
  refine ⟨d,?_⟩
  calc
    P d.1 Tᶜ = ((P d.1).restrict T) Tᶜ := congrArg (fun v : Measure S => v Tᶜ) hR.symm
    _ = 0 := by rw [Measure.restrict_apply hT.compl,compl_inter_self,measure_empty]

theorem trace_exists_of_fullTraceNull
    (H : ∀ i, TraceNullLaw P p (P i)) (i : Y) : Nonempty (TraceLiftIndex P p) := by
  classical
  by_cases h : P i=0
  · refine ⟨⟨i,fun C _ => ⟨∅,MeasurableSet.empty,?_⟩⟩⟩
    rw [h]
    exact ae_iff.mpr (by simp)
  · by_contra! hn
    have hU : TraceNullEvent P p (univ : Set S) :=
      ⟨MeasurableSet.univ,fun e => (hn.false e).elim⟩
    exact h (Measure.measure_univ_eq_zero.mp (H i _ hU))

include hp hP hFull in
/-- On a measurable support for which a full lift exists, full
availability survives cutting down to lifts carried by that support. -/
theorem supportedLiftLaw_traceNull
    (e₀ : TraceLiftIndex P p) (H : ∀ i, TraceNullLaw P p (P i))
    (T : Set S) (hT : MeasurableSet T) (i₀ : SupportedLifts P T) :
    ∀ i, TraceNullLaw (supportedLiftLaw P T) p (supportedLiftLaw P T i) := by
  classical
  have hFullTP := supportedLiftLaw_original_trace_exists hp hP hFull e₀ H T hT i₀
  obtain ⟨d,hd⟩ := hFullTP
  intro i C hC
  suffices hkill : P i.1 (C∩T)=0 by
    have hz : (P i.1).restrict T=P i.1 :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr i.2)
    change P i.1 C=0
    rw [← hz,Measure.restrict_apply hC.1]
    exact hkill
  apply H i.1
  refine ⟨hC.1.inter hT,fun e => ?_⟩
  obtain ⟨U,hU,heU⟩ := e.2 T hT
  let v := (P e.1).restrict (p ⁻¹' U)+(P d.1).restrict (p ⁻¹' Uᶜ)
  obtain ⟨w,hw⟩ := baseCutLifts_paste hp hP hFull hU e.1 d.1
  have htr : EventTrace p (P w) :=
    eventTrace_glue_complementary_base_cuts hp _ hU
      (by rw [show (P w).restrict (p ⁻¹' U)=_ from hw.1]; exact EventTrace.measure_restrict e.2 _)
      (by rw [show (P w).restrict (p ⁻¹' Uᶜ)=_ from hw.2]; exact EventTrace.measure_restrict d.2 _)
  have hsum : P w=v := by
    rw [← Measure.restrict_add_restrict_compl (μ:=P w) (hp hU),← preimage_compl]
    exact congrArg₂ (·+·) hw.1 hw.2
  have hLeft : ((P e.1).restrict (p ⁻¹' U)) Tᶜ=0 := by
    rw [← Measure.restrict_congr_set heU,Measure.restrict_apply hT.compl,compl_inter_self,measure_empty]
  have hRight : ((P d.1).restrict (p ⁻¹' Uᶜ)) Tᶜ=0 := by
    rw [Measure.restrict_apply hT.compl]
    exact measure_mono_null inter_subset_left hd
  have hwT : P w Tᶜ=0 := by rw [hsum,Measure.add_apply,hLeft,hRight,zero_add]
  let j : TraceLiftIndex (supportedLiftLaw P T) p := ⟨⟨w,hwT⟩,htr⟩
  have hh : P w C=0 := hC.2 j
  have hle : (P e.1).restrict (p ⁻¹' U) ≤ P w := by rw [hsum]; exact Measure.le_add_right le_rfl
  have hz' : ((P e.1).restrict (p ⁻¹' U)) C=0 :=
    nonpos_iff_eq_zero.mp ((hle C).trans_eq hh)
  rwa [← Measure.restrict_congr_set heU,Measure.restrict_apply hC.1] at hz'

#print axioms fullTraceAvailability_iff_null
#print axioms supportedLiftLaw_complete
#print axioms supportedLiftLaw_traceNull
end Availability

section ConditionalMeans
variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)

include hp in
theorem density_map_comp (ρ : Measure S) {h : X→ℝ≥0∞} (hh : Measurable h) :
    (ρ.withDensity (h∘p)).map p=(ρ.map p).withDensity h := by
  ext C hC
  rw [Measure.map_apply hp hC,withDensity_apply _ (hp hC),withDensity_apply _ hC,
    Measure.restrict_map hp hC,lintegral_map hh hp]
  rfl

def boundedConditionalMean (p : S→X) (ρ : Measure S) (g : S→ℝ≥0∞) (x : X) :=
  min 1 (((ρ.withDensity g).map p).rnDeriv (ρ.map p) x)

theorem boundedConditionalMean_measurable (ρ : Measure S) (g : S→ℝ≥0∞) :
    Measurable (boundedConditionalMean p ρ g) :=
  measurable_const.min (Measure.measurable_rnDeriv _ _)

theorem boundedConditionalMean_le_one (ρ : Measure S) (g : S→ℝ≥0∞) (x : X) :
    boundedConditionalMean p ρ g x≤1 := min_le_left ..

include hp in
theorem boundedConditionalMean_density_exact (ρ : Measure S) [IsFiniteMeasure ρ] (g : S→ℝ≥0∞)
    (hgB : ∀ x,g x≤1) :
    (ρ.map p).withDensity (boundedConditionalMean p ρ g)=(ρ.withDensity g).map p := by
  have hLe : (ρ.withDensity g).map p≤ρ.map p := by
    apply Measure.map_mono _ hp
    have hh : ρ.withDensity g≤ρ.withDensity (1 : S→ℝ≥0∞) :=
      withDensity_mono (Eventually.of_forall hgB)
    simpa only [withDensity_one] using hh
  have hAE := Measure.rnDeriv_le_one_of_le hLe
  have he : boundedConditionalMean p ρ g =ᵐ[ρ.map p]
      ((ρ.withDensity g).map p).rnDeriv (ρ.map p) :=
    hAE.mono fun x hx => min_eq_right hx
  rw [withDensity_congr_ae he,Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hLe)]

include hp in
theorem boundedConditionalMean_base_test (ρ : Measure S) [IsFiniteMeasure ρ] (g : S→ℝ≥0∞)
    (hgB : ∀ x,g x≤1) {A : Set X} (hA : MeasurableSet A) :
    (∫⁻ x in A,boundedConditionalMean p ρ g x ∂ρ.map p)
      =∫⁻ s in p ⁻¹' A,g s ∂ρ := by
  rw [← withDensity_apply _ hA,boundedConditionalMean_density_exact hp ρ g hgB,
    Measure.map_apply hp hA,withDensity_apply _ (hp hA)]

#print axioms boundedConditionalMean_base_test
end ConditionalMeans

section ScalarFace
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hP hFull in
/-- Exposed payoff maximizers are exactly the lifts carried by one
genuine event, when full and trace availability agree. -/
theorem full_trace_scalar_maximizing_lifts
    (H : ∀ i, TraceNullLaw P p (P i)) (g : S→ℝ≥0∞)
    (hg : Measurable g) (hgB : ∀ x,g x≤1) (i : Y)
    (hMax : ∀ j, (∫⁻ s,g s ∂P j)≤∫⁻ s,g s ∂P i) :
    ∃ T : Set S, MeasurableSet T ∧
      ∀ j, (P j Tᶜ=0 ↔ (∫⁻ s,g s ∂P j)=∫⁻ s,g s ∂P i) := by
  let q := boundedConditionalMean p (P i) g
  have hq := boundedConditionalMean_measurable (p:=p) (P i) g
  have hqb := boundedConditionalMean_le_one (p:=p) (P i) g
  have hBase (A : Set X) (ha : MeasurableSet A) :
      ∫⁻ x in A,q x ∂μ=∫⁻ s in p ⁻¹' A,g s ∂P i := by
    have h := boundedConditionalMean_base_test hp (P i) g hgB ha
    rw [hP i] at h
    exact h
  have hAll (j : Y) (A : Set X) (ha : MeasurableSet A) :
      ∫⁻ s in p ⁻¹' A,q (p s) ∂P j=∫⁻ x in A,q x ∂μ := by
    calc
      _ = ∫⁻ x,q x ∂((P j).restrict (p ⁻¹' A)).map p := (lintegral_map hq hp).symm
      _ = _ := by rw [← Measure.restrict_map hp ha,hP j]
  have hFin (j : Y) (A : Set S) : (∫⁻ x in A,g x ∂P j)≠∞ := by
    apply ne_top_of_le_ne_top (measure_ne_top ((P j).restrict A) univ)
    simpa using (lintegral_mono (μ := (P j).restrict A) hgB)
  let B : Set S := {s | q (p s)<g s}
  have hB : MeasurableSet B := measurableSet_lt (hq.comp hp) hg
  have hBad (j : Y) : P j B=0 := by
    by_contra hpos
    have hn : ∃ e : TraceLiftIndex P p, P e.1 B ≠ 0 := by
      by_contra! hh
      exact hpos (H j B ⟨hB,hh⟩)
    obtain ⟨e,he⟩ := hn
    obtain ⟨A,hA,hEA⟩ := e.2 B hB
    obtain ⟨k,hk⟩ := baseCutLifts_paste hp hP hFull hA e.1 i
    have hPart (l : Y) : (P l).restrict (p ⁻¹' A)+(P l).restrict (p ⁻¹' Aᶜ)=P l := by
      rw [preimage_compl,Measure.restrict_add_restrict_compl (hp hA)]
    have hLift : P k=(P e.1).restrict (p ⁻¹' A)+(P i).restrict (p ⁻¹' Aᶜ) :=
      (hPart k).symm.trans (congrArg₂ (·+·) hk.1 hk.2)
    have hkI := hMax k
    conv at hkI => lhs; rw [hLift,lintegral_add_measure]
    conv at hkI => rhs; rw [← hPart i,lintegral_add_measure]
    have hPrice : (∫⁻ s in p ⁻¹' A,g s ∂P e.1)≤∫⁻ s in p ⁻¹' A,g s ∂P i :=
      (ENNReal.add_le_add_iff_right (hFin i (p ⁻¹' Aᶜ))).mp hkI
    have eMarg := (hAll e.1 A hA).trans (hBase A hA)
    have hlt : ∀ᵐ s ∂(P e.1).restrict (p ⁻¹' A), q (p s)<g s := by
      rw [← Measure.restrict_congr_set hEA]
      exact ae_restrict_mem hB
    have hle : (fun s => q (p s))≤ᵐ[(P e.1).restrict (p ⁻¹' A)] g :=
      hlt.mono fun _ h => h.le
    have hQ : (∫⁻ s in p ⁻¹' A,q (p s) ∂P e.1) ≠ ∞ :=
      ne_top_of_le_ne_top (hFin e.1 (p ⁻¹' A)) (lintegral_mono_ae hle)
    have hEq : (fun s => q (p s))=ᵐ[(P e.1).restrict (p ⁻¹' A)] g :=
      ae_eq_of_ae_le_of_lintegral_le hle hQ hg.aemeasurable (eMarg.symm ▸ hPrice)
    have hNone : ∀ᵐ s ∂(P e.1).restrict (p ⁻¹' A), False :=
      (hlt.and hEq).mono fun s hs => hs.1.ne hs.2
    have h0 : ((P e.1).restrict (p ⁻¹' A)) univ=0 := by
      simpa only [ae_iff,not_false_eq_true,ofPred_true] using hNone
    rw [← Measure.restrict_congr_set hEA,Measure.restrict_apply_univ] at h0
    exact he h0
  let T : Set S := {s | g s=q (p s)}
  have hT : MeasurableSet T := measurableSet_eq_fun hg (hq.comp hp)
  have hTotal (j : Y) : (∫⁻ s,q (p s) ∂P j)=∫⁻ s,g s ∂P i := by
    have h := (hAll j univ MeasurableSet.univ).trans (hBase univ MeasurableSet.univ)
    simpa only [preimage_univ,Measure.restrict_univ] using h
  refine ⟨T,hT,fun j => ?_⟩
  have hNo : ∀ᵐ s ∂P j, s∉B := ae_iff.mpr (by simpa [B] using hBad j)
  have hLe : ∀ᵐ s ∂P j, g s≤q (p s) :=
    hNo.mono (fun _ hs => le_of_not_gt hs)
  have hFin' : (∫⁻ s,g s ∂P j)≠∞ := by simpa using hFin j univ
  change (P j {s | ¬ g s=q (p s)}=0) ↔ _
  rw [← ae_iff,← hTotal j]
  exact (lintegral_eq_iff_ae_eq_of_ae_le hFin' (hq.comp hp).aemeasurable hLe).symm

#print axioms full_trace_scalar_maximizing_lifts
end ScalarFace

section NormalizedCell
variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable (ρ : Measure S) [IsFiniteMeasure ρ]
variable (μ : Measure X) [IsFiniteMeasure μ]
variable (hρ : ρ.map p≤μ)

def originalCellDensitySupport (p : S→X) (ρ : Measure S) (μ : Measure X) :=
  {x | 0 < (ρ.map p).rnDeriv μ x}

theorem originalCellDensitySupport_measurable :
    MeasurableSet (originalCellDensitySupport p ρ μ) :=
  measurableSet_lt measurable_const (Measure.measurable_rnDeriv _ _)

include hρ in
theorem originalCellDensitySupport_carries :
    ρ.map p (originalCellDensitySupport p ρ μ)ᶜ=0 := by
  let A := originalCellDensitySupport p ρ μ
  have h := Measure.withDensity_rnDeriv_eq (ρ.map p) μ (Measure.absolutelyContinuous_of_le hρ)
  calc
    ρ.map p Aᶜ = (μ.withDensity ((ρ.map p).rnDeriv μ)) Aᶜ :=
      congrArg (fun v : Measure X => v Aᶜ) h.symm
    _ = 0 := by
      rw [withDensity_apply _ (originalCellDensitySupport_measurable (p:=p) ρ μ).compl]
      apply lintegral_eq_zero_of_ae_eq_zero
      exact (ae_restrict_mem (originalCellDensitySupport_measurable (p:=p) ρ μ).compl).mono
        (fun x hx => nonpos_iff_eq_zero.mp (le_of_not_gt hx))

def originalCellNormalize (p : S→X) (ρ : Measure S) (μ : Measure X) (A : Set X) : Measure S :=
  (ρ.withDensity (((ρ.map p).rnDeriv μ)⁻¹ ∘ p)).restrict (p ⁻¹' A)

include hp hρ in
theorem originalCellNormalize_map {A : Set X}
    (hA : MeasurableSet A) (hs : μ (A\originalCellDensitySupport p ρ μ)=0) :
    (originalCellNormalize p ρ μ A).map p=μ.restrict A := by
  let d := (ρ.map p).rnDeriv μ
  have hm : Measurable d := Measure.measurable_rnDeriv _ _
  have hNorm : ((ρ.map p).withDensity d⁻¹).restrict A = μ.restrict A := by
    calc
      _ = ((μ.withDensity d).withDensity d⁻¹).restrict A := by
        rw [Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hρ)]
      _ = (μ.restrict A).withDensity (fun x => d x * (d x)⁻¹) := by
        rw [← withDensity_mul μ hm hm.inv,restrict_withDensity hA]
        rfl
      _ = (μ.restrict A).withDensity 1 := by
        apply withDensity_congr_ae
        have hN : ∀ᵐ x ∂(μ.restrict A), (ρ.map p).rnDeriv μ x≠∞ :=
          (Measure.restrict_le_self.absolutelyContinuous).ae_le
          ((Measure.rnDeriv_lt_top (ρ.map p) μ).mono (fun _ h => ne_of_lt h))
        have hZ : ∀ᵐ x ∂(μ.restrict A), x ∈ originalCellDensitySupport p ρ μ := by
          apply ae_iff.mpr
          change (μ.restrict A) (originalCellDensitySupport p ρ μ)ᶜ=0
          rw [Measure.restrict_apply (originalCellDensitySupport_measurable (p:=p) ρ μ).compl,
            inter_comm,← sdiff_eq]
          exact hs
        filter_upwards [hN,hZ] with x ht hz
        exact ENNReal.mul_inv_cancel hz.ne' ht
      _ = μ.restrict A := withDensity_one
  unfold originalCellNormalize
  rw [← Measure.restrict_map hp hA,density_map_comp hp ρ hm.inv]
  exact hNorm

include hp hρ in
theorem originalCellNormalize_moment {A : Set X} (hA : MeasurableSet A)
    (hs : μ (A\originalCellDensitySupport p ρ μ)=0)
    (g : S→ℝ≥0∞) (hg : Measurable g) (hgB : ∀ x,g x≤1) :
    (∫⁻ x,g x ∂originalCellNormalize p ρ μ A)=
      ∫⁻ x in A,boundedConditionalMean p ρ g x ∂μ := by
  let d := (ρ.map p).rnDeriv μ
  let f := d⁻¹ ∘ p
  let q := boundedConditionalMean p ρ g
  have hd : Measurable (d⁻¹) := (Measure.measurable_rnDeriv _ _).inv
  have hf : Measurable f := hd.comp hp
  have hq : Measurable q := boundedConditionalMean_measurable ρ g
  have hQ := boundedConditionalMean_density_exact hp ρ g hgB
  have hMap := originalCellNormalize_map hp ρ μ hρ hA hs
  have hRev : (ρ.withDensity (f*g)).map p=(ρ.map p).withDensity (d⁻¹*q) := by
    rw [mul_comm f g,withDensity_mul ρ hg hf,density_map_comp hp (ρ.withDensity g) hd,← hQ,
      ← withDensity_mul (ρ.map p) hq hd,mul_comm q (d⁻¹)]
  calc
    _ = ((originalCellNormalize p ρ μ A).withDensity g) univ :=
      (withDensity_apply _ MeasurableSet.univ).trans (by rw [Measure.restrict_univ]) |>.symm
    _ = (((ρ.withDensity (f*g)).map p).restrict A) univ := by
      have he : ((originalCellNormalize p ρ μ A).withDensity g).map p =
          ((ρ.withDensity (f*g)).map p).restrict A := by
        unfold originalCellNormalize
        rw [← restrict_withDensity (hp hA),← withDensity_mul ρ hf hg,← Measure.restrict_map hp hA]
      simpa [Measure.map_apply hp MeasurableSet.univ] using
        congrArg (fun v : Measure X => v univ) he
    _ = ((μ.restrict A).withDensity q) univ := by
      rw [hRev,withDensity_mul _ hd hq,restrict_withDensity hA]
      have he : ((ρ.map p).withDensity d⁻¹).restrict A=μ.restrict A := by
        unfold originalCellNormalize at hMap
        rwa [← Measure.restrict_map hp hA,density_map_comp hp ρ hd] at hMap
      rw [he]
    _ = _ := by rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]

#print axioms originalCellDensitySupport_carries
#print axioms originalCellNormalize_map
#print axioms originalCellNormalize_moment
end NormalizedCell

section FiniteSupport
/-- Separation in finite payoff space, including proper affine ranges.
A nonzero coefficient is available even when the range already lies in
a hyperplane: in that case any annihilator of its direction suffices. -/
theorem finite_convex_outside_support {n : ℕ} {D : Set (Fin n→ℝ)}
    (hD : Convex ℝ D) {x : Fin n→ℝ} (hx : x∈closure D) (hNo : x∉D) :
    ∃ a : Fin n→ℝ, (∃ j,a j≠0) ∧
      ∀ y∈closure D, ∑ j,a j*y j≤∑ j,a j*x j := by
  classical
  have hL : ∃ L : (Fin n→ℝ)→ₗ[ℝ]ℝ, L≠0 ∧ ∀ y∈closure D,L y≤L x := by
    by_cases hI : (interior D).Nonempty
    · obtain ⟨L,hL,hS⟩ := geometric_hahn_banach_of_nonempty_interior_point hD
        (fun h => hNo (interior_subset h)) hI
      refine ⟨L.toLinearMap,fun e => hL (ContinuousLinearMap.ext (fun z => DFunLike.congr_fun e z)),?_⟩
      exact fun y hy => closure_minimal hS (isClosed_le L.continuous continuous_const) hy
    · let A := affineSpan ℝ D
      have hA : A≠⊤ := fun e => hI (hD.interior_nonempty_iff_affineSpan_eq_top.mpr e)
      have hc : IsClosed (A : Set (Fin n→ℝ)) := A.closed_of_finiteDimensional
      have hAS : closure D⊆A := closure_minimal (subset_affineSpan ℝ D) hc
      have hDir : A.direction≠⊤ := fun e =>
        hA ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x,hAS hx⟩).mp e)
      have hd : A.direction.dualAnnihilator≠⊥ := fun e =>
        hDir (Submodule.dualAnnihilator_eq_bot_iff.mp e)
      obtain ⟨L,hL,hNz⟩ := Submodule.ne_bot_iff _ |>.mp hd
      refine ⟨L,hNz,fun y hy => le_of_eq ?_⟩
      have he : L (y-x)=0 := ((Submodule.mem_dualAnnihilator L).mp hL) _
        (AffineSubspace.vsub_mem_direction (hAS hy) (hAS hx))
      rw [map_sub,sub_eq_zero] at he
      exact he
  obtain ⟨L,hL,hS⟩ := hL
  let a (j : Fin n) := L (Pi.single j 1)
  have he (z : Fin n→ℝ) : L z=∑ j,a j*z j := by
    have hDecomp : (∑ j : Fin n, z j • Pi.single j (1:ℝ))=z := by
      funext j
      simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply]
    conv_lhs => rw [← hDecomp]
    simp [map_sum,a,mul_comm]
  refine ⟨a,?_,fun y hy => by rw [← he,← he]; exact hS y hy⟩
  by_contra! h
  apply hL
  ext y
  simp [he,h]

theorem finite_support_recovers_missing {n : ℕ} (a : Fin (n+1)→ℝ) (k : Fin (n+1))
    (hk : a k≠0) (x y : Fin (n+1)→ℝ)
    (h : ∑ j,a j*x j=∑ j,a j*y j)
    (hRest : ∀ j : Fin n, x (k.succAbove j)=y (k.succAbove j)) : x=y := by
  have ht : ∑ j : Fin n,a (k.succAbove j)*x (k.succAbove j)=
      ∑ j : Fin n,a (k.succAbove j)*y (k.succAbove j) :=
    Finset.sum_congr rfl (fun j _ => congrArg (a (k.succAbove j) * ·) (hRest j))
  rw [Fin.sum_univ_succAbove _ k,Fin.sum_univ_succAbove _ k,ht,add_right_cancel_iff] at h
  have he : x k=y k := mul_left_cancel₀ hk h
  funext j
  by_cases h : j=k
  · subst j
    exact he
  · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
    exact hRest l

#print axioms finite_convex_outside_support
#print axioms finite_support_recovers_missing
end FiniteSupport

section PayoffClosure
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

def tracePayoff {n : ℕ} (g : Fin n→S→ℝ≥0∞) (ρ : Measure S) : Fin n→ℝ :=
  fun j => ∫ s, (g j s).toReal ∂ρ

theorem bounded_payoff_integrable (ρ : Measure S) [IsFiniteMeasure ρ]
    {g : S→ℝ≥0∞} (hg : Measurable g) (hB : ∀ s,g s≤1) :
    Integrable (fun s => (g s).toReal) ρ := by
  apply Integrable.of_bound hg.ennreal_toReal.aestronglyMeasurable (1:ℝ)
  exact Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact le_trans (ENNReal.toReal_mono ENNReal.one_ne_top (hB s)) (by simp)

include hp hP hFull in
theorem finite_trace_payoff_mem_closure {n : ℕ} (g : Fin n→S→ℝ≥0∞)
    (hg : ∀ j, Measurable (g j)) (hB : ∀ j s,g j s≤1)
    (hAtom : EventAtomlessOn μ (univ : Set X)) (e₀ : TraceLiftIndex P p)
    (i : Y) (hi : TraceNullLaw P p (P i)) :
    tracePayoff g (P i) ∈ closure (range (fun e : TraceLiftIndex P p => tracePayoff g (P e.1))) := by
  classical
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  obtain ⟨M,hM⟩ := exists_nat_gt (max 1 (2*μ.real univ/δ))
  have hMpos : (0:ℝ)<M := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hM)
  have hBudget : (2*μ.real univ)/(M:ℝ)<δ := by
    apply (div_lt_iff₀ hMpos).mpr
    have h := (div_lt_iff₀ hδ).mp ((le_max_right _ _).trans_lt hM)
    simpa [mul_comm] using h
  let K := Fin (M+1)
  let f (j : Fin n) (s : S) := (g j s).toReal
  have hf (j : Fin n) : Measurable (f j) := (hg j).ennreal_toReal
  have hfB (j : Fin n) (s : S) : f j s≤1 :=
    le_trans (ENNReal.toReal_mono ENNReal.one_ne_top (hB j s)) (by simp)
  let C (j : Fin n) (k : K) := {s | (M:ℝ)*f j s∈Ico (k.val:ℝ) ((k.val:ℝ)+1)}
  have hC (j : Fin n) (k : K) : MeasurableSet (C j k) :=
    (measurable_const.mul (hf j)) measurableSet_Ico
  let V (a : Fin n×K) := C a.1 a.2
  let P₀ := finiteOriginalTestPartition V (fun a => hC a.1 a.2)
  obtain ⟨e,he⟩ := atomless_traceNullLaw_match_finite_partition hp hP hFull hAtom e₀ i hi P₀
  have hMatch (j : Fin n) (k : K) : P e.1 (C j k)=P i (C j k) :=
    finiteOriginalTestPartition_recovers V (fun a => hC a.1 a.2) (P e.1) (P i) he (j,k)
  let F (j : Fin n) (s : S) : ℝ :=
    ∑ k : K, (C j k).indicator (fun _ => (k.val:ℝ)/M) s
  have hFi (j : Fin n) (r : Y) : Integrable (F j) (P r) :=
    integrable_finsetSum _ (fun k _ => (integrable_const _).indicator (hC j k))
  have hF (j : Fin n) (r : Y) :
      ∫ s,F j s ∂P r = ∑ k : K,(P r).real (C j k)*((k.val:ℝ)/M) := by
    unfold F
    rw [integral_finsetSum _ (fun k _ => (integrable_const _).indicator (hC j k))]
    exact Finset.sum_congr rfl (fun k _ => integral_indicator_const _ (hC j k))
  have hPoint (j : Fin n) (s : S) : ‖f j s-F j s‖≤1/(M:ℝ) := by
    let v := (M:ℝ)*f j s
    have hv₀ : 0≤v := mul_nonneg hMpos.le ENNReal.toReal_nonneg
    have hvB : v≤M := by
      change (M:ℝ)*f j s≤M
      nlinarith [hfB j s]
    have hn : ⌊v⌋₊≤M := (Nat.floor_mono hvB).trans_eq (Nat.floor_natCast M)
    let k : K := ⟨⌊v⌋₊,Nat.lt_succ_of_le hn⟩
    have hRead : F j s=(k.val:ℝ)/M := by
      unfold F
      rw [Finset.sum_eq_single k]
      · have hs : s∈C j k := (Nat.floor_eq_iff hv₀).mp rfl
        exact indicator_of_mem hs _
      · intro l _ hl
        apply indicator_of_notMem
        intro hx
        exact hl (Fin.ext ((Nat.floor_eq_iff hv₀).mpr hx).symm)
      · simp
    have h₁ : (k.val:ℝ)≤v := Nat.floor_le hv₀
    have h₂ : v<(k.val:ℝ)+1 := Nat.lt_floor_add_one v
    rw [hRead,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hMpos).mpr (by
      simpa only [v,mul_comm] using h₁)))]
    apply (le_div_iff₀ hMpos).mpr
    rw [sub_mul,div_mul_cancel₀ _ hMpos.ne']
    change f j s*(M:ℝ) - (k.val:ℝ) ≤ 1
    linarith [show v=f j s*(M:ℝ) from mul_comm _ _]
  have hMass (r : Y) : (P r).real univ=μ.real univ := by
    have hh := congrArg (fun m : Measure X => m.real univ) (hP r)
    simpa only [measureReal_def,Measure.map_apply hp MeasurableSet.univ,preimage_univ] using hh
  have hErr (j : Fin n) (r : Y) : |tracePayoff g (P r) j-(∫ s,F j s ∂P r)|≤
      (1/(M:ℝ))*μ.real univ := by
    change |(∫ s,f j s ∂P r)-(∫ s,F j s ∂P r)|≤_
    rw [← integral_sub (bounded_payoff_integrable (P r) (hg j) (hB j)) (hFi j r),
      ← Real.norm_eq_abs,← hMass r]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall (hPoint j))
  refine ⟨tracePayoff g (P e.1),⟨e,rfl⟩,(dist_pi_lt_iff hδ).mpr (fun j => ?_)⟩
  have hEq : (∫ s,F j s ∂P e.1)=∫ s,F j s ∂P i := by
    rw [hF,hF]
    exact Finset.sum_congr rfl (fun k _ => by rw [measureReal_def,measureReal_def,hMatch])
  rw [Real.dist_eq]
  have h := abs_add_le (tracePayoff g (P i) j-(∫ s,F j s ∂P i))
    ((∫ s,F j s ∂P e.1)-tracePayoff g (P e.1) j)
  rw [hEq,sub_add_sub_cancel,abs_sub_comm ((∫ s,F j s ∂P i))] at h
  have hh := h.trans (add_le_add (hErr j i) (hEq ▸ hErr j e.1))
  apply hh.trans_lt
  convert hBudget using 1
  ring

#print axioms finite_trace_payoff_mem_closure
end PayoffClosure

section PayoffConvex
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

theorem rowMomentRead_eq_integral (ρ : Measure S) {g : S→ℝ≥0∞}
    (hg : Measurable g) (hB : ∀ s,g s≤1) :
    rowMomentRead g ρ=∫ s,(g s).toReal ∂ρ :=
  (integral_toReal hg.aemeasurable (Eventually.of_forall (fun s => (hB s).trans_lt ENNReal.one_lt_top))).symm

include hp hP hFull in
theorem finite_trace_payoff_convex {n : ℕ} (g : Fin n→S→ℝ≥0∞)
    (hg : ∀ j, Measurable (g j)) (hB : ∀ j s,g j s≤1)
    (hAtom : EventAtomlessOn μ (univ : Set X)) :
    Convex ℝ (range (fun e : TraceLiftIndex P p => tracePayoff g (P e.1))) := by
  classical
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ a b ha hb hab
  let A := ENNReal.ofReal a
  let B := ENNReal.ofReal b
  let U (i : ℕ) := if i=0 then u else v
  let r (i : ℕ) := if i=0 then A • μ else if i=1 then B • μ else 0
  have hOne : A+B=1 := by
    change ENNReal.ofReal a+ENNReal.ofReal b=1
    rw [← ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one]
  have hF (i : ℕ) (hi0 : i≠0) (hi1 : i≠1) : r i=0 := by simp [r,hi0,hi1]
  have hs : Measure.sum r=μ := by
    apply Measure.ext
    intro D hD
    rw [Measure.sum_apply _ hD,tsum_eq_sum (s:=({0,1} : Finset ℕ)) (fun j hj => by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
      simp [hF j hj.1 hj.2]),
      Finset.sum_pair zero_ne_one]
    simp only [r,↓reduceIte,one_ne_zero,Measure.smul_apply,smul_eq_mul]
    rw [← add_mul,hOne,one_mul]
  let q (i : ℕ) (j : Fin n) := boundedConditionalMean p (P (U i).1) (g j)
  obtain ⟨C,hC⟩ := countable_actual_moment_assignment μ hAtom q
    (fun i j => boundedConditionalMean_measurable _ _) (fun i j => boundedConditionalMean_le_one _ _) r hs
  obtain ⟨w,hw⟩ := tracePasting_partition_cuts hp hP hFull C U u
  let L (i : ℕ) := (P w.1).restrict (p ⁻¹' C.cells i)
  have hSum : Measure.sum L=P w.1 := by
    change Measure.sum (fun i => (P w.1).restrict (p ⁻¹' C.cells i))=P w.1
    rw [← Measure.restrict_iUnion (fun i j hij => (C.disjoint hij).preimage p)
        (fun i => hp (C.measurable i)),← preimage_iUnion,C.cover,preimage_univ,Measure.restrict_univ]
  have hv (i : ℕ) (j : Fin n) : rowMomentRead (g j) (L i)=rowMomentRead (q i j) (r i) := by
    have hh := boundedConditionalMean_base_test hp (P (U i).1) (g j) (hB j) (C.measurable i)
    rw [hP] at hh
    unfold L
    rw [hw]
    change (∫⁻ s in p ⁻¹' C.cells i,g j s ∂P (U i).1).toReal = _
    rw [← hh]
    exact hC.2 i j
  refine ⟨w,?_⟩
  funext j
  change (∫ s,(g j s).toReal ∂P w.1) =
    a*(∫ s,(g j s).toReal ∂P u.1)+b*(∫ s,(g j s).toReal ∂P v.1)
  have hr (i : ℕ) : r i≤μ := (Measure.le_sum r i).trans_eq hs
  letI (i : ℕ) : IsFiniteMeasure (r i) := isFiniteMeasure_of_le _ (hr i)
  have hFIn (z : Measure S) [IsFiniteMeasure z] : (∫⁻ s,g j s ∂z)≠∞ := by
    apply ne_top_of_le_ne_top (measure_ne_top z univ)
    simpa using (lintegral_mono (μ:=z) (hB j))
  have hZ (i : ℕ) (hi : i∉({0,1}:Finset ℕ)) :
      (∫⁻ s,g j s ∂L i)=0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    have h := hv i j
    rw [hF i hi.1 hi.2] at h
    simpa [rowMomentRead,ENNReal.toReal_eq_zero_iff,hFIn (L i)] using h
  have hEq :
      tracePayoff g (P w.1) j = rowMomentRead (q 0 j) (A • μ)+rowMomentRead (q 1 j) (B • μ) := by
    rw [tracePayoff,← rowMomentRead_eq_integral _ (hg j) (hB j)]
    unfold rowMomentRead
    rw [← hSum,lintegral_sum_measure,tsum_eq_sum (s:=({0,1}:Finset ℕ)) hZ,
      Finset.sum_pair zero_ne_one,ENNReal.toReal_add (hFIn (L 0)) (hFIn (L 1))]
    exact congrArg₂ (·+·)
      (by simpa [r,rowMomentRead,lintegral_smul_measure,ENNReal.toReal_mul] using hv 0 j)
      (by simpa [r,rowMomentRead,lintegral_smul_measure,ENNReal.toReal_mul] using hv 1 j)
  have hQ (i : ℕ) : (∫ x,(q i j x).toReal ∂μ)=∫ s,(g j s).toReal ∂P (U i).1 := by
    have hh := boundedConditionalMean_base_test hp (P (U i).1) (g j) (hB j) (A:=univ) MeasurableSet.univ
    rw [hP,Measure.restrict_univ,preimage_univ,Measure.restrict_univ] at hh
    rw [← rowMomentRead_eq_integral _ (boundedConditionalMean_measurable _ _) (boundedConditionalMean_le_one _ _),
      ← rowMomentRead_eq_integral _ (hg j) (hB j),rowMomentRead,rowMomentRead,hh]
  change tracePayoff g (P w.1) j = _
  rw [hEq,rowMomentRead_eq_integral _ (boundedConditionalMean_measurable _ _) (boundedConditionalMean_le_one _ _),
    rowMomentRead_eq_integral _ (boundedConditionalMean_measurable _ _) (boundedConditionalMean_le_one _ _),
    integral_smul_measure,integral_smul_measure,hQ,hQ]
  simp [A,B,ha,hb,U]

#print axioms finite_trace_payoff_convex
end PayoffConvex

section FiniteAttainment
variable {S : Type*} [MeasurableSpace S]

def payoffCoefficientBound {n : ℕ} (a : Fin n→ℝ) : ℝ := ∑ j, |a j|

def normalizedPayoffLinear {n : ℕ} (a : Fin n→ℝ) (g : Fin n→S→ℝ≥0∞) (s : S) :=
  (payoffCoefficientBound a+∑ j,a j*(g j s).toReal)/(2*payoffCoefficientBound a+1)

theorem normalizedPayoffLinear_bounds {n : ℕ} (a : Fin n→ℝ) (g : Fin n→S→ℝ≥0∞)
    (hB : ∀ j s,g j s≤1) (s : S) :
    normalizedPayoffLinear a g s∈Icc (0:ℝ) 1 := by
  let E := payoffCoefficientBound a
  have hEn : 0≤E := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hP : 0<2*E+1 := by positivity
  have hb (j : Fin n) : (g j s).toReal≤1 :=
    le_trans (ENNReal.toReal_mono ENNReal.one_ne_top (hB j s)) (by simp)
  have hN (j : Fin n) : |a j*(g j s).toReal|≤|a j| := by
    rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb j)
  have hU : ∑ j,a j*(g j s).toReal ≤ E := Finset.sum_le_sum
    (fun j _ => (le_abs_self _).trans (hN j))
  have hL : -E≤∑ j,a j*(g j s).toReal := by
    unfold E payoffCoefficientBound
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun j _ => (neg_le_neg (hN j)).trans (neg_abs_le _))
  change 0≤(E+∑ j,a j*(g j s).toReal)/(2*E+1) ∧ _≤1
  exact ⟨div_nonneg (by linarith) hP.le,(div_le_one hP).mpr (by linarith)⟩

theorem normalizedPayoffLinear_measurable {n : ℕ} (a : Fin n→ℝ) (g : Fin n→S→ℝ≥0∞)
    (hg : ∀ j, Measurable (g j)) : Measurable (normalizedPayoffLinear a g) := by
  apply (measurable_const.add ?_).div measurable_const
  exact Finset.measurable_sum _ (fun j _ => measurable_const.mul (hg j).ennreal_toReal)

theorem normalizedPayoffLinear_integral {n : ℕ} (a : Fin n→ℝ) (g : Fin n→S→ℝ≥0∞)
    (ρ : Measure S) [IsFiniteMeasure ρ]
    (hg : ∀ j, Measurable (g j)) (hB : ∀ j s,g j s≤1) :
    (∫⁻ s,ENNReal.ofReal (normalizedPayoffLinear a g s) ∂ρ).toReal =
      (ρ.real univ*payoffCoefficientBound a+∑ j, a j*tracePayoff g ρ j)/(2*payoffCoefficientBound a+1) := by
  have hM := normalizedPayoffLinear_measurable a g hg
  have hei (j : Fin n) : Integrable (fun s => a j*(g j s).toReal) ρ :=
    (bounded_payoff_integrable ρ (hg j) (hB j)).const_mul (a j)
  rw [← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun s => (normalizedPayoffLinear_bounds a g hB s).1)) hM.aestronglyMeasurable]
  unfold normalizedPayoffLinear
  rw [integral_div,integral_add (integrable_const _) (integrable_finsetSum _ (fun j _ => hei j)),
    integral_const,integral_finsetSum _ (fun j _ => hei j)]
  simp only [integral_const_mul,tracePayoff,smul_eq_mul]

variable {X Y : Type*} [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hP hFull in
theorem finite_trace_payoff_attainment
    (H : ∀ i, TraceNullLaw P p (P i)) (hAtom : EventAtomlessOn μ (univ : Set X))
    {n : ℕ} (g : Fin n→S→ℝ≥0∞) (hg : ∀ j, Measurable (g j)) (hB : ∀ j s,g j s≤1)
    (i : Y) :
    ∃ e : TraceLiftIndex P p, tracePayoff g (P e.1)=tracePayoff g (P i) := by
  classical
  induction n generalizing Y with
  | zero =>
    obtain ⟨e⟩ := trace_exists_of_fullTraceNull H i
    exact ⟨e,funext fun j => Fin.elim0 j⟩
  | succ n ih =>
    let D := range (fun e : TraceLiftIndex P p => tracePayoff g (P e.1))
    let x := tracePayoff g (P i)
    by_cases hMem : x∈D
    · exact hMem
    obtain ⟨e₀⟩ := trace_exists_of_fullTraceNull H i
    have hCl (j : Y) : tracePayoff g (P j)∈closure D :=
      finite_trace_payoff_mem_closure hp hP hFull g hg hB hAtom e₀ j (H j)
    obtain ⟨a,⟨k,hk⟩,hSup⟩ := finite_convex_outside_support
      (finite_trace_payoff_convex hp hP hFull g hg hB hAtom) (hCl i) hMem
    let f (s : S) := ENNReal.ofReal (normalizedPayoffLinear a g s)
    have hf : Measurable f := (normalizedPayoffLinear_measurable a g hg).ennreal_ofReal
    have hfB (s : S) : f s≤1 :=
      ENNReal.ofReal_le_one.mpr (normalizedPayoffLinear_bounds a g hB s).2
    have hFin (j : Y) : (∫⁻ s,f s ∂P j)≠∞ := by
      apply ne_top_of_le_ne_top (measure_ne_top (P j) univ)
      simpa using (lintegral_mono (μ:=P j) hfB)
    have hMass (j : Y) : (P j).real univ=μ.real univ := by
      have hh := congrArg (fun m : Measure X => m.real univ) (hP j)
      simpa only [measureReal_def,Measure.map_apply hp MeasurableSet.univ,preimage_univ] using hh
    have hE : 0<2*payoffCoefficientBound a+1 := by
      have hn : 0≤payoffCoefficientBound a := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      positivity
    have hfI (j : Y) : (∫⁻ s,f s ∂P j).toReal=
      (μ.real univ*payoffCoefficientBound a+∑ l,a l*tracePayoff g (P j) l)/(2*payoffCoefficientBound a+1) := by
      rw [← hMass j]
      exact normalizedPayoffLinear_integral a g (P j) hg hB
    have hMax (j : Y) : (∫⁻ s,f s ∂P j)≤∫⁻ s,f s ∂P i := by
      apply (ENNReal.toReal_le_toReal (hFin j) (hFin i)).mp
      rw [hfI,hfI]
      exact div_le_div_of_nonneg_right (add_le_add le_rfl (hSup _ (hCl j))) hE.le
    obtain ⟨T,hT,hFace⟩ := full_trace_scalar_maximizing_lifts hp hP hFull H f hf hfB i hMax
    let j₀ : SupportedLifts P T := ⟨i,(hFace i).mpr rfl⟩
    let Q := supportedLiftLaw P T
    obtain ⟨e,hEq'⟩ := ih (P:=Q) (fun j => hP j.1) (supportedLiftLaw_complete hFull T hT)
      (supportedLiftLaw_traceNull hp hP hFull e₀ H T hT j₀)
      (fun j => g (k.succAbove j)) (fun j => hg _) (fun j => hB _) j₀
    let d : TraceLiftIndex P p := ⟨e.1.1,e.2⟩
    refine ⟨d,finite_support_recovers_missing a k hk _ _ ?_ (fun j => congrFun hEq' j)⟩
    have hr := congrArg ENNReal.toReal ((hFace d.1).mp e.1.2)
    rw [hfI,hfI] at hr
    have hr' := (div_left_inj' hE.ne').mp hr
    exact add_left_cancel hr'

#print axioms finite_trace_payoff_attainment
end FiniteAttainment

section CountableLiftMoments
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp in
theorem traceNull_of_baseCut (H : ∀ i, TraceNullLaw P p (P i)) {A : Set X}
    (hA : MeasurableSet A) :
    ∀ i, TraceNullLaw (baseCutLifts P p A) p (baseCutLifts P p A i) := by
  intro i C hC
  change ((P i).restrict (p ⁻¹' A)) C=0
  rw [Measure.restrict_apply hC.1]
  apply H i
  refine ⟨hC.1.inter (hp hA),fun e => ?_⟩
  have hz := hC.2 ⟨e.1,EventTrace.measure_restrict e.2 _⟩
  exact (Measure.restrict_apply hC.1).symm.trans hz

theorem lintegral_trace_payoff_eq {n : ℕ} (g : Fin n→S→ℝ≥0∞)
    (hg : ∀ j, Measurable (g j)) (hB : ∀ j s,g j s≤1)
    (ρ σ : Measure S) [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (h : tracePayoff g ρ=tracePayoff g σ) (j : Fin n) :
    (∫⁻ s,g j s ∂ρ)=∫⁻ s,g j s ∂σ := by
  have hFin (z : Measure S) [IsFiniteMeasure z] : (∫⁻ s,g j s ∂z)≠∞ := by
    apply ne_top_of_le_ne_top (measure_ne_top z univ)
    simpa using (lintegral_mono (μ:=z) (hB j))
  apply (ENNReal.toReal_eq_toReal_iff' (hFin ρ) (hFin σ)).mp
  change rowMomentRead (g j) ρ=rowMomentRead (g j) σ
  rw [rowMomentRead_eq_integral _ (hg j) (hB j),rowMomentRead_eq_integral _ (hg j) (hB j)]
  exact congrFun h j

include hp hP hFull in
/-- Mass and all per-cell bounded nonnegative moments, using one actual
deterministic extension. The varying finite index sizes are unrestricted. -/
theorem countable_trace_lift_moments_nonnegative
    (hAtom : EventAtomlessOn μ (univ : Set X)) (H : ∀ i, TraceNullLaw P p (P i))
    (i : Y) (C : MeasureCellPartition (univ : Set S) ℕ)
    {n : ℕ→ℕ} (g : (j : ℕ)→Fin (n j)→S→ℝ≥0∞)
    (hg : ∀ j k,Measurable (g j k)) (hB : ∀ j k s,g j k s≤1) :
    ∃ e : TraceLiftIndex P p, (∀ j,P e.1 (C.cells j)=P i (C.cells j)) ∧
      ∀ j k, (∫⁻ s in C.cells j,g j k s ∂P e.1)=∫⁻ s in C.cells j,g j k s ∂P i := by
  classical
  obtain ⟨e₀⟩ := trace_exists_of_fullTraceNull H i
  let ρ (j : ℕ) := (P i).restrict (C.cells j)
  let γ (j : ℕ) := (ρ j).map p
  have hγ : Measure.sum γ=μ := by
    change Measure.sum (fun j => ((P i).restrict (C.cells j)).map p)=μ
    rw [← Measure.map_sum hp.aemeasurable,← Measure.restrict_iUnion C.disjoint C.measurable,C.cover,
      Measure.restrict_univ,hP]
  have hsub (j : ℕ) : γ j≤μ := (Measure.le_sum γ j).trans_eq hγ
  let A (j : ℕ) := originalCellDensitySupport p (ρ j) μ
  let q (j : ℕ) (k : Fin (n j)) := boundedConditionalMean p (ρ j) (g j k)
  obtain ⟨D,hD,hSup⟩ := countable_supported_moment_assignment μ hAtom q
    (fun j k => boundedConditionalMean_measurable _ _) (fun j k => boundedConditionalMean_le_one _ _)
    A (fun j => originalCellDensitySupport_measurable (p:=p) (ρ j) μ) γ hγ
    (fun j => originalCellDensitySupport_carries (p:=p) (ρ j) μ (hsub j))
  let π (j : ℕ) := originalCellNormalize p (ρ j) μ (D.cells j)
  have hMap (j : ℕ) : (π j).map p=μ.restrict (D.cells j) :=
    originalCellNormalize_map hp (ρ j) μ (hsub j) (D.measurable j) (hSup j)
  letI (j : ℕ) : IsFiniteMeasure (π j) := measure_solidHull_finite hp
    ((hMap j).trans_le Measure.restrict_le_self)
  have hC₀ (j : ℕ) : π j (C.cells j)ᶜ=0 := by
    have hAC : π j ≪ ρ j :=
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
      (withDensity_absolutelyContinuous _ _)
    apply hAC
    rw [show ρ j=(P i).restrict (C.cells j) from rfl,
      Measure.restrict_apply (C.measurable j).compl,compl_inter_self,measure_empty]
  have hE (j : ℕ) : ∃ d : TraceLiftIndex P p,
        baseCutLifts P p (D.cells j) d.1 (C.cells j)ᶜ=0 ∧
        ∀ k : Fin (n j), (∫⁻ s,g j k s ∂baseCutLifts P p (D.cells j) d.1)
          = ∫⁻ s,g j k s ∂π j := by
    let Q := baseCutLifts P p (D.cells j)
    let ν := μ.restrict (D.cells j)
    have hQ (k : Y) : (Q k).map p=ν := baseCutLifts_map hp hP (D.measurable j) k
    have hQc : GeneratedCompleteLiftFamily Q p ν :=
      baseCutLifts_complete hp hP hFull (D.measurable j) i
    have hQa : ∀ k, TraceNullLaw Q p (Q k) := traceNull_of_baseCut hp H (D.measurable j)
    have hLe : π j ≪ Q i := ((withDensity_absolutelyContinuous _ _).trans
      (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self : ρ j≤P i))).restrict _
    obtain ⟨J,hJ,hAC⟩ := CountablyGeneratedAC.generator Q i
    obtain ⟨t,ht⟩ := hQc (π j) ⟨J,hJ,hLe.trans hAC⟩ (hMap j)
    let T := C.cells j
    let t₀ : SupportedLifts Q T := ⟨t,ht ▸ hC₀ j⟩
    let V := supportedLiftLaw Q T
    obtain ⟨z₀⟩ := trace_exists_of_fullTraceNull hQa t
    have hV (k : SupportedLifts Q T) : (V k).map p=ν := hQ k.1
    obtain ⟨e,he⟩ := finite_trace_payoff_attainment hp hV
      (supportedLiftLaw_complete hQc T (C.measurable j))
      (supportedLiftLaw_traceNull hp hQ hQc z₀ hQa T (C.measurable j) t₀)
      ((hAtom.mono (subset_univ (D.cells j))).restrict_is_atomless (D.measurable j)) (g j) (hg j) (hB j) t₀
    let z : TraceLiftIndex Q p := ⟨e.1.1,e.2⟩
    obtain ⟨d,hd⟩ := baseCutTrace_extends hp hP hFull (D.measurable j) e₀ z
    refine ⟨d,hd.symm ▸ e.1.2,fun k => ?_⟩
    have hw := lintegral_trace_payoff_eq (g j) (hg j) (hB j) (V e.1) (V t₀) he k
    change (∫⁻ s,g j k s ∂Q z.1)=∫⁻ s,g j k s ∂Q t at hw
    exact hd.symm ▸ ht.symm ▸ hw
  choose d hd using hE
  obtain ⟨w,hw⟩ := tracePasting_partition_cuts hp hP hFull D d e₀
  let L (j : ℕ) := (P w.1).restrict (p ⁻¹' D.cells j)
  have hL₀ (j : ℕ) : L j (C.cells j)ᶜ=0 := by
    unfold L
    rw [hw]
    exact (hd j).1
  have hSum : Measure.sum L=P w.1 := by
    change Measure.sum (fun j => (P w.1).restrict (p ⁻¹' D.cells j))=P w.1
    rw [← Measure.restrict_iUnion (fun j k hjk => (D.disjoint hjk).preimage p)
      (fun j => hp (D.measurable j)),← preimage_iUnion,D.cover,preimage_univ,Measure.restrict_univ]
  have hCut (j : ℕ) : (P w.1).restrict (C.cells j)=L j := by
    rw [← hSum,Measure.restrict_sum _ (C.measurable j)]
    apply Measure.ext
    intro B hBM
    rw [Measure.sum_apply _ hBM,tsum_eq_single j]
    · rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hL₀ j))]
    · intro k hk
      rw [Measure.restrict_apply hBM]
      exact measure_mono_null (fun _ hx hx' => disjoint_left.mp (C.disjoint hk.symm) hx.2 hx') (hL₀ k)
  have hMass (j : ℕ) : L j univ=μ (D.cells j) := by
    change ((P w.1).restrict (p ⁻¹' D.cells j)) univ=_
    rw [Measure.restrict_apply_univ,← Measure.map_apply hp (D.measurable j),hP]
  refine ⟨w,fun j => ?_,fun j k => ?_⟩
  · rw [← Measure.restrict_apply_univ,hCut,hMass]
    have hm := hD.1 j
    have hme : μ (D.cells j) = γ j univ := by
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top (γ j) _)).mp
      simpa only [measureReal_def,Measure.restrict_apply_univ] using hm
    unfold γ ρ at hme
    rwa [Measure.map_apply hp MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] at hme
  · rw [hCut]
    calc
      ∫⁻ s,g j k s ∂L j = ∫⁻ s,g j k s ∂π j := by
        unfold L
        rw [hw]
        exact (hd j).2 k
      _ = ∫⁻ x in D.cells j,q j k x ∂μ :=
        originalCellNormalize_moment hp (ρ j) μ (hsub j) (D.measurable j) (hSup j) (g j k) (hg j k) (hB j k)
      _ = ∫⁻ x,q j k x ∂γ j := by
        have hq := hD.2 j k
        have hF (ν : Measure X) [IsFiniteMeasure ν] : (∫⁻ x,q j k x ∂ν)≠∞ := by
          apply ne_top_of_le_ne_top (measure_ne_top ν univ)
          simpa using (lintegral_mono (μ:=ν) (boundedConditionalMean_le_one (ρ j) (g j k)))
        exact (ENNReal.toReal_eq_toReal_iff' (hF _) (hF _)).mp hq
      _ = ∫⁻ s in C.cells j,g j k s ∂P i := by
        have he := boundedConditionalMean_base_test hp (ρ j) (g j k) (hB j k) (A:=univ) MeasurableSet.univ
        simpa only [γ,q,ρ,Measure.restrict_univ,preimage_univ] using he

#print axioms countable_trace_lift_moments_nonnegative
end CountableLiftMoments

section LiteralRealMoments
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

theorem boundedRealMoment_normalized_integral (ρ : Measure S) [IsFiniteMeasure ρ]
    (f : S→ℝ) (hf : Measurable f) {M : ℝ} (hM : 0<M) (hB : ∀ s, |f s|≤M) :
    (∫⁻ s,ENNReal.ofReal ((f s+M)/(2*M)) ∂ρ).toReal =
      ((∫ s,f s ∂ρ)+ρ.real univ*M)/(2*M) := by
  have hInt : Integrable f ρ := Integrable.of_bound hf.aestronglyMeasurable M
    (Eventually.of_forall (fun s => by simpa [Real.norm_eq_abs] using hB s))
  have hn (s : S) : 0≤(f s+M)/(2*M) := by
    have h := (abs_le.mp (hB s)).1
    exact div_nonneg (by linarith) (by positivity)
  rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn)
    (((hf.add measurable_const).div measurable_const).aestronglyMeasurable),
    integral_div,integral_add hInt (integrable_const _),integral_const,smul_eq_mul]

include hp hP hFull in
/-- Literal Corollary 11.6.2, bounded real integrals on each cell of
one actual countable original-event partition. The list size, and the
bounds on individual payoff functions, can vary without any common cap. -/
theorem printed_11_6_2_additional_moment_constraints
    (hAtom : EventAtomlessOn μ (univ : Set X)) (hA : FullTraceAvailability P p μ)
    (i : Y) (C : MeasureCellPartition (univ : Set S) ℕ)
    {n : ℕ→ℕ} (f : (j : ℕ)→Fin (n j)→S→ℝ)
    (hf : ∀ j k,Measurable (f j k)) (hB : ∀ j k,∃ M : ℝ, 0<M ∧ ∀ s, |f j k s|≤M) :
    ∃ e : TraceLiftIndex P p, (∀ j,P e.1 (C.cells j)=P i (C.cells j)) ∧
      ∀ j k, (∫ s in C.cells j,f j k s ∂P e.1)=∫ s in C.cells j,f j k s ∂P i := by
  classical
  have H := (fullTraceAvailability_iff_null hp hP).mp hA
  choose M hn hM using hB
  let g (j : ℕ) (k : Fin (n j)) (s : S) := ENNReal.ofReal ((f j k s+M j k)/(2*M j k))
  have hg (j : ℕ) (k : Fin (n j)) : Measurable (g j k) :=
    (((hf j k).add measurable_const).div measurable_const).ennreal_ofReal
  have hG (j : ℕ) (k : Fin (n j)) (s : S) : g j k s≤1 := by
    apply ENNReal.ofReal_le_one.mpr
    apply (div_le_one (mul_pos (by norm_num : (0:ℝ)<2) (hn j k))).mpr
    have h := (abs_le.mp (hM j k s)).2
    linarith
  obtain ⟨e,he,hm⟩ := countable_trace_lift_moments_nonnegative hp hP hFull hAtom H i C g hg hG
  refine ⟨e,he,fun j k => ?_⟩
  have hh := congrArg ENNReal.toReal (hm j k)
  change (∫⁻ s,g j k s ∂(P e.1).restrict (C.cells j)).toReal =
    (∫⁻ s,g j k s ∂(P i).restrict (C.cells j)).toReal at hh
  simp only [g] at hh
  rw [boundedRealMoment_normalized_integral _ _ (hf j k) (hn j k) (hM j k),
      boundedRealMoment_normalized_integral _ _ (hf j k) (hn j k) (hM j k)] at hh
  have hEq := (div_left_inj' (mul_ne_zero (by norm_num : (2:ℝ)≠0) (hn j k).ne')).mp hh
  simp only [measureReal_def,Measure.restrict_apply_univ,he j] at hEq
  exact add_right_cancel hEq

#print axioms printed_11_6_2_additional_moment_constraints
end LiteralRealMoments

section ArbitraryCountablePartition
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {p : S→X} (hp : Measurable p)
variable {P : Y→Measure S} [∀ i, IsFiniteMeasure (P i)]
variable {μ : Measure X} [IsFiniteMeasure μ]
variable (hP : ∀ i, (P i).map p=μ)
variable (hFull : GeneratedCompleteLiftFamily P p μ)

include hp hP hFull in
/-- The arbitrary countable index form, allowing finite or empty
index types without a padding or enumeration assumption on the input. -/
theorem printed_11_6_2_arbitrary_countable_partition
    (hAtom : EventAtomlessOn μ (univ : Set X)) (hA : FullTraceAvailability P p μ)
    (i : Y) {I : Type*} [Countable I] (C : MeasureCellPartition (univ : Set S) I)
    {n : I→ℕ} (f : (j : I)→Fin (n j)→S→ℝ)
    (hf : ∀ j k,Measurable (f j k)) (hB : ∀ j k,∃ M : ℝ, 0<M ∧ ∀ s, |f j k s|≤M) :
    ∃ e : TraceLiftIndex P p, (∀ j,P e.1 (C.cells j)=P i (C.cells j)) ∧
      ∀ j k, (∫ s in C.cells j,f j k s ∂P e.1)=∫ s in C.cells j,f j k s ∂P i := by
  classical
  obtain ⟨b,hb⟩ := exists_injective_nat I
  let ix (m : ℕ) := if h : ∃ j,b j=m then some (Classical.choose h) else none
  have hi (j : I) : ix (b j)=some j := by
    have h : ∃ k,b k=b j := ⟨j,rfl⟩
    rw [show ix (b j)=some (Classical.choose h) from dite_eq_left h, hb (Classical.choose_spec h)]
  have hIx (m : ℕ) (j : I) (h : ix m=some j) : b j=m := by
    by_cases hm : ∃ k,b k=m
    · have he : Classical.choose hm=j := Option.some.inj ((dite_eq_left hm).symm.trans h)
      exact he ▸ Classical.choose_spec hm
    · have hh : none=some j := (dite_eq_right hm).symm.trans h
      contradiction
  let A (q : Option I) := q.elim ∅ C.cells
  let D : MeasureCellPartition (univ : Set S) ℕ :=
    ⟨fun m => A (ix m),fun m => by
      cases h : ix m with
      | none => simp [A]
      | some j => simpa [A,h] using C.measurable j,
      fun r s hrs => by
        change Disjoint (A (ix r)) (A (ix s))
        cases hr : ix r with
        | none => simp [A]
        | some j =>
          cases hs : ix s with
          | none => simp [A]
          | some k =>
            have hjk : j≠k := fun e => hrs ((hIx r j hr).symm.trans (e ▸ hIx s k hs))
            simpa [A,hr,hs] using C.disjoint hjk,
      by
        ext x
        refine ⟨fun _ => mem_univ _,fun hx => ?_⟩
        obtain ⟨j,hj⟩ := mem_iUnion.mp (C.cover.symm ▸ hx)
        exact mem_iUnion.mpr ⟨b j,(hi j).symm ▸ hj⟩⟩
  let n' (q : Option I) := q.elim 0 n
  let F : (q : Option I)→Fin (n' q)→S→ℝ :=
    fun q => match q with
    | none => fun j => Fin.elim0 j
    | some i => f i
  have hF (q : Option I) (k : Fin (n' q)) : Measurable (F q k) := by
    cases q with
    | none => exact Fin.elim0 k
    | some j => exact hf j k
  have hFB (q : Option I) (k : Fin (n' q)) : ∃ M : ℝ, 0<M ∧ ∀ s, |F q k s|≤M := by
    cases q with
    | none => exact Fin.elim0 k
    | some j => exact hB j k
  obtain ⟨e,he,hm⟩ := printed_11_6_2_additional_moment_constraints hp hP hFull hAtom hA i D
    (fun m => F (ix m)) (fun m => hF (ix m)) (fun m => hFB (ix m))
  refine ⟨e,fun j => ?_,fun j k => ?_⟩
  · have h := he (b j)
    change P e.1 (A (ix (b j)))=P i (A (ix (b j))) at h
    rwa [hi j] at h
  · have h := hm (b j)
    change ∀ k : Fin (n' (ix (b j))),
      (∫ s in A (ix (b j)),F (ix (b j)) k s ∂P e.1)=∫ s in A (ix (b j)),F (ix (b j)) k s ∂P i at h
    rw [hi j] at h
    exact h k

#print axioms printed_11_6_2_arbitrary_countable_partition
end ArbitraryCountablePartition
end
end InvariantsAndUniversality.MeasureGeometry
