module
public import PrintedOneFairCoinExact
public import FairBinaryGlobalSectionUpper
public import PrintedOddsAdditiveSubgroups
public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import all PrintedOddsAdditiveSubgroups
import all PrintedOneFairCoinExact
import all FairBinaryGlobalSectionUpper
import all MetricDecoding
public section

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology BigOperators
namespace InvariantsAndUniversality.MeasureGeometry
noncomputable section
section OddsExactComparison
universe us uo uy uk
variable {S : Type us} {Ω : Type uo} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
variable {D : PositiveBandArrow T P}
variable {K : Set S→Type uk} {G : (C : Set S)→K C→Measure Ω}
variable [∀ C i,IsFiniteMeasure (G C i)]
open InvariantsAndUniversality.StatisticalExperiments
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000

/-- The printed odds test written by the weighted overlap. At equal
nominal masses the equivalent variation formulation is proved below. -/
def ExactOddsTest (P : Y→Measure S) (T : Y→Measure Ω) (c : ℝ≥0) : Prop :=
  ∀ i j,(c • T i⊓T j) univ=(c • P i⊓P j) univ

theorem exactOddsTest_iff_signedVariation (hM : ∀ i,T i univ=P i univ) (c : ℝ≥0) :
    ExactOddsTest P T c ↔ ∀ i j,
      (((c • T i).toSignedMeasure-(T j).toSignedMeasure).totalVariation univ).toReal =
      (((c • P i).toSignedMeasure-(P j).toSignedMeasure).totalVariation univ).toReal := by
  constructor
  · intro h i j
    have h₁ := finite_signed_diff_TV_add_meet (c • T i) (T j)
    have h₂ := finite_signed_diff_TV_add_meet (c • P i) (P j)
    simp only [Measure.smul_apply,hM] at h₁ h₂
    rw [h i j,←h₂] at h₁
    have hb := ENNReal.add_ne_top.mpr
      ⟨measure_ne_top (c • P i⊓P j) univ,measure_ne_top (c • P i⊓P j) univ⟩
    exact congrArg ENNReal.toReal ((ENNReal.add_left_inj hb).mp h₁)
  · intro h i j
    have h₁ := finite_signed_diff_TV_add_meet (c • T i) (T j)
    have h₂ := finite_signed_diff_TV_add_meet (c • P i) (P j)
    have h₃ := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (h i j)
    simp only [Measure.smul_apply,hM] at h₁ h₂
    rw [h₃,←h₂] at h₁
    have hv := (ENNReal.add_right_inj (measure_ne_top
      ((c • P i).toSignedMeasure-(P j).toSignedMeasure).totalVariation univ)).mp h₁
    rw [←two_mul,←two_mul,mul_comm (2:ℝ≥0∞),mul_comm (2:ℝ≥0∞)] at hv
    exact (ENNReal.mul_left_inj (by norm_num) (by norm_num)).mp hv

theorem exactOdds_readout_meet (hRead : ExactProjectionReadout G D)
    (hRow : ∀ i,D.map (T i)=P i) {c : ℝ≥0} (hTest : ExactOddsTest P T c) (i j : Y) :
    D.map (c • T i⊓T j)=c • P i⊓P j := by
  let v := c • T i⊓T j
  letI : IsFiniteMeasure v := isFiniteMeasure_of_le (T j) inf_le_right
  letI : IsFiniteMeasure (D.map v) := hRead.finite _
  change D.map v=_
  refine Measure.eq_of_le_of_measure_univ_eq ?_ ?_
  · have h₁ := readout_originalDecoder_mono hRead (inf_le_left : v≤c • T i)
    have h₂ := readout_originalDecoder_mono hRead (inf_le_right : v≤T j)
    rw [D.smul,hRow i] at h₁
    rw [hRow j] at h₂
    exact le_inf h₁ h₂
  · rw [hRead.imageMass v ((CountablyGeneratedAC.generator T j).mono inf_le_right)]
    exact hTest i j

theorem exactOdds_recorded_local_order (hRead : ExactProjectionReadout G D)
    (hRow : ∀ i,D.map (T i)=P i) {c : ℝ≥0} (hTest : ExactOddsTest P T c) (i j : Y)
    {C : Set S} (hC : MeasurableSet C) (hOrd : c • (P i).restrict C ≤ (P j).restrict C) :
    c • finiteBandPart (G C) (T i)≤finiteBandPart (G C) (T j) := by
  let v := c • T i
  let w := v⊓T j
  let H := G C
  letI : IsFiniteMeasure v := (T i).smul_finite ENNReal.coe_ne_top
  letI : IsFiniteMeasure w := isFiniteMeasure_of_le (T j) inf_le_right
  have hv : CountablyGeneratedAC T v := (CountablyGeneratedAC.generator T i).smul _
  have hw : CountablyGeneratedAC T w := hv.mono inf_le_left
  have he : finiteBandPart H w=finiteBandPart H v := by
    refine Measure.eq_of_le_of_measure_univ_eq ?_ ?_
    · exact finiteBandPart_greatest _ (finiteBandPart_mem _ _) ((finiteBandPart_le _ _).trans inf_le_left)
    · rw [←hRead.imageMass _ (hw.mono (finiteBandPart_le _ _)),
        ←hRead.imageMass _ (hv.mono (finiteBandPart_le _ _))]
      rw [hRead.restrict _ hC,hRead.restrict _ hC]
      have hW : D.map w=c • P i⊓P j := exactOdds_readout_meet hRead hRow hTest i j
      have hV : D.map v=c • P i := (D.smul _ _).trans (congrArg (c • ·) (hRow i))
      rw [hW,hV,finite_measure_restrict_meet _ _ hC,Measure.restrict_smul,inf_eq_left.mpr hOrd]
  rw [←finiteBandPart_smul_nnreal,←he]
  exact finiteBandPart_greatest _ (finiteBandPart_mem _ _) ((finiteBandPart_le _ _).trans inf_le_right)

#print axioms exactOddsTest_iff_signedVariation
#print axioms exactOdds_recorded_local_order
end OddsExactComparison

section OddsExactSeparatedFill
universe us uo uy uk ub
variable {S : Type us} {Ω : Type uo} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
variable {D : PositiveBandArrow T P}
variable {K : Set S→Type uk} {G : (C : Set S)→K C→Measure Ω}
variable [∀ C i,IsFiniteMeasure (G C i)]
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
variable {B : Type ub} [MeasurableSpace B] {p : S→B} {μ : Measure B} [IsFiniteMeasure μ]
variable [Nonempty Y]

theorem oddsFill_disjoint_spare (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (u : Measure S) [IsFiniteMeasure u]
    (hu : InMeasureSolidHull P p μ u) (r : Y)
    {C : Set S} (_hC : MeasurableSet C) (huC : u Cᶜ=0) (hrC : P r C=0) :
    ∃ i,(P i).restrict C=u := by
  let m := μ-u.map p
  have hac : m≪μ := (Measure.sub_le (μ:=μ) (ν:=u.map p)).absolutelyContinuous
  letI : IsFiniteMeasure m := isFiniteMeasure_of_le μ Measure.sub_le
  let v := baseDensityRow p μ (P r) m
  have hVm : v.map p=m := baseDensityRow_map hp (hP r) hac
  letI : IsFiniteMeasure v := baseDensityRow_finite hp (hP r) hac
  have hA : v≪P r := baseDensityRow_AC _ _ _ _
  have hMap : (u+v).map p=μ := by
    rw [Measure.map_add _ _ hp,hVm,add_comm]
    exact Measure.sub_add_cancel_of_le hu.2
  obtain ⟨i,hi⟩ := hFull (u+v) (hu.1.add ((CountablyGeneratedAC.generator P r).trans_ac hA)) hMap
  use i
  rw [hi,Measure.restrict_add,Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr huC),
    Measure.restrict_eq_zero.mpr (hA hrC),add_zero]

theorem exactOdds_homogeneous_with_spare (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    (hRead : ExactProjectionReadout G D) (hRow : ∀ i,D.map (T i)=P i)
    (E : Measure S→Measure Ω)
    (hER : ∀ i,E (P i)=T i)
    (hEF : ∀ u,InMeasureSolidHull P p μ u→IsFiniteMeasure (E u))
    (hEM : ∀ u,InMeasureSolidHull P p μ u→E u univ=u univ)
    (hCut : ∀ u (hu : InMeasureSolidHull P p μ u) (C : Set S),MeasurableSet C→
      letI := hEF u hu
      E (u.restrict C)=finiteBandPart (G C) (E u))
    (c : ℝ≥0) (hT : ExactOddsTest P T c) {u : Measure S} [IsFiniteMeasure u]
    (hu : InMeasureSolidHull P p μ u) (hcu : InMeasureSolidHull P p μ (c • u))
    (r : Y) (hSpare : u⟂ₘP r) :
    E (c • u)=c • E u := by
  obtain ⟨A,hA,huA,hrA⟩ := hSpare
  let C := Aᶜ
  have hC : MeasurableSet C := hA.compl
  have huC : u Cᶜ=0 := by simpa only [C,compl_compl] using huA
  have hrC : P r C=0 := hrA
  obtain ⟨i,hi⟩ := oddsFill_disjoint_spare hp hP hFull u hu r hC huC hrC
  letI : IsFiniteMeasure (c • u) := u.smul_finite ENNReal.coe_ne_top
  have hcuC : (c • u) Cᶜ=0 := by
    change (c:ℝ≥0∞)*u Cᶜ=0
    rw [huC,mul_zero]
  obtain ⟨j,hj⟩ := oddsFill_disjoint_spare hp hP hFull (c • u) hcu r hC hcuC hrC
  have ht := exactOdds_recorded_local_order hRead hRow hT i j hC (by rw [hi,hj])
  have hEi := hCut (P i) ⟨CountablyGeneratedAC.generator P i,(hP i).le⟩ C hC
  have hEj := hCut (P j) ⟨CountablyGeneratedAC.generator P j,(hP j).le⟩ C hC
  have hiHull : InMeasureSolidHull P p μ (P i) := ⟨CountablyGeneratedAC.generator P i,(hP i).le⟩
  have hjHull : InMeasureSolidHull P p μ (P j) := ⟨CountablyGeneratedAC.generator P j,(hP j).le⟩
  letI := hEF (P i) hiHull
  letI := hEF (P j) hjHull
  have hEi' : E u=finiteBandPart (G C) (T i) :=
    ((congrArg E hi).symm.trans hEi).trans (finiteDecoder_congr (D:=finiteBandPart (G C)) _ _ (hER i))
  have hEj' : E (c • u)=finiteBandPart (G C) (T j) :=
    ((congrArg E hj).symm.trans hEj).trans (finiteDecoder_congr (D:=finiteBandPart (G C)) _ _ (hER j))
  rw [←hEi',←hEj'] at ht
  letI : IsFiniteMeasure (E u) := hEF u hu
  letI : IsFiniteMeasure (E (c • u)) := hEF _ hcu
  have hEq : (c • E u) univ=E (c • u) univ := by
    simp only [hEM _ hcu,Measure.smul_apply,hEM _ hu]
  exact (Measure.eq_of_le_of_measure_univ_eq ht hEq).symm

#print axioms oddsFill_disjoint_spare
#print axioms exactOdds_homogeneous_with_spare
end OddsExactSeparatedFill


section OddsExactDensity
universe us uo ub uy
variable {S : Type us} {Ω : Type uo} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y→Measure S} {T : Y→Measure Ω} {p : S→B} {μ : Measure B}
variable [IsFiniteMeasure μ] [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000

def oddsExp (t : ℝ) : ℝ≥0 := (Real.exp t).toNNReal

theorem oddsExp_coe (t : ℝ) : (oddsExp t:ℝ)=Real.exp t :=
  Real.coe_toNNReal _ (Real.exp_nonneg _)

theorem oddsExp_add (t s : ℝ) : oddsExp (t+s)=oddsExp t*oddsExp s := by
  simp only [oddsExp,Real.exp_add,Real.toNNReal_mul (Real.exp_nonneg _)]

@[simp] theorem oddsExp_zero : oddsExp 0=1 := by simp [oddsExp]
theorem oddsExp_pos (t : ℝ) : 0<oddsExp t := by
  have h : (0:ℝ)<(oddsExp t:ℝ) := by rw [oddsExp_coe]; exact Real.exp_pos t
  exact_mod_cast h

theorem oddsExp_mono : Monotone oddsExp := fun _ _ h=> Real.toNNReal_mono (Real.exp_le_exp.mpr h)

theorem oddsMeasure_smul_mono (u : Measure S) : Monotone (fun c : ℝ≥0=>c • u) := by
  intro c d h A
  change (c:ℝ≥0∞)*u A≤(d:ℝ≥0∞)*u A
  gcongr

def OddsHullHomogeneous (P : Y→Measure S) (p : S→B) (μ : Measure B)
    (E : Measure S→Measure Ω) (c : ℝ≥0) : Prop :=
  ∀ u : Measure S,InMeasureSolidHull P p μ u→InMeasureSolidHull P p μ (c • u)→
    E (c • u)=c • E u

def oddsHullGoodSubgroup (hp : Measurable p) (P : Y→Measure S) (μ : Measure B)
    (E : Measure S→Measure Ω) : AddSubgroup ℝ where
  carrier := {t | OddsHullHomogeneous P p μ E (oddsExp t)}
  zero_mem' := by
    change OddsHullHomogeneous P p μ E (oddsExp 0)
    rw [oddsExp_zero]
    intro u _ _
    simp only [one_smul]
  add_mem' := by
    intro t s ht hs
    change OddsHullHomogeneous P p μ E (oddsExp t) at ht
    change OddsHullHomogeneous P p μ E (oddsExp s) at hs
    change OddsHullHomogeneous P p μ E (oddsExp (t+s))
    rw [oddsExp_add]
    intro u hu htu
    by_cases h : oddsExp t≤1
    · have htU : InMeasureSolidHull P p μ (oddsExp t • u) :=
        hu.downward hp (by simpa only [one_smul] using oddsMeasure_smul_mono u h)
      have hsU : InMeasureSolidHull P p μ (oddsExp s • (oddsExp t • u)) := by
        rwa [smul_smul,mul_comm]
      rw [mul_comm,←smul_smul,hs _ htU hsU,ht _ hu htU,smul_smul,mul_comm]
    · have hLe : oddsExp s≤oddsExp t*oddsExp s := by
        have hs' := mul_le_mul_right (le_of_not_ge h) (oddsExp s)
        simpa only [mul_one,mul_comm (oddsExp s) (oddsExp t)] using hs'
      have hsU := htu.downward hp (oddsMeasure_smul_mono u hLe)
      have htU : InMeasureSolidHull P p μ (oddsExp t • (oddsExp s • u)) := by rwa [smul_smul]
      rw [←smul_smul,ht _ hsU htU,hs _ hu hsU,smul_smul]
  neg_mem' := by
    intro t ht
    change OddsHullHomogeneous P p μ E (oddsExp t) at ht
    change OddsHullHomogeneous P p μ E (oddsExp (-t))
    intro u hu htu
    have hR : oddsExp t*oddsExp (-t)=1 := by rw [←oddsExp_add,add_neg_cancel,oddsExp_zero]
    have he : oddsExp t • (oddsExp (-t) • u)=u := by rw [smul_smul,hR,one_smul]
    have hE := ht _ htu (he.symm ▸ hu)
    rw [he] at hE
    have hE' := congrArg (fun ν : Measure Ω=>oddsExp (-t) • ν) hE
    rw [smul_smul,mul_comm,hR,one_smul] at hE'
    exact hE'.symm

theorem oddsGoodSubgroup_of_tested (hp : Measurable p) (E : Measure S→Measure Ω)
    (L : Set ℝ) (hL : ∀ t∈L,OddsHullHomogeneous P p μ E (oddsExp t)) :
    AddSubgroup.closure L ≤ oddsHullGoodSubgroup hp P μ E := by
  rw [AddSubgroup.closure_le]
  exact hL

theorem oddsHullContinuous_from_dense (hp : Measurable p) (E : Measure S→Measure Ω)
    (hF : ∀ u,InMeasureSolidHull P p μ u→IsFiniteMeasure (E u))
    (hMon : ∀ u v,InMeasureSolidHull P p μ u→InMeasureSolidHull P p μ v→u≤v→E u≤E v)
    (hDense : Dense (oddsHullGoodSubgroup hp P μ E : Set ℝ)) {t : ℝ} (ht : t≤0) :
    OddsHullHomogeneous P p μ E (oddsExp t) := by
  by_cases ht₀ : t=0
  · subst t
    exact (oddsHullGoodSubgroup hp P μ E).zero_mem
  have ht' : t<0 := lt_of_le_of_ne ht ht₀
  intro u hu htu
  letI : IsFiniteMeasure (E u) := hF u hu
  letI : IsFiniteMeasure (E (oddsExp t • u)) := hF _ htu
  have hFilt (s : ℝ) (hs : s≤0) : InMeasureSolidHull P p μ (oddsExp s • u) :=
    hu.downward hp (by simpa only [oddsExp_zero,one_smul] using oddsMeasure_smul_mono u (oddsExp_mono hs))
  ext A hA
  let m := (E u A).toReal
  let f := fun t : ℝ=>Real.exp t*m
  have hf : Continuous f := Real.continuous_exp.mul continuous_const
  have hVal (s : ℝ) : ((oddsExp s • E u) A).toReal=f s := by
    change ((oddsExp s:ℝ≥0∞)*E u A).toReal=_
    rw [ENNReal.toReal_mul,ENNReal.coe_toReal,oddsExp_coe]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [hVal]
  apply le_antisymm
  · by_contra! h
    have hN : {s | f s<(E (oddsExp t • u) A).toReal}∈𝓝 t :=
      (isOpen_lt hf continuous_const).mem_nhds h
    obtain ⟨δ,hδ,hSub⟩ := Metric.mem_nhds_iff.mp hN
    have htM : t<min 0 (t+δ) := lt_min ht' (by linarith)
    obtain ⟨s,hS,hs,hs'⟩ := hDense.exists_between htM
    have hBall : s∈Metric.ball t δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hs)]
      linarith [lt_of_lt_of_le hs' (min_le_right (0:ℝ) (t+δ))]
    have he : E (oddsExp s • u)=oddsExp s • E u := hS u hu (hFilt s (hs'.le.trans (min_le_left _ _)))
    have hLe := hMon _ _ htu (hFilt s (hs'.le.trans (min_le_left _ _)))
      (oddsMeasure_smul_mono u (oddsExp_mono hs.le)) A
    rw [he] at hLe
    have hh := ENNReal.toReal_mono (measure_ne_top (oddsExp s • E u) _) hLe
    rw [hVal] at hh
    exact (not_lt_of_ge hh) (hSub hBall)
  · by_contra! h
    have hN : {s | (E (oddsExp t • u) A).toReal<f s}∈𝓝 t :=
      (isOpen_lt continuous_const hf).mem_nhds h
    obtain ⟨δ,hδ,hSub⟩ := Metric.mem_nhds_iff.mp hN
    obtain ⟨s,hS,hs,hs'⟩ := hDense.exists_between (show t-δ<t by linarith)
    have hBall : s∈Metric.ball t δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hs')]
      linarith
    have he : E (oddsExp s • u)=oddsExp s • E u := hS u hu (hFilt s (hs'.le.trans ht))
    have hLe := hMon _ _ (hFilt s (hs'.le.trans ht)) htu
      (oddsMeasure_smul_mono u (oddsExp_mono hs'.le)) A
    rw [he] at hLe
    have hh := ENNReal.toReal_mono (measure_ne_top (E (oddsExp t • u)) _) hLe
    rw [hVal] at hh
    exact (not_lt_of_ge hh) (hSub hBall)

#print axioms oddsHullGoodSubgroup
#print axioms oddsHullContinuous_from_dense
end OddsExactDensity


section OddsTwoSparePhysical
universe us uo ub uy
variable {S : Type us} {Ω : Type uo} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y→Measure S} {T : Y→Measure Ω} {p : S→B} {μ : Measure B}
variable [IsFiniteMeasure μ] [∀ i,IsFiniteMeasure (P i)] [Nonempty Y]
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000
theorem oddsComplete_partialRow (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) {A : Set B} (hA : MeasurableSet A)
    {r : Measure S} (hr : PartialAvailableRow P p μ A r) :
    ∃ i,(P i).restrict (p ⁻¹' A)=r := by
  let j : Y := Classical.choice ‹Nonempty Y›
  let v := r+(P j).restrict (p ⁻¹' Aᶜ)
  letI : IsFiniteMeasure r := measure_solidHull_finite hp (hr.2.trans_le Measure.restrict_le_self)
  have hr₀ : r (p ⁻¹' A)ᶜ=0 := by
    rw [←preimage_compl,←Measure.map_apply hp hA.compl,hr.2,
      Measure.restrict_apply hA.compl,compl_inter_self,measure_empty]
  have hμ : v.map p=μ := by
    change (r+(P j).restrict (p ⁻¹' Aᶜ)).map p=μ
    rw [Measure.map_add _ _ hp,hr.2,←Measure.restrict_map hp hA.compl,hP j,
      Measure.restrict_add_restrict_compl hA]
  obtain ⟨i,hi⟩ := hFull v (hr.1.add ((CountablyGeneratedAC.generator P j).mono Measure.restrict_le_self)) hμ
  use i
  rw [hi]
  change (r+(P j).restrict (p ⁻¹' Aᶜ)).restrict (p ⁻¹' A)=r
  rw [Measure.restrict_add,Measure.restrict_restrict (hp hA),←preimage_inter,inter_compl_self,
    preimage_empty,Measure.restrict_empty,add_zero,Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hr₀)]

theorem oddsRestrictCompl_singular (u : Measure S) {C : Set S} (hC : MeasurableSet C) :
    u.restrict C ⟂ₘ u.restrict Cᶜ := by
  refine ⟨Cᶜ,hC.compl,?_⟩
  simp [Measure.restrict_apply, hC, hC.compl]

theorem oddsHomogeneous_split_on_event (_hp : Measurable p) (E : Measure S→Measure Ω)
    (hAdd : ∀ {v w},InMeasureSolidHull P p μ (v+w)→v⟂ₘw→E (v+w)=E v+E w)
    (c : ℝ≥0) (u : Measure S) (hu : InMeasureSolidHull P p μ u)
    (hcu : InMeasureSolidHull P p μ (c • u))
    {C : Set S} (hC : MeasurableSet C)
    (h₁ : E (c • u.restrict C)=c • E (u.restrict C))
    (h₂ : E (c • u.restrict Cᶜ)=c • E (u.restrict Cᶜ)) :
    E (c • u)=c • E u := by
  have hse := Measure.restrict_add_restrict_compl (μ:=u) hC
  have hσ := oddsRestrictCompl_singular u hC
  have hs : c • u.restrict C ⟂ₘ c • u.restrict Cᶜ := ((hσ.smul_nnreal c).symm.smul_nnreal c).symm
  have he := (smul_add c (u.restrict C) (u.restrict Cᶜ)).symm.trans (congrArg (c • ·) hse)
  have e₁ := hAdd (hse.symm ▸ hu) hσ
  have e₂ := hAdd (he.symm ▸ hcu) hs
  rw [hse] at e₁
  rw [he,h₁,h₂,←smul_add,←e₁] at e₂
  exact e₂

theorem oddsHomogeneous_of_two_restricted_spares
    (hp : Measurable p) (E : Measure S→Measure Ω)
    (hAdd : ∀ {v w},InMeasureSolidHull P p μ (v+w)→v⟂ₘw→E (v+w)=E v+E w)
    (c : ℝ≥0)
    (hSpare : ∀ u,InMeasureSolidHull P p μ u→InMeasureSolidHull P p μ (c • u)→
      ∀ i,u⟂ₘP i → E (c • u)=c • E u)
    {A : Set S} (hA : MeasurableSet A) {i j : Y} (hSing : (P i).restrict A ⟂ₘ (P j).restrict A)
    {u : Measure S} (hU : u Aᶜ=0) (hu : InMeasureSolidHull P p μ u)
    (hcu : InMeasureSolidHull P p μ (c • u)) :
    E (c • u)=c • E u := by
  obtain ⟨C,hC,hCi,hCj⟩ := hSing
  have hCut (B₀ : Set S) (hB : MeasurableSet B₀) (k : Y)
      (hk : (P k).restrict A B₀=0) : u.restrict B₀⟂ₘP k := by
    have hAB := hB.inter hA
    refine ⟨(B₀∩A)ᶜ,hAB.compl,?_ ,?_⟩
    · rw [Measure.restrict_apply hAB.compl]
      exact measure_mono_null (fun x hx=>by
        intro hxA
        exact hx.1 ⟨hx.2,hxA⟩) hU
    · simpa only [compl_compl,Measure.restrict_apply hB] using hk
  have hOn (B₀ : Set S) (hB : MeasurableSet B₀) (k : Y) (hk : (P k).restrict A B₀=0) :
      E (c • u.restrict B₀)=c • E (u.restrict B₀) := by
    apply hSpare _ (hu.downward hp Measure.restrict_le_self) ?_ k (hCut B₀ hB k hk)
    rw [←Measure.restrict_smul]
    exact hcu.downward hp Measure.restrict_le_self
  exact oddsHomogeneous_split_on_event hp E hAdd c u hu hcu hC
    (hOn C hC i hCi) (hOn Cᶜ hC.compl j hCj)

#print axioms oddsComplete_partialRow
#print axioms oddsHomogeneous_of_two_restricted_spares
end OddsTwoSparePhysical


section OddsHullDecoderAdapter
universe us uo ub uy uk
variable {S : Type us} {Ω : Type uo} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y→Measure S} {T : Y→Measure Ω} {p : S→B} {μ : Measure B}
variable [IsFiniteMeasure μ] [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
variable {D : PositiveBandArrow T P}
variable {K : Set S→Type uk} {G : (C : Set S)→K C→Measure Ω}
variable [∀ C i,IsFiniteMeasure (G C i)]
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 850000

structure OddsHullReading (D : PositiveBandArrow T P) (E : Measure S→Measure Ω) (p : S→B) (μ : Measure B) : Prop where
  finite : ∀ u,InMeasureSolidHull P p μ u→IsFiniteMeasure (E u)
  image : ∀ u,InMeasureSolidHull P p μ u→CountablyGeneratedAC T (E u)
  recover : ∀ u (hu : InMeasureSolidHull P p μ u), @D.map (E u) (finite _ hu)=u
  row : ∀ i,E (P i)=T i
  mass : ∀ u,InMeasureSolidHull P p μ u→E u univ=u univ
  inf : ∀ u v,InMeasureSolidHull P p μ u→InMeasureSolidHull P p μ v→ E (u⊓v)=E u⊓E v
  addDisjoint : ∀ {u v},InMeasureSolidHull P p μ (u+v)→u⟂ₘv→E (u+v)=E u+E v

theorem OddsHullReading.mono {E : Measure S→Measure Ω} (h : OddsHullReading D E p μ)
    {u v : Measure S} (hu : InMeasureSolidHull P p μ u) (hv : InMeasureSolidHull P p μ v) (hLe : u≤v) :
    E u≤E v := by
  have he := h.inf u v hu hv
  rw [inf_eq_left.mpr hLe] at he
  exact le_of_inf_eq he.symm

theorem OddsHullReading.original_cut (hp : Measurable p) {E : Measure S→Measure Ω} (h : OddsHullReading D E p μ)
    (hRead : ExactProjectionReadout G D) (u : Measure S) (hu : InMeasureSolidHull P p μ u)
    {C : Set S} (hC : MeasurableSet C) :
    letI := h.finite u hu
    E (u.restrict C)=finiteBandPart (G C) (E u) := by
  let a := u.restrict C
  have ha := hu.downward hp (Measure.restrict_le_self (μ:=u) (s:=C))
  letI := h.finite u hu
  letI := h.finite a ha
  let H := G C
  have hMass (v : Measure S) (hv : InMeasureSolidHull P p μ v) :
      letI := h.finite v hv
      finiteBandPart H (E v) univ=(v.restrict C) univ := by
    letI := h.finite v hv
    rw [←hRead.imageMass _ ((h.image _ hv).mono (finiteBandPart_le _ _)),
      hRead.restrict _ hC,h.recover _ hv]
  have he : finiteBandPart H (E a)=E a := by
    refine Measure.eq_of_le_of_measure_univ_eq (finiteBandPart_le _ _) ?_
    rw [hMass a ha,h.mass a ha]
    simp only [a,Measure.restrict_restrict hC,inter_self]
  have hm := h.mono ha hu (Measure.restrict_le_self (μ:=u) (s:=C))
  change E a=_
  refine Measure.eq_of_le_of_measure_univ_eq (finiteBandPart_greatest _ ?_ hm) ?_
  · rw [←he]
    exact finiteBandPart_mem _ _
  · exact (h.mass a ha).trans (hMass u hu).symm

noncomputable def oddsOriginalEventFamily (hp : Measurable p) (C : Set S)
    (r : SupportedPartialRow (measurablePullbackBase hp) P C) : Measure Ω :=
  eventBandReadoutFamily (measurablePullbackBase hp) P T C r

instance oddsOriginalEventFamily_finite (hp : Measurable p) :
    ∀ C r,IsFiniteMeasure (oddsOriginalEventFamily (P:=P) (T:=T) hp C r) := by
  intro C r
  change IsFiniteMeasure (recoveredBandProjection (cutChanges P T r.patch) (T r.row))
  rw [recoveredBandProjection_eq]
  infer_instance

theorem oddsOriginalEvent_readout (hp : Measurable p)
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map) :
    ExactProjectionReadout (oddsOriginalEventFamily (P:=P) (T:=T) hp) D := by
  let G := oddsOriginalEventFamily (P:=P) (T:=T) hp
  refine ⟨?_,?_,originalDecoder_isFiniteMeasure hD,hD.imageMass⟩
  · intro a _ C hC
    have he : D.map a C=recoveredBandProjection (G C) a univ := hD.readout a hC
    rwa [recoveredBandProjection_eq] at he
  · intro a _ C hC
    have he : D.map (recoveredBandProjection (G C) a)=(D.map a).restrict C := hD.restrict a hC
    exact (finiteDecoder_congr (D:=D.map) _ _ (recoveredBandProjection_eq (G C) a).symm).trans he

theorem oddsUnmarkedHullReading (hp : Measurable p) {E : Measure S→Measure Ω}
    (hE : NonlinearMeasureSolidExtensionSpec P p hp μ T D.map D.toSignedLinear E) :
    OddsHullReading D E p μ :=
  ⟨hE.finite,hE.image,hE.recover,hE.row,hE.mass,hE.inf,
    fun {_ _} h hs=>unmarked_nonlinear_disjoint_add hp hE h hs⟩

theorem oddsMarkedHullReading (hp : Measurable p) {q : Ω→B} (hq : Measurable q) {E : Measure S→Measure Ω}
    (hE : MarkedGlobalNonlinearSpec P T p q μ D.map E) :
    OddsHullReading D E p μ := by
  refine ⟨hE.finite,hE.mem,hE.recover,hE.row,?_,hE.inf,fun {_ _} h hs=>marked_nonlinear_disjoint_add hp hq hE h hs⟩
  intro u hu
  have hm := congrArg (fun v : Measure B=>v univ) (hE.base u hu)
  simpa only [Measure.map_apply hp MeasurableSet.univ,Measure.map_apply hq MeasurableSet.univ,preimage_univ] using hm

theorem exactOdds_from_shrinking_on_hull (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
    {E : Measure S→Measure Ω} (hE : OddsHullReading D E p μ)
    {c : ℝ≥0} (hc : c≤1) (hHom : OddsHullHomogeneous P p μ E c) : ExactOddsTest P T c := by
  intro i j
  have hi : InMeasureSolidHull P p μ (P i) := ⟨CountablyGeneratedAC.generator P i,(hP i).le⟩
  have hj : InMeasureSolidHull P p μ (P j) := ⟨CountablyGeneratedAC.generator P j,(hP j).le⟩
  have hci := hi.downward hp (by simpa only [one_smul] using oddsMeasure_smul_mono (P i) hc)
  have hMeet := hE.inf (c • P i) (P j) hci hj
  have hHom' := hHom (P i) hi hci
  rw [hHom',hE.row,hE.row] at hMeet
  rw [←hMeet,hE.mass _ (hci.downward hp inf_le_left)]

theorem exactOddsTest_inv {c : ℝ≥0} (hc : c≠0) (h : ExactOddsTest P T c) :
    ExactOddsTest P T c⁻¹ := by
  intro i j
  apply (ENNReal.mul_right_inj (show (c:ℝ≥0∞)≠0 by exact_mod_cast hc) ENNReal.coe_ne_top).mp
  change (c • (c⁻¹ • T i⊓T j)) univ=(c • (c⁻¹ • P i⊓P j)) univ
  rw [smul_measure_nnreal_inf,smul_measure_nnreal_inf,smul_smul,smul_smul,mul_inv_cancel₀ hc,one_smul,one_smul]
  rw [inf_comm (T i),inf_comm (P i)]
  exact h j i

theorem exactOdds_all_from_dense_on_hull (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
    {E : Measure S→Measure Ω} (hE : OddsHullReading D E p μ)
    {L : Set ℝ} (hL : Dense (AddSubgroup.closure L : Set ℝ))
    (hHom : ∀ t∈L,OddsHullHomogeneous P p μ E (oddsExp t)) :
    ∀ (c : ℝ≥0),0<c→ExactOddsTest P T c := by
  have hDens : Dense (oddsHullGoodSubgroup hp P μ E : Set ℝ) :=
    hL.mono (oddsGoodSubgroup_of_tested hp E L hHom)
  have hSmall (c : ℝ≥0) (hc : 0<c) (hc₁ : c≤1) : ExactOddsTest P T c := by
    have hr : 0<(c:ℝ) := by exact_mod_cast hc
    have hz : Real.log (c:ℝ)≤0 := Real.log_nonpos hr.le (by exact_mod_cast hc₁)
    have hc' : oddsExp (Real.log (c:ℝ))=c := by simp only [oddsExp,Real.exp_log hr,Real.toNNReal_coe]
    apply exactOdds_from_shrinking_on_hull hp hP hE hc₁
    rw [←hc']
    exact oddsHullContinuous_from_dense hp E hE.finite (fun _ _ hu hv h=>hE.mono hu hv h) hDens hz
  intro c hc
  by_cases hc₁ : c≤1
  · exact hSmall c hc hc₁
  · have hcinv : 0<c⁻¹ := inv_pos.mpr hc
    simpa only [inv_inv] using exactOddsTest_inv hcinv.ne' (hSmall _ hcinv (inv_le_one_of_one_le₀ (le_of_not_ge hc₁)))

#print axioms OddsHullReading.original_cut
#print axioms exactOdds_all_from_dense_on_hull
end OddsHullDecoderAdapter


section OddsMarkedForcedStitch
universe us uo ub uy
variable {S : Type us} {Ω : Type uo} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y→Measure S} {T : Y→Measure Ω} {p : S→B} {q : Ω→B} {μ : Measure B}
variable [IsFiniteMeasure μ] [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)] [Nonempty Y]
variable {D : PositiveBandArrow T P}
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000

theorem oddsForced_restriction_AC (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
    {A : Set B} (hA : MeasurableSet A) (hTrace : UniformForcedTrace P p A)
    {ν : Measure S} (hν : CountablyGeneratedAC P ν) (j : Y) :
    ν.restrict (p ⁻¹' A)≪(P j).restrict (p ⁻¹' A) := by
  obtain ⟨I,hI,hAC⟩ := hν.restrict_family (hp hA)
  exact hAC.trans (Measure.absolutelyContinuous_sum_left
    (fun i : I=>(forcedSourceRows_coincide P hp μ hP hA hTrace i j).symm ▸ .rfl))

theorem oddsHomogeneous_marked_from_spare (hp : Measurable p) (hq : Measurable q)
    (hP : ∀ i,(P i).map p=μ) (hQ : ∀ i,(T i).map q=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {E : Measure S→Measure Ω} (hE : OddsHullReading D E p μ) (j : Y)
    (hPres : MarkedHullPrescription P T p q μ j E) (c : ℝ≥0)
    (hSpare : ∀ u,InMeasureSolidHull P p μ u→InMeasureSolidHull P p μ (c • u)→
      ∀ i,u⟂ₘP i → E (c • u)=c • E u) : OddsHullHomogeneous P p μ E c := by
  obtain ⟨J,hJ,hA,_,hTrace,⟨r,s,hr,hs,hR⟩,E₁,E₀,_,hE₀,hStitch,_⟩ := hPres
  let A := ⋃ i : J,availabilityCross P p μ i.1
  let C := p ⁻¹' A
  have hC : MeasurableSet C := hp hA
  have hF : p ⁻¹' Aᶜ=Cᶜ := rfl
  obtain ⟨i,hi⟩ := oddsComplete_partialRow hp hP hFull hA hr
  obtain ⟨k,hk⟩ := oddsComplete_partialRow hp hP hFull hA hs
  have hRows : (P i).restrict C ⟂ₘ (P k).restrict C := by change (P i).restrict (p ⁻¹' A) ⟂ₘ _; rw [hi,hk]; exact hR
  have h₀ : E₀ 0=0 := by
    have e := hE₀ (f:=fun _=>0) measurable_const
    change E₀ (((P j).restrict (p ⁻¹' Aᶜ)).withDensity (0:S→ℝ≥0∞)) =
      ((T j).restrict (q ⁻¹' Aᶜ)).withDensity (0:Ω→ℝ≥0∞) at e
    simpa only [withDensity_zero] using e
  have h₁ : E₁ 0=0 := by
    have hZ : E 0=0 := Measure.measure_univ_eq_zero.mp (hE.mass _ solidHull_zero)
    simpa only [hStitch,markedStitchedExtension,Measure.restrict_zero,h₀,add_zero] using hZ
  let θ := (T j).restrict (q ⁻¹' Aᶜ)
  have hθ : θ.map q=μ.restrict Aᶜ := by
    change ((T j).restrict (q ⁻¹' Aᶜ)).map q=_
    rw [←Measure.restrict_map hq hA.compl,hQ]
  have hForced (v : Measure S) (hv : InMeasureSolidHull P p μ v) (hV : v.restrict Cᶜ=v) :
      E v=recodeByBase p q (μ.restrict Aᶜ) θ v := by
    letI : IsFiniteMeasure v := measure_solidHull_finite hp hv.2
    have hAC := oddsForced_restriction_AC hp hP hA.compl hTrace hv.1 j
    rw [hF,hV] at hAC
    have hP₀ := markedForcedComponent_of_trace P T hp hq μ hP hQ hA.compl hTrace j
    have hv₀ := hP₀.uniqueSectionByBaseLinearity E₀ hE₀ v hAC
    have hNull : v C=0 := by
      have hh := congrArg (fun η : Measure S=>η C) hV.symm
      rw [Measure.restrict_apply hC,inter_compl_self,measure_empty] at hh
      exact hh
    rw [hStitch,markedStitchedExtension,hF,hV,Measure.restrict_eq_zero.mpr hNull,h₁,zero_add]
    exact hv₀
  intro u hu hcu
  refine oddsHomogeneous_split_on_event hp E hE.addDisjoint c u hu hcu hC ?_ ?_
  · apply oddsHomogeneous_of_two_restricted_spares hp E hE.addDisjoint c hSpare hC hRows
    · simp only [Measure.restrict_apply hC.compl,compl_inter_self,measure_empty]
    · exact hu.downward hp Measure.restrict_le_self
    · rw [←Measure.restrict_smul]
      exact hcu.downward hp Measure.restrict_le_self
  · let v := u.restrict Cᶜ
    have hv := hu.downward hp (Measure.restrict_le_self (μ:=u) (s:=Cᶜ))
    have hcv : InMeasureSolidHull P p μ (c • v) := by
      change InMeasureSolidHull P p μ (c • u.restrict Cᶜ)
      rw [←Measure.restrict_smul]
      exact hcu.downward hp Measure.restrict_le_self
    have hvR : v.restrict Cᶜ=v := by simp only [v,Measure.restrict_restrict hC.compl,inter_self]
    have hcvR : (c • v).restrict Cᶜ=c • v := by rw [Measure.restrict_smul,hvR]
    letI : IsFiniteMeasure v := measure_solidHull_finite hp hv.2
    exact (hForced _ hcv hcvR).trans
      ((recodeByBase_smul hp hq hθ c v).trans (congrArg (c • ·) (hForced v hv hvR).symm))

#print axioms oddsForced_restriction_AC
#print axioms oddsHomogeneous_marked_from_spare
end OddsMarkedForcedStitch


section OddsPriorIdentity
universe us uo uy
variable {S : Type us} {Ω : Type uo} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000

theorem exactOdds_all_fair_risk (h : ∀ c : ℝ≥0,0<c→ExactOddsTest P T c) :
    ∀ i j,fairBinaryRisk (P i) (P j)=fairBinaryRisk (T i) (T j) := by
  intro i j
  rw [fairPriorWeightedMeet_fairRisk,fairPriorWeightedMeet_fairRisk]
  apply intervalIntegral.integral_congr
  intro t hti
  have ht : t∈Icc (0:ℝ) 1 := by simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hti
  by_cases ht₀ : t=0
  · subst t
    simp only [fairPriorWeightedMeet,ENNReal.ofReal_zero,zero_smul,sub_zero,ENNReal.ofReal_one,one_smul]
    rw [show (0:Measure S)⊓P j=0 from le_antisymm inf_le_left bot_le,
      show (0:Measure Ω)⊓T j=0 from le_antisymm inf_le_left bot_le]
    rfl
  by_cases ht₁ : t=1
  · subst t
    simp only [fairPriorWeightedMeet,ENNReal.ofReal_one,one_smul,sub_self,ENNReal.ofReal_zero,zero_smul]
    rw [show P i⊓(0:Measure S)=0 from le_antisymm inf_le_right bot_le,
      show T i⊓(0:Measure Ω)=0 from le_antisymm inf_le_right bot_le]
    rfl
  have hL : 0<t := lt_of_le_of_ne ht.1 (Ne.symm ht₀)
  have hR : 0<1-t := sub_pos.mpr (lt_of_le_of_ne ht.2 ht₁)
  let w : ℝ≥0 := (1-t).toNNReal
  let c : ℝ≥0 := (t/(1-t)).toNNReal
  have hc : 0<c := Real.toNNReal_pos.mpr (div_pos hL hR)
  have hwc : w*c=t.toNNReal := by
    rw [←Real.toNNReal_mul hR.le]
    congr 1
    field_simp
  change (((ENNReal.ofReal t • P i)⊓(ENNReal.ofReal (1-t) • P j)) univ).toReal=
    (((ENNReal.ofReal t • T i)⊓(ENNReal.ofReal (1-t) • T j)) univ).toReal
  have he₁ : ENNReal.ofReal t=(t.toNNReal:ℝ≥0∞) := rfl
  have he₂ : ENNReal.ofReal (1-t)=(w:ℝ≥0∞) := rfl
  rw [he₁,he₂,←hwc]
  change (((w*c) • P i⊓w • P j) univ).toReal=(((w*c) • T i⊓w • T j) univ).toReal
  rw [←smul_smul,←smul_smul,←smul_measure_nnreal_inf,←smul_measure_nnreal_inf,
    Measure.smul_apply,Measure.smul_apply,h c hc i j]

#print axioms exactOdds_all_fair_risk
end OddsPriorIdentity


section OddsAffinityPhysical
universe us uo ub uy uk
variable {S : Type us} {Ω : Type uo} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y→Measure S} {T : Y→Measure Ω} {p : S→B} {μ : Measure B}
variable [IsFiniteMeasure μ] [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)] [Nonempty Y]
variable {D : PositiveBandArrow T P}
variable {K : Set S→Type uk} {G : (C : Set S)→K C→Measure Ω}
variable [∀ C i,IsFiniteMeasure (G C i)]
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

def OddsNominalAffine (P : Y→Measure S) (T : Y→Measure Ω) : Prop :=
  ∀ i j k (c d : ℝ≥0), c+d=1→P k=c • P i+d • P j→T k=c • T i+d • T j

theorem oddsAffine_homogeneous_with_spare (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (hRead : ExactProjectionReadout G D)
    {E : Measure S→Measure Ω} (hE : OddsHullReading D E p μ) (hAffine : OddsNominalAffine P T)
    {c : ℝ≥0} (hc : c≤1) (u : Measure S) (hu : InMeasureSolidHull P p μ u)
    (r : Y) (hSpare : u⟂ₘP r) :
    E (c • u)=c • E u := by
  letI : IsFiniteMeasure u := measure_solidHull_finite hp hu.2
  obtain ⟨A,hA,hU,hR⟩ := hSpare
  let C := Aᶜ
  have hC : MeasurableSet C := hA.compl
  have huC : u Cᶜ=0 := by simpa only [C,compl_compl] using hU
  have hrC : P r C=0 := hR
  obtain ⟨i,hi⟩ := oddsFill_disjoint_spare hp hP hFull u hu r hC huC hrC
  let d := 1-c
  have hcd : c+d=1 := add_tsub_cancel_of_le hc
  let v := c • P i+d • P r
  have hMap : v.map p=μ := by
    change (c • P i+d • P r).map p=μ
    rw [Measure.map_add _ _ hp,Measure.map_smul _ hp.aemeasurable,
      Measure.map_smul _ hp.aemeasurable,hP i,hP r,←add_smul,hcd,one_smul]
  have hMem : CountablyGeneratedAC P v :=
    ((CountablyGeneratedAC.generator P i).smul (c:ℝ≥0∞)).add ((CountablyGeneratedAC.generator P r).smul (d:ℝ≥0∞))
  obtain ⟨k,hk⟩ := hFull v hMem hMap
  have hkC : (P k).restrict C=c • u := by
    rw [hk]
    change (c • P i+d • P r).restrict C=_
    rw [Measure.restrict_add,Measure.restrict_smul,Measure.restrict_smul,hi,
      Measure.restrict_eq_zero.mpr hrC,smul_zero,add_zero]
  have hkT := hAffine i r k c d hcd hk
  have hCut (l : Y) :
      E ((P l).restrict C)=finiteBandPart (G C) (T l) := by
    have hHull : InMeasureSolidHull P p μ (P l) := ⟨CountablyGeneratedAC.generator P l,(hP l).le⟩
    letI := hE.finite _ hHull
    exact (hE.original_cut hp hRead _ hHull hC).trans
      (finiteDecoder_congr (D:=finiteBandPart (G C)) _ _ (hE.row l))
  have h₀ : finiteBandPart (G C) (T r)=0 := by
    have hj := hCut r
    rw [Measure.restrict_eq_zero.mpr hrC] at hj
    exact hj.symm.trans (Measure.measure_univ_eq_zero.mp (hE.mass _ solidHull_zero))
  rw [←hkC,hCut k]
  calc
    _ = finiteBandPart (G C) (c • T i+d • T r) := finiteDecoder_congr (D:=finiteBandPart (G C)) _ _ hkT
    _ = _ := by rw [finiteBandPart_add,finiteBandPart_smul_nnreal,finiteBandPart_smul_nnreal,h₀,smul_zero,add_zero,←hCut i,hi]

#print axioms oddsAffine_homogeneous_with_spare
end OddsAffinityPhysical


section OddsAdmissibleCore
universe us uo ub uy uk
variable {S : Type us} {Ω : Type uo} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y→Measure S} {T : Y→Measure Ω} {p : S→B} {μ : Measure B}
variable [IsFiniteMeasure μ] [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)] [Nonempty Y]
variable {D : PositiveBandArrow T P}
variable {K : Set S→Type uk} {G : (C : Set S)→K C→Measure Ω}
variable [∀ C i,IsFiniteMeasure (G C i)]
open InvariantsAndUniversality.StatisticalExperiments
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000

theorem oddsAll_from_readout_glue (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    (hRead : ExactProjectionReadout G D) (hRow : ∀ i,D.map (T i)=P i)
    {E : Measure S→Measure Ω} (hE : OddsHullReading D E p μ)
    (hGlue : ∀ c : ℝ≥0,
      (∀ u,InMeasureSolidHull P p μ u→InMeasureSolidHull P p μ (c • u)→
        ∀ i,u⟂ₘP i→E (c • u)=c • E u) → OddsHullHomogeneous P p μ E c)
    (L : Set ℝ)
    (hForces : (Dense (AddSubgroup.closure L : Set ℝ) ∧ ∀ t∈L,ExactOddsTest P T (oddsExp t)) ∨
      OddsNominalAffine P T) :
    ∀ c : ℝ≥0,0<c→ExactOddsTest P T c := by
  rcases hForces with ⟨hL,hTests⟩|hAff
  · refine exactOdds_all_from_dense_on_hull hp hP hE hL (fun t ht=>hGlue _ ?_)
    intro u hu htu i hi
    letI : IsFiniteMeasure u := measure_solidHull_finite hp hu.2
    exact exactOdds_homogeneous_with_spare hp hP hFull hRead hRow E hE.row hE.finite hE.mass
      (fun u hu _ hC=>hE.original_cut hp hRead u hu hC) _ (hTests t ht) hu htu i hi
  · have hSmall (c : ℝ≥0) (hc : c≤1) : ExactOddsTest P T c := by
      refine exactOdds_from_shrinking_on_hull hp hP hE hc (hGlue _ ?_)
      intro u hu _ i hi
      exact oddsAffine_homogeneous_with_spare hp hP hFull hRead hE hAff hc u hu i hi
    intro c hc
    rcases le_or_gt c 1 with h₀|h₁
    · exact hSmall _ h₀
    · have hInv : 0<c⁻¹ := inv_pos.mpr hc
      simpa only [inv_inv] using exactOddsTest_inv hInv.ne' (hSmall _ (inv_le_one_of_one_le₀ h₁.le))

theorem oddsAll_from_unmarked (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set B} (hRank : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (h₂ : μ (R 2)ᶜ=0) (hM : ∀ i,T i univ=P i univ)
    (hIso : ∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j))
    (L : Set ℝ)
    (hForces : (Dense (AddSubgroup.closure L : Set ℝ) ∧ ∀ t∈L,ExactOddsTest P T (oddsExp t)) ∨
      OddsNominalAffine P T) :
    ∀ c : ℝ≥0,0<c→ExactOddsTest P T c := by
  obtain ⟨D,A,E,hD,_,hA,hSD,hUnique,hE,hSec⟩ :=
    metricDecodingUnmarked.{us,uo,ub,uy,uy,uy} P T hp μ hP hFull hRank h₂ hM hIso
  have hRead := oddsOriginalEvent_readout hp hD
  have hE' := oddsUnmarkedHullReading hp hE
  obtain ⟨i,j,hij⟩ := singularRowsOnCuts_of_rank_two hp hFull hP hRank h₂ univ MeasurableSet.univ
  refine oddsAll_from_readout_glue hp hP hFull hRead hD.recover hE' (fun c hS=>?_) L hForces
  intro u hu hcu
  exact oddsHomogeneous_of_two_restricted_spares hp E hE'.addDisjoint c hS MeasurableSet.univ hij
    (by rw [compl_univ,measure_empty]) hu hcu

theorem oddsAll_from_marked (hp : Measurable p) {q : Ω→B} (hq : Measurable q)
    (hP : ∀ i,(P i).map p=μ) (hQ : ∀ i,(T i).map q=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (hM : MarkedBasePasting P T p q)
    (hIso : ∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j))
    (L : Set ℝ)
    (hForces : (Dense (AddSubgroup.closure L : Set ℝ) ∧ ∀ t∈L,ExactOddsTest P T (oddsExp t)) ∨
      OddsNominalAffine P T) :
    ∀ c : ℝ≥0,0<c→ExactOddsTest P T c := by
  obtain ⟨D,A,E,j,hD,hE,_,hA,_,_,_,hPres,_⟩ :=
    metricDecodingMarked.{us,uo,ub,uy,uy,uy} P T hp hq μ hP hQ hFull hM hIso
  have hE' := oddsMarkedHullReading hp hq hE
  exact oddsAll_from_readout_glue hp hP hFull (marked_projection_readout hp hq D hA) hD.row hE'
    (fun c=>oddsHomogeneous_marked_from_spare hp hq hP hQ hFull hE' j hPres c) L hForces

#print axioms oddsAll_from_unmarked
#print axioms oddsAll_from_marked
end OddsAdmissibleCore


section OddsSectionConverse
universe us uo uy ub
variable {S : Type us} {Ω : Type uo} {Y : Type uy} {B : Type ub}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y→Measure S} {T : Y→Measure Ω} {p : S→B} {μ : Measure B}
variable [IsFiniteMeasure μ] [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)] [Nonempty Y]
open InvariantsAndUniversality.StatisticalExperiments
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1100000

def OddsBandArrowMass (F : PositiveBandArrow P T) : Prop :=
  ∀ (u : Measure S) [IsFiniteMeasure u], CountablyGeneratedAC P u→F.map u univ=u univ

def OddsInformationEquiv : Prop :=
  ∃ (F : PositiveBandArrow P T) (D : PositiveBandArrow T P),
    OddsBandArrowMass F ∧ OddsBandArrowMass D ∧
    (∀ i,F.map (P i)=T i) ∧ (∀ i,D.map (T i)=P i)

theorem oddsSection_positive_mass {D : PositiveBandArrow T P} {F : PositiveBandArrow P T}
    (h : FairExactSameAmbientSection D F) : OddsBandArrowMass F := by
  intro u _ hu
  have v := h.variation ⟨u.toSignedMeasure,signed_toSignedMeasure_mem P u hu⟩
  letI := F.finite u hu
  change (F.signedVal ⟨u.toSignedMeasure,signed_toSignedMeasure_mem P u hu⟩).totalVariation univ =
    u.toSignedMeasure.totalVariation univ at v
  rw [F.signedVal_positive u hu] at v
  unfold PositiveBandArrow.asSigned at v
  rw [toSignedMeasure_totalVariation_exact,toSignedMeasure_totalVariation_exact] at v
  exact v

theorem oddsSection_affine {D : PositiveBandArrow T P} {F : PositiveBandArrow P T}
    (h : FairExactSameAmbientSection D F) : OddsNominalAffine P T := by
  intro i j k c d _ he
  rw [←h.row k,←h.row i,←h.row j]
  exact (finiteDecoder_congr (D:=F.map) _ _ he).trans
    ((F.add _ _).trans (by rw [F.smul,F.smul]))

theorem oddsArrow_weighted_meet (F : PositiveBandArrow P T) (hM : OddsBandArrowMass F)
    (hR : ∀ i,F.map (P i)=T i) (c : ℝ≥0) (i j : Y) :
    ((c • P i) ⊓ P j) univ≤((c • T i) ⊓ T j) univ := by
  let u := (c • P i) ⊓ P j
  letI : IsFiniteMeasure u :=
    isFiniteMeasure_of_le _ (show u≤P j from inf_le_right)
  have hu := (CountablyGeneratedAC.generator P j).trans_ac
    (show u≤P j from inf_le_right).absolutelyContinuous
  rw [←hM u hu]
  apply Measure.le_iff.mp ?_ univ MeasurableSet.univ
  apply le_inf
  · exact (F.le_map (show u≤c • P i from inf_le_left)).trans_eq (by rw [F.smul,hR])
  · exact (F.le_map (show u≤P j from inf_le_right)).trans_eq (hR j)

theorem oddsAll_from_info (h : OddsInformationEquiv (P:=P) (T:=T)) :
    ∀ c : ℝ≥0, 0<c→ExactOddsTest P T c := by
  obtain ⟨F,D,hF,hD,hFr,hDr⟩ := h
  intro c _ i j
  exact le_antisymm (oddsArrow_weighted_meet D hD hDr c i j)
    (oddsArrow_weighted_meet F hF hFr c i j)

theorem oddsSection_unmarked_from_all
    (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) {R : ℕ→Set B}
    (hR : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (h₂ : μ (R 2)ᶜ=0) (hM : ∀ y,T y univ=P y univ)
    (hT : ∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j))
    (hOdds : ∀ c : ℝ≥0,0<c→ExactOddsTest P T c) :
    ∃ (D : PositiveBandArrow T P) (F : PositiveBandArrow P T),
      OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map ∧
      FairExactSameAmbientSection D F := by
  apply fairCoin_zero_unmarked_actual hp hP hFull hR h₂ hM hT
  intro i j
  rw [exactOdds_all_fair_risk hOdds i j,sub_self]

theorem oddsSection_marked_from_all
    (hp : Measurable p) {q : Ω→B} (hq : Measurable q)
    (hP : ∀ y,(P y).map p=μ) (hQ : ∀ y,(T y).map q=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (hMarked : MarkedBasePasting P T p q)
    (hT : ∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j))
    (hOdds : ∀ c : ℝ≥0,0<c→ExactOddsTest P T c) :
    ∃ (D : MarkedBandPositiveDecoder P T p q) (F : PositiveBandArrow P T),
      FairExactSameAmbientSection D.toArrow F ∧ SignedBandMapBase F.toSignedLinear p q := by
  apply fairCoin_zero_marked_actual hp hq hP hQ hFull hMarked hT
  intro i j
  rw [exactOdds_all_fair_risk hOdds i j,sub_self]

theorem oddsInfo_from_unmarked_section (hp : Measurable p)
    {D : PositiveBandArrow T P} {F : PositiveBandArrow P T}
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hF : FairExactSameAmbientSection D F) : OddsInformationEquiv (P:=P) (T:=T) :=
  ⟨F,D,oddsSection_positive_mass hF,hD.imageMass,hF.row,hD.recover⟩

theorem oddsInfo_from_marked_section (hp : Measurable p) {q : Ω→B} (hq : Measurable q)
    {D : MarkedBandPositiveDecoder P T p q} {F : PositiveBandArrow P T}
    (hF : FairExactSameAmbientSection D.toArrow F) : OddsInformationEquiv (P:=P) (T:=T) :=
  ⟨F,D.toArrow,oddsSection_positive_mass hF,D.toArrow_is_marked.mass hp hq,hF.row,D.toArrow_is_marked.row⟩

#print axioms oddsSection_unmarked_from_all
#print axioms oddsSection_marked_from_all
#print axioms oddsAll_from_info
end OddsSectionConverse


section OddsSharpBinary
open InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.StatisticalExperiments
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

def printedOddsBinaryWeights (x : UnitOddsRow) (i : Bool) : ℝ :=
  if i then x.val else 1-x.val

def printedOddsBinaryLaw (x : UnitOddsRow) : Measure Bool :=
  scalarAtomic (fun i => ENNReal.ofReal (printedOddsBinaryWeights x i))

theorem printedOddsBinaryWeights_nonneg (x : UnitOddsRow) (i : Bool) :
    0≤printedOddsBinaryWeights x i := by
  cases i <;> simp [printedOddsBinaryWeights,x.property.1,x.property.2]

instance printedOddsBinaryLaw_probability (x : UnitOddsRow) :
    IsProbabilityMeasure (printedOddsBinaryLaw x) := ⟨by
  rw [printedOddsBinaryLaw,scalarAtomic_univ,←ENNReal.ofReal_sum_of_nonneg
    (fun j _=>printedOddsBinaryWeights_nonneg x j)]
  simp only [Fintype.sum_bool,printedOddsBinaryWeights,ite_true,Bool.false_eq_true,ite_false]
  rw [show x.val+(1-x.val)=1 by ring,ENNReal.ofReal_one]⟩

theorem printedOddsBinaryLaw_isometry (x y : UnitOddsRow) :
    overlapDistance (printedOddsBinaryLaw x) (printedOddsBinaryLaw y)=abs (x.val-y.val) := by
  rw [printedOddsBinaryLaw,printedOddsBinaryLaw,scalarAtomic_overlap_formula
    _ _ (printedOddsBinaryWeights_nonneg x) (printedOddsBinaryWeights_nonneg y)]
  simp only [Fintype.sum_bool,printedOddsBinaryWeights,ite_true,Bool.false_eq_true,ite_false]
  rcases le_total x.val y.val with h|h
  · rw [min_eq_left h,min_eq_right (by linarith : 1-y.val≤1-x.val),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,min_eq_left (by linarith : 1-x.val≤1-y.val),
      abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem printedOddsBinaryLaw_weighted (x y : UnitOddsRow) (c : ℝ≥0) :
    (((c • printedOddsBinaryLaw x)⊓printedOddsBinaryLaw y) univ).toReal =
      min ((c:ℝ)*x.val) y.val+min ((c:ℝ)*(1-x.val)) (1-y.val) := by
  rw [printedOddsBinaryLaw,printedOddsBinaryLaw,scalarAtomic_weighted,scalarAtomic_inf,scalarAtomic_univ]
  have hfin (i : Bool) :
      min ((c:ℝ≥0∞)*ENNReal.ofReal (printedOddsBinaryWeights x i))
        (ENNReal.ofReal (printedOddsBinaryWeights y i))≠⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
  rw [ENNReal.toReal_sum (fun j _=>hfin j)]
  simp only [ENNReal.toReal_min (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top,ENNReal.toReal_mul,ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (printedOddsBinaryWeights_nonneg _ _)]
  rw [Fintype.sum_bool]
  simp [printedOddsBinaryWeights]

theorem printedOddsBinaryLaw_reify (u : Measure Bool) [IsProbabilityMeasure u] :
    ∃ x,printedOddsBinaryLaw x=u := by
  have hν : u {true}≤1 := by simpa only [measure_univ] using (measure_mono (μ:=u) (subset_univ {true}))
  let x : UnitOddsRow := ⟨(u {true}).toReal,ENNReal.toReal_nonneg,
    by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hν⟩
  have hS : u {false}+u {true}=1 := by
    rw [← scalarAtomic_reify u,scalarAtomic_singleton,scalarAtomic_singleton]
    have h := scalarAtomic_univ (fun i=>u {i})
    rw [scalarAtomic_reify,Fintype.sum_bool,measure_univ] at h
    simpa only [add_comm] using h.symm
  have hR : 1-x.val=(u {false}).toReal := by
    have h := congrArg ENNReal.toReal hS
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),ENNReal.toReal_one] at h
    change 1-(u {true}).toReal=_
    linarith
  refine ⟨x,?_⟩
  unfold printedOddsBinaryLaw
  conv_rhs => rw [←scalarAtomic_reify u]
  congr 1
  funext j
  cases j
  · change ENNReal.ofReal (1-x.val)=u {false}
    rw [hR,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · change ENNReal.ofReal (u {true}).toReal=u {true}
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem printedOddsBinaryLaw_affine_endpoints (x : UnitOddsRow) :
    printedOddsBinaryLaw x=binaryAffineEndpointMixture printedOddsBinaryLaw x := by
  rw [binaryAffineEndpointMixture]
  let a := oddsAffinePlusWeight x • printedOddsBinaryLaw oddsOne +
    oddsAffineMinusWeight x • printedOddsBinaryLaw oddsZero
  change printedOddsBinaryLaw x=a
  unfold printedOddsBinaryLaw
  conv_rhs => rw [←scalarAtomic_reify a]
  congr 1
  funext i
  unfold a
  simp only [Measure.add_apply,Measure.coe_nnreal_smul_apply,
    printedOddsBinaryLaw,scalarAtomic_singleton,printedOddsBinaryWeights]
  cases i
  · simp [oddsOne,oddsZero,oddsAffineMinusWeight]
    exact (ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr x.property.2))
  · simp [oddsOne,oddsZero,oddsAffinePlusWeight]
    exact (ENNReal.ofReal_eq_coe_nnreal x.property.1)

theorem printedOddsBinaryLaw_singleton_map {X : Type*} [MeasurableSpace X]
    (u : Measure X) [IsProbabilityMeasure u] :
    u.map (fun _=>() : X→Unit)=Measure.dirac () := by
  rw [Measure.map_const,measure_univ,one_smul]

theorem printedOddsBinaryLaw_complete :
    GeneratedCompleteLiftFamily printedOddsBinaryLaw (fun _=>() : Bool→Unit) (Measure.dirac ()) := by
  intro u _ _ hu
  letI : IsProbabilityMeasure u := ⟨by
    have hh := congrArg (fun z : Measure Unit=>z univ) hu
    simpa [Measure.map_apply measurable_const MeasurableSet.univ] using hh⟩
  exact printedOddsBinaryLaw_reify u

theorem printedOddsBinary_iff_numerator {T : UnitOddsRow→Measure BinaryTagSurface}
    [∀ i,IsFiniteMeasure (T i)] (c : ℝ≥0) :
    ExactOddsTest printedOddsBinaryLaw T c ↔ ∀ x y,oddsNumerator T c x y=0 := by
  constructor
  · intro h x y
    unfold oddsNumerator
    rw [measureReal_def,h x y,printedOddsBinaryLaw_weighted,sub_self]
  · intro h x y
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    have he := sub_eq_zero.mp (h x y)
    exact he.symm.trans (printedOddsBinaryLaw_weighted x y c).symm

theorem binaryTag_numerator_nonneg {B : ℝ} (hB : 0≤B) {f : ℝ→ℝ}
    (hf : ∀ x,f x∈Icc (0:ℝ) B) (c : ℝ≥0) (x y : UnitOddsRow) :
    0≤oddsNumerator (binaryTagPhysical B f) c x y := by
  let a := binaryTagPhysical B f x
  let b := binaryTagPhysical B f y
  have hW (z : UnitOddsRow) (j : BinaryTagSurface) : 0≤binaryTagReal B f z j :=
    oddsTagMass_nonneg hB hf j.2 _
  have he : ((c • a)⊓b).real univ =
      ∑ i : BinaryTagSurface,min ((c:ℝ)*binaryTagReal B f x i) (binaryTagReal B f y i) := by
    unfold a b
    rw [binaryTagPhysical,binaryTagPhysical,scalarAtomic_weighted,scalarAtomic_inf,
      measureReal_def,scalarAtomic_univ]
    have hfin (j : BinaryTagSurface) :
        min ((c:ℝ≥0∞)*ENNReal.ofReal (binaryTagReal B f x j))
           (ENNReal.ofReal (binaryTagReal B f y j))≠∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right _ _)
    rw [ENNReal.toReal_sum (fun j _ => hfin j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [ENNReal.toReal_min (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top,ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.toReal_ofReal (hW _ _),
      ENNReal.toReal_ofReal (hW _ _)]
  rw [oddsNumerator,sub_nonneg]
  change ((c • a)⊓b).real univ≤_
  rw [he,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [binaryTagReal,ite_true,Bool.false_eq_true,ite_false]
  apply add_le_add
  all_goals
    rw [Fintype.sum_bool]
    apply le_min
    · refine (add_le_add (min_le_left _ _) (min_le_left _ _)).trans_eq ?_
      rw [←mul_add]
      congr 1
      simpa only [Fintype.sum_bool] using oddsTagMass_sum B f (by first | exact x.property.1 | exact sub_nonneg.mpr x.property.2)
    · refine (add_le_add (min_le_right _ _) (min_le_right _ _)).trans_eq ?_
      simpa only [Fintype.sum_bool] using oddsTagMass_sum B f (by first | exact y.property.1 | exact sub_nonneg.mpr y.property.2)

#print axioms printedOddsBinaryLaw_complete
#print axioms printedOddsBinary_iff_numerator
#print axioms binaryTag_numerator_nonneg
end OddsSharpBinary


section OddsExtensionUniqueness
universe us uo uy ub
variable {S : Type us} {Ω : Type uo} {Y : Type uy} {B : Type ub}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y→Measure S} {T : Y→Measure Ω} {p : S→B} {μ : Measure B}
variable [IsFiniteMeasure μ] [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)] [Nonempty Y]
open InvariantsAndUniversality.StatisticalExperiments
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1100000

theorem oddsArrow_map_sum (F : PositiveBandArrow P T) (hm : OddsBandArrowMass F)
    (u : ℕ→Measure S) [∀ i,IsFiniteMeasure (u i)] [IsFiniteMeasure (Measure.sum u)]
    (hu : CountablyGeneratedAC P (Measure.sum u)) :
    F.map (Measure.sum u)=Measure.sum (fun i=>F.map (u i)) := by
  have h : Measure.sum (fun i=>F.map (u i))≤F.map (Measure.sum u) := by
    apply Measure.le_iff.mpr
    intro C hC
    rw [Measure.sum_apply _ hC,ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro K
    have hk : (∑ i ∈ K,u i)≤Measure.sum u := by
      apply Measure.le_iff.mpr
      intro A hA
      rw [Measure.finsetSum_apply,Measure.sum_apply _ hA,ENNReal.tsum_eq_iSup_sum]
      exact le_iSup (fun K=>∑ i ∈ K,u i A) K
    letI := finiteMeasure_finsetSum u K
    have hs := (F.le_map hk) C
    rw [F.map_finsetSum,Measure.finsetSum_apply] at hs
    exact hs
  letI := F.finite _ hu
  letI := isFiniteMeasure_of_le _ h
  apply Eq.symm
  apply Measure.eq_of_le_of_measure_univ_eq h
  rw [hm _ hu,Measure.sum_apply _ MeasurableSet.univ,Measure.sum_apply _ MeasurableSet.univ]
  exact tsum_congr (fun i=>hm _ (hu.mono (Measure.le_sum u i)))

theorem oddsArrow_map_ac (F : PositiveBandArrow P T) (hm : OddsBandArrowMass F)
    {u v : Measure S} [IsFiniteMeasure u] [IsFiniteMeasure v]
    (hv : CountablyGeneratedAC P v) (hu : u≪v) : F.map u≪F.map v := by
  let f := u.rnDeriv v
  let C (n : ℕ) := {x | f x≤(↑(n+1):ℝ≥0∞)}
  let A (n : ℕ) := disjointed C n
  have hC (n : ℕ) : MeasurableSet (C n) :=
    measurableSet_le (Measure.measurable_rnDeriv u v) measurable_const
  have hA (n : ℕ) : MeasurableSet (A n) := MeasurableSet.disjointed hC n
  have hcover : ∀ᵐ x ∂u,x∈⋃ n,A n := by
    rw [show (⋃ n,A n)=⋃ n,C n from iUnion_disjointed]
    filter_upwards [hu.ae_le (Measure.rnDeriv_lt_top u v)] with x hx
    apply mem_iUnion.mpr
    by_contra! hh
    have hz : (∞:ℝ≥0∞)≤f x := by
      rw [←ENNReal.iSup_natCast]
      apply iSup_le
      intro n
      exact (show (↑n:ℝ≥0∞)≤↑(n+1) from by exact_mod_cast Nat.le_succ n).trans
        (le_of_not_ge (show ¬ f x≤(↑(n+1):ℝ≥0∞) from hh n))
    exact (not_lt_of_ge hz) hx
  let w (n : ℕ) := u.restrict (A n)
  have hs : Measure.sum w=u := (Measure.restrict_iUnion (disjoint_disjointed C) hA).symm.trans
    (Measure.restrict_eq_self_of_ae_mem hcover)
  letI : IsFiniteMeasure (Measure.sum w) := hs.symm ▸ inferInstance
  have hSum : CountablyGeneratedAC P (Measure.sum w) := hs ▸ hv.trans_ac hu
  have hN (n : ℕ) : F.map (w n)≪F.map v := by
    let c : ℝ≥0 := ↑(n+1)
    have hW : w n≤c • v := by
      change u.restrict (A n)≤c • v
      rw [←Measure.withDensity_rnDeriv_eq u v hu,restrict_withDensity (hA n)]
      have hle : (v.restrict (A n)).withDensity f≤
          (v.restrict (A n)).withDensity (fun _=>(c:ℝ≥0∞)) := by
        apply withDensity_mono
        filter_upwards [ae_restrict_mem (μ:=v) (hA n)] with x hx
        have ht := (disjointed_le C n) hx
        change f x≤(↑(n+1):ℝ≥0∞) at ht
        simpa only [c,ENNReal.coe_natCast] using ht
      refine hle.trans ?_
      rw [withDensity_const]
      exact smul_le_smul_left (c:ℝ≥0∞) Measure.restrict_le_self
    exact ((F.le_map hW).trans_eq (F.smul c v)).absolutelyContinuous.trans
      ((Measure.AbsolutelyContinuous.refl _).smul_left (c:ℝ≥0∞))
  have he := (finiteDecoder_congr (D:=F.map) _ _ hs.symm).trans (oddsArrow_map_sum F hm w hSum)
  exact he.symm ▸ Measure.absolutelyContinuous_sum_left hN

theorem oddsSection_positive_recover {D : PositiveBandArrow T P} {F : PositiveBandArrow P T}
    (h : FairExactSameAmbientSection D F) (u : Measure S) [IsFiniteMeasure u]
    (hu : CountablyGeneratedAC P u) :
    letI := F.finite u hu
    D.map (F.map u)=u := by
  letI := F.finite u hu
  letI := D.finite (F.map u) (F.mem u hu)
  have hr := congrArg Subtype.val (h.recover ⟨u.toSignedMeasure,signed_toSignedMeasure_mem P u hu⟩)
  change D.signedVal (F.toSignedLinear
    ⟨u.toSignedMeasure,signed_toSignedMeasure_mem P u hu⟩)=u.toSignedMeasure at hr
  have he : F.toSignedLinear ⟨u.toSignedMeasure,signed_toSignedMeasure_mem P u hu⟩ =
      ⟨(F.map u).toSignedMeasure,signed_toSignedMeasure_mem T _ (F.mem u hu)⟩ :=
    Subtype.ext (F.signedVal_positive u hu)
  rw [he,D.signedVal_positive (F.map u) (F.mem u hu)] at hr
  exact finite_toSignedMeasure_injective hr

variable {D : PositiveBandArrow T P} {F E : PositiveBandArrow P T}
variable {K : Set S→Type*} {G : (C : Set S)→K C→Measure Ω} [∀ C i,IsFiniteMeasure (G C i)]

theorem oddsSection_canonical_principal (hRead : ExactProjectionReadout G D)
    (hF : FairExactSameAmbientSection D F) (u : Measure S) [IsFiniteMeasure u]
    (hu : CountablyGeneratedAC P u) (i : Y) (hDom : u≪P i) :
    F.map u=readout_principalRNSection hRead (T i) u := by
  letI := F.finite u hu
  have hDom' := oddsArrow_map_ac F (oddsSection_positive_mass hF)
    (CountablyGeneratedAC.generator P i) hDom
  rw [hF.row i] at hDom'
  letI := F.finite (P i) (CountablyGeneratedAC.generator P i)
  have hUp := fairBinaryRisk_positiveArrow_mono F (oddsSection_positive_mass hF) hu
    (CountablyGeneratedAC.generator P i)
  have hUp' : fairBinaryRisk u (P i)≤fairBinaryRisk (F.map u) (T i) :=
    hUp.trans_eq (fairBinaryRisk_congr_pair rfl (hF.row i))
  have huF := F.mem u hu
  letI := hRead.finite (F.map u)
  letI := hRead.finite (T i)
  have hDn := fairBinaryRisk_positiveArrow_mono D hRead.imageMass huF
    (CountablyGeneratedAC.generator T i)
  have hR : D.map (F.map u)=u := oddsSection_positive_recover hF u hu
  have hRow : D.map (T i)=P i := by
    exact (finiteDecoder_congr (D:=D.map) _ _ (hF.row i).symm).trans
      (oddsSection_positive_recover hF (P i) (CountablyGeneratedAC.generator P i))
  have he := fairBinaryRisk_congr_pair hR hRow
  have h := fairBrierZero_principal_compatibility hRead (F.map u) (T i) huF
    (CountablyGeneratedAC.generator T i) hDom'
    (le_antisymm (he.le.trans hUp') hDn)
  exact h.trans (congrArg (readout_principalRNSection hRead (T i)) hR)

theorem oddsSection_unique (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (hRead : ExactProjectionReadout G D)
    (hF : FairExactSameAmbientSection D F) (hE : FairExactSameAmbientSection D E) :
    F.toSignedLinear=E.toSignedLinear := by
  apply bandLinear_ext_on_positive
  intro u hfin hu
  obtain ⟨i,hi⟩ := fair_exists_dominating_nominal hp hP hFull u hu
  letI := F.finite u hu
  letI := E.finite u hu
  apply Subtype.ext
  change F.signedVal _=E.signedVal _
  rw [F.signedVal_positive u hu,E.signedVal_positive u hu]
  exact finite_signed_conversion_congr ((oddsSection_canonical_principal hRead hF u hu i hi).trans
    (oddsSection_canonical_principal hRead hE u hu i hi).symm)

#print axioms oddsSection_unique
end OddsExtensionUniqueness


section OddsSharpness
open InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsUniversality.MeasureGeometry.OddsSubgroups
open InvariantsAndUniversality.StatisticalExperiments
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

theorem printedOddsBinary_marked (B : ℝ) {f : ℝ→ℝ}
    (hB : 0≤B) (hf : ∀ x,f x∈Icc (0:ℝ) B) (hLip : LipschitzWith 1 f) :
    MarkedBasePasting printedOddsBinaryLaw (binaryTagPhysical B f)
      (fun _=>() : Bool→Unit) (fun _=>() : BinaryTagSurface→Unit) := by
  letI (i : UnitOddsRow) := binaryTagPhysical_probability hB hf i
  have hev (i j : UnitOddsRow) (he : printedOddsBinaryLaw i=printedOddsBinaryLaw j) :
      binaryTagPhysical B f i=binaryTagPhysical B f j := by
    apply markedImages_eq_of_source_eq printedOddsBinaryLaw (binaryTagPhysical B f)
      (fun a b=>(binaryTagPhysical_isometry hB hf hLip a b).trans (printedOddsBinaryLaw_isometry a b).symm)
    · simp
    · exact he
  intro C _ i j k hk
  by_cases h : ()∈C
  · have h₁ : (fun _=>() : Bool→Unit) ⁻¹' C=univ := by simp [h]
    have h₂ : (fun _=>() : BinaryTagSurface→Unit) ⁻¹' C=univ := by simp [h]
    rw [preimage_compl,h₁,compl_univ,Measure.restrict_empty,Measure.restrict_univ,add_zero] at hk
    rw [preimage_compl,h₂,compl_univ,Measure.restrict_empty,Measure.restrict_univ,add_zero]
    exact hev k i hk
  · have h₁ : (fun _=>() : Bool→Unit) ⁻¹' C=∅ := by simp [h]
    have h₂ : (fun _=>() : BinaryTagSurface→Unit) ⁻¹' C=∅ := by simp [h]
    rw [preimage_compl,h₁,compl_empty,Measure.restrict_empty,Measure.restrict_univ,zero_add] at hk
    rw [preimage_compl,h₂,compl_empty,Measure.restrict_empty,Measure.restrict_univ,zero_add]
    exact hev k j hk

theorem oddsClippedDistance_period (G : AddSubgroup ℝ) {t : ℝ} (ht : t∈G) (r : ℝ) :
    min 1 (Metric.infDist (r+t) (G:Set ℝ))=min 1 (Metric.infDist r (G:Set ℝ)) := by
  have hIm : (fun x : ℝ=>x+t) '' (G:Set ℝ)=(G:Set ℝ) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact G.add_mem hy ht
    · intro hx
      exact ⟨x-t,G.sub_mem hx ht,sub_add_cancel _ _⟩
  have hh := Metric.infDist_image (x:=r) (t:=(G:Set ℝ)) (isometry_add_right t)
  rw [hIm] at hh
  exact congrArg (min 1) hh

theorem oddsClippedDistance_lipschitz (G : AddSubgroup ℝ) :
    LipschitzWith 1 (fun r : ℝ=>min 1 (Metric.infDist r (G:Set ℝ))) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
  have hd := (Metric.lipschitz_infDist_pt (G:Set ℝ)).dist_le_mul x y
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] at hd
  have hm := abs_le.mp hd
  have hmin (a b d : ℝ) (hd0 : 0≤d) (hab : a≤b+d) : min 1 a≤min 1 b+d := by
    rw [←min_add_add_right]
    exact min_le_min (by linarith) hab
  change abs (min 1 (Metric.infDist x ↑G)-min 1 (Metric.infDist y ↑G))≤_
  have hleft := hmin (Metric.infDist y ↑G) (Metric.infDist x ↑G) (abs (x-y))
    (abs_nonneg _) (by linarith [hm.1])
  have hright := hmin (Metric.infDist x ↑G) (Metric.infDist y ↑G) (abs (x-y))
    (abs_nonneg _) (by linarith [hm.2])
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem printedOdds_nondense_physical (L : Set ℝ) (hL : ¬Dense (AddSubgroup.closure L : Set ℝ)) :
    ∃ T : UnitOddsRow→Measure BinaryTagSurface,
      (∀ i,IsProbabilityMeasure (T i)) ∧
      (∀ i,(T i).map (fun _=>() : BinaryTagSurface→Unit)=Measure.dirac ()) ∧
      MarkedBasePasting printedOddsBinaryLaw T (fun _=>() : Bool→Unit)
        (fun _=>() : BinaryTagSurface→Unit) ∧
      (∀ i j,overlapDistance (T i) (T j)=overlapDistance (printedOddsBinaryLaw i) (printedOddsBinaryLaw j)) ∧
      (∀ t∈L,ExactOddsTest printedOddsBinaryLaw T (oddsExp t)) ∧
      ¬ OddsNominalAffine printedOddsBinaryLaw T := by
  let F := AddSubgroup.closure L
  let G := F.topologicalClosure
  have hG0 : (0:ℝ)∈G := G.zero_mem
  have hclosed : IsClosed (G:Set ℝ) := F.isClosed_topologicalClosure
  obtain ⟨w,hw,hwn⟩ : ∃ w : ℝ,w∈Icc (0:ℝ) 1 ∧ w∉G := by
    by_contra! H
    have h := subgroup_eq_top_of_contains_interval zero_lt_one H
    exact hL (dense_iff_closure_eq.2 (by change (G:Set ℝ)=univ; rw [h]; rfl))
  let f (r : ℝ) := min 1 (Metric.infDist r (G : Set ℝ))
  have h0 : f 0=0 := by simp [f,Metric.infDist_zero_of_mem hG0]
  have hf (r : ℝ) : f r∈Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one Metric.infDist_nonneg,min_le_left _ _⟩
  have h1 : 0<f w := by
    apply lt_min zero_lt_one
    apply (Metric.infDist_pos_iff_notMem_closure ⟨0,hG0⟩).1
    rw [hclosed.closure_eq]
    exact hwn
  have hLip : LipschitzWith 1 f := oddsClippedDistance_lipschitz G
  let T := binaryTagPhysical 1 f
  letI (x : UnitOddsRow) := binaryTagPhysical_probability zero_le_one hf x
  refine ⟨T,fun i=>inferInstance,fun i=>printedOddsBinaryLaw_singleton_map _, 
    printedOddsBinary_marked 1 zero_le_one hf hLip,?_,?_,?_⟩
  · intro x y
    rw [binaryTagPhysical_isometry zero_le_one hf hLip,printedOddsBinaryLaw_isometry]
  · intro t ht
    have hwt : physicalOddsWeight t=oddsExp t := by
      apply Subtype.ext
      exact (Real.coe_toNNReal _ (Real.exp_nonneg _)).symm
    apply (printedOddsBinary_iff_numerator _).mpr
    intro x y
    have hP (r : ℝ) : f (r+t)=f r :=
      oddsClippedDistance_period G (F.le_topologicalClosure (AddSubgroup.subset_closure ht)) r
    have hh := binaryTag_numerator_bound zero_le_one hf hLip (fun _=>0) t le_rfl
      (fun r=>by rw [hP]; simp) x y
    rw [hwt,mul_zero] at hh
    exact le_antisymm hh (binaryTag_numerator_nonneg zero_le_one hf _ _ _)
  · intro h
    have hA (x : UnitOddsRow) : T x=binaryAffineEndpointMixture T x := by
      exact h oddsOne oddsZero x (oddsAffinePlusWeight x) (oddsAffineMinusWeight x)
        (by apply Subtype.ext; change x.val+(1-x.val)=1; ring) (printedOddsBinaryLaw_affine_endpoints x)
    have hZ (x : UnitOddsRow) : overlapDistance (binaryTagPhysical 1 f x) (T x)≤0 := by
      change overlapDistance (T x) (T x)≤0
      simp [overlapDistance]
    have hz := binaryTagPhysical_affine_lower hw hf h0 T hA 0 hZ
    have hPos := mul_pos (mul_pos (oddsTagAmplitude_pos (B:=1) zero_le_one) (Real.exp_pos (-1))) h1
    linarith

#print axioms printedOdds_nondense_physical
end OddsSharpness


section OddsDenseArithmetic
set_option maxHeartbeats 1000000

theorem oddsExp_log (a : ℝ≥0) (ha : 0<a) : oddsExp (Real.log (a:ℝ))=a := by
  apply Subtype.ext
  change (↑(Real.exp (Real.log (a:ℝ))).toNNReal:ℝ)=↑a
  exact (Real.coe_toNNReal _ (Real.exp_nonneg _)).trans (Real.exp_log (by exact_mod_cast ha))

theorem oddsInt_natAbs_real (n : ℤ) : (n.natAbs:ℝ)=abs (n:ℝ) := by
  by_cases h : 0≤n
  · have hh : ((n.natAbs:ℤ):ℝ)=(n:ℝ) := congrArg (fun z : ℤ=>(z:ℝ)) (Int.natAbs_of_nonneg h)
    simpa only [Int.cast_natCast,abs_of_nonneg (by exact_mod_cast h : (0:ℝ)≤n)] using hh
  · have hn : 0≤-n := neg_nonneg.mpr (le_of_not_ge h)
    have hh : (((-n).natAbs:ℤ):ℝ)=((-n:ℤ):ℝ) :=
      congrArg (fun z : ℤ=>(z:ℝ)) (Int.natAbs_of_nonneg hn)
    simpa only [Int.natAbs_neg,Int.cast_natCast,Int.cast_neg,
      abs_of_nonpos (by exact_mod_cast le_of_not_ge h : (n:ℝ)≤0)] using hh

theorem oddsLog_pair_dense :
    Dense (AddSubgroup.closure ({Real.log 2,Real.log 3}:Set ℝ) : Set ℝ) := by
  let G := AddSubgroup.closure ({Real.log 2,Real.log 3}:Set ℝ)
  apply AddSubgroup.dense_iff_not_isAddCyclic.mpr
  intro hc
  obtain ⟨b,hb⟩ := G.isAddCyclic_iff_exists_zmultiples_eq_top.mp hc
  have h₂ : Real.log 2∈AddSubgroup.zmultiples b := hb ▸
    AddSubgroup.subset_closure (by simp : Real.log 2∈({Real.log 2,Real.log 3}:Set ℝ))
  have h₃ : Real.log 3∈AddSubgroup.zmultiples b := hb ▸
    AddSubgroup.subset_closure (by simp : Real.log 3∈({Real.log 2,Real.log 3}:Set ℝ))
  obtain ⟨i,hi⟩ := AddSubgroup.mem_zmultiples_iff.mp h₂
  obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp h₃
  have hLog₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hLog₃ : 0<Real.log 3 := Real.log_pos (by norm_num)
  have hi' : (i.natAbs:ℝ)*abs b = Real.log 2 := by
    rw [zsmul_eq_mul] at hi
    simpa only [abs_mul,←oddsInt_natAbs_real,abs_of_pos hLog₂] using congrArg abs hi
  have hj' : (j.natAbs:ℝ)*abs b = Real.log 3 := by
    rw [zsmul_eq_mul] at hj
    simpa only [abs_mul,←oddsInt_natAbs_real,abs_of_pos hLog₃] using congrArg abs hj
  have hj₀ : j.natAbs ≠ 0 := by
    intro h
    simp [h] at hj'
    exact hLog₃.ne' hj'.symm
  have hh : (j.natAbs:ℝ)*Real.log 2=(i.natAbs:ℝ)*Real.log 3 := by
    rw [←hi',←hj']
    ring
  have hE := congrArg Real.exp hh
  rw [Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2),
    Real.exp_log (by norm_num : (0:ℝ)<3)] at hE
  have hN : (2:ℕ)^j.natAbs=3^i.natAbs := by exact_mod_cast hE
  have hD : 2∣(2:ℕ)^j.natAbs := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
    rw [hk,pow_succ]
    exact dvd_mul_left _ _
  rw [hN] at hD
  exact (by decide : ¬ (2:ℕ)∣3) (Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 2) hD)

theorem oddsLog_singleton_not_dense (r : ℝ) :
    ¬Dense (AddSubgroup.closure ({r}:Set ℝ) : Set ℝ) := by
  have h : AddSubgroup.closure ({r}:Set ℝ)=AddSubgroup.zmultiples r := by
    ext x
    exact AddSubgroup.mem_closure_singleton.trans AddSubgroup.mem_zmultiples_iff.symm
  rw [h,AddSubgroup.coe_zmultiples]
  exact not_denseRange_zsmul

#print axioms oddsLog_pair_dense
#print axioms oddsLog_singleton_not_dense
end OddsDenseArithmetic


section OddsAutomaticSection
universe us uo uy ub
variable {S : Type us} {Ω : Type uo} {Y : Type uy} {B : Type ub}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y→Measure S} {T : Y→Measure Ω} {p : S→B} {μ : Measure B}
variable [IsFiniteMeasure μ] [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)] [Nonempty Y]
open InvariantsAndUniversality.StatisticalExperiments
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000

structure OddsLatticeExtension (F : PositiveBandArrow P T) : Prop where
  variation : ∀ s,(F.toSignedLinear s).1.totalVariation univ=s.1.totalVariation univ
  jordan : ∀ s,(F.toSignedLinear s).1.toJordanDecomposition.posPart=F.map s.1.toJordanDecomposition.posPart ∧
    (F.toSignedLinear s).1.toJordanDecomposition.negPart=F.map s.1.toJordanDecomposition.negPart
  row : ∀ i,F.map (P i)=T i

theorem FairExactSameAmbientSection.oddsLattice {D : PositiveBandArrow T P} {F : PositiveBandArrow P T}
    (h : FairExactSameAmbientSection D F) : OddsLatticeExtension F :=
  ⟨h.variation,h.jordan,h.row⟩

theorem OddsLatticeExtension.arrow_mass {F : PositiveBandArrow P T} (h : OddsLatticeExtension F) :
    OddsBandArrowMass F := by
  intro u _ hu
  have v := h.variation ⟨u.toSignedMeasure,signed_toSignedMeasure_mem P u hu⟩
  letI := F.finite u hu
  change (F.signedVal ⟨u.toSignedMeasure,signed_toSignedMeasure_mem P u hu⟩).totalVariation univ =
    u.toSignedMeasure.totalVariation univ at v
  rw [F.signedVal_positive u hu] at v
  unfold PositiveBandArrow.asSigned at v
  rw [toSignedMeasure_totalVariation_exact,toSignedMeasure_totalVariation_exact] at v
  exact v

theorem oddsComposition_row {D : PositiveBandArrow T P} {F : PositiveBandArrow P T}
    (hD : ∀ i,D.map (T i)=P i) (hF : ∀ i,F.map (P i)=T i) (i : Y) :
    ((D.toSignedLinear.comp F.toSignedLinear)
      ⟨(P i).toSignedMeasure,signed_toSignedMeasure_mem P _ (CountablyGeneratedAC.generator P i)⟩).1 =
      (P i).toSignedMeasure := by
  let hu := CountablyGeneratedAC.generator P i
  let hv := CountablyGeneratedAC.generator T i
  letI := F.finite (P i) hu
  letI := D.finite (T i) hv
  have he : F.toSignedLinear ⟨(P i).toSignedMeasure,signed_toSignedMeasure_mem P _ hu⟩=
      ⟨(T i).toSignedMeasure,signed_toSignedMeasure_mem T _ hv⟩ :=
    Subtype.ext ((F.signedVal_positive _ hu).trans (finite_signed_conversion_congr (hF i)))
  rw [LinearMap.comp_apply,he]
  exact (D.signedVal_positive _ hv).trans (finite_signed_conversion_congr (hD i))

theorem oddsUnmarked_lattice_is_section (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) {R : ℕ→Set B}
    (hR : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (h₂ : μ (R 2)ᶜ=0)
    {D : PositiveBandArrow T P} (hD : OddsBandArrowMass D) (hDr : ∀ i,D.map (T i)=P i)
    {F : PositiveBandArrow P T} (hF : OddsLatticeExtension F) :
    FairExactSameAmbientSection D F := by
  obtain ⟨D₀,_,_,_,_,_,_,hU,_,_⟩ :=
    metricDecodingUnmarked.{us,us,ub,uy,uy,uy} P P hp μ hP hFull hR h₂ (fun _=>rfl) (fun _ _=>rfl)
  have hC : SignedMassLeftInverse P P (D.toSignedLinear.comp F.toSignedLinear) := by
    refine ⟨fun s hs=>D.toSignedLinear_positive _ (F.toSignedLinear_positive _ hs),?_,
      oddsComposition_row hDr hF.row⟩
    intro s
    exact (D.toSignedLinear_mass hD (F.toSignedLinear s)).trans (F.toSignedLinear_mass hF.arrow_mass s)
  have hI : SignedMassLeftInverse P P (LinearMap.id : signedGeneratedBand P→ₗ[ℝ] signedGeneratedBand P) :=
    ⟨fun _ h=>h,fun _=>rfl,fun _=>rfl⟩
  have he := (hU _ hC).trans (hU _ hI).symm
  refine ⟨fun s=>?_,hF.variation,hF.jordan,hF.row⟩
  exact LinearMap.congr_fun he s

theorem oddsMarked_lattice_is_section (hp : Measurable p) {q : Ω→B} (hq : Measurable q)
    (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {D : PositiveBandArrow T P} (hD : MarkedPositiveArrowDecoder P T p q D)
    {F : PositiveBandArrow P T} (hF : OddsLatticeExtension F)
    (hFbase : SignedBandMapBase F.toSignedLinear p q) :
    FairExactSameAmbientSection D F := by
  have hPaste : MarkedBasePasting P P p p := fun _ _ _ _ _ h=>h
  obtain ⟨D₀,_,_,_,_,_,_,_,_,hU,_,_,_⟩ :=
    metricDecodingMarked.{us,us,ub,uy,uy,uy} P P hp hp μ hP hP hFull hPaste (fun _ _=>rfl)
  have hC : SignedMarkedLeftInverse P P p p (D.toSignedLinear.comp F.toSignedLinear) := by
    refine ⟨fun s hs=>D.toSignedLinear_positive _ (F.toSignedLinear_positive _ hs),?_,
      oddsComposition_row hD.row hF.row⟩
    intro s C hC
    exact (D.toSignedLinear_base hp hq hD.marginal (F.toSignedLinear s) C hC).trans (hFbase s C hC)
  have hI : SignedMarkedLeftInverse P P p p
      (LinearMap.id : signedGeneratedBand P→ₗ[ℝ] signedGeneratedBand P) :=
    ⟨fun _ h=>h,fun _ _ _=>rfl,fun _=>rfl⟩
  have he := (hU _ hC).trans (hU _ hI).symm
  refine ⟨fun s=>?_,hF.variation,hF.jordan,hF.row⟩
  exact LinearMap.congr_fun he s

theorem oddsExtension_affine {F : PositiveBandArrow P T} (h : OddsLatticeExtension F) :
    OddsNominalAffine P T := by
  intro i j k c d _ he
  rw [←h.row k,←h.row i,←h.row j]
  exact (finiteDecoder_congr (D:=F.map) _ _ he).trans
    ((F.add _ _).trans (by rw [F.smul,F.smul]))

#print axioms oddsUnmarked_lattice_is_section
#print axioms oddsMarked_lattice_is_section
end OddsAutomaticSection


section OddsPrintedEquivalence
universe us uo uy ub
variable {S : Type us} {Ω : Type uo} {Y : Type uy} {B : Type ub}
variable [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y→Measure S} {T : Y→Measure Ω} {p : S→B} {μ : Measure B}
variable [IsFiniteMeasure μ] [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)] [Nonempty Y]
open InvariantsAndUniversality.StatisticalExperiments
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1300000

def OddsTwoAndThree : Prop := ExactOddsTest P T 2 ∧ ExactOddsTest P T 3

theorem oddsTwoAndThree_dense_branch (h : OddsTwoAndThree (P:=P) (T:=T)) :
    Dense (AddSubgroup.closure ({Real.log 2,Real.log 3}:Set ℝ) : Set ℝ) ∧
      ∀ t∈({Real.log 2,Real.log 3}:Set ℝ),ExactOddsTest P T (oddsExp t) := by
  refine ⟨oddsLog_pair_dense,?_⟩
  intro t ht
  rcases show t=Real.log 2 ∨ t=Real.log 3 from by simpa only [mem_insert_iff,mem_singleton_iff] using ht with rfl|rfl
  · simpa only [show oddsExp (Real.log 2)=2 from oddsExp_log (2:ℝ≥0) (by norm_num)] using h.1
  · simpa only [show oddsExp (Real.log 3)=3 from oddsExp_log (3:ℝ≥0) (by norm_num)] using h.2

def OddsUnmarkedCanonicalExtension (hp : Measurable p) (P : Y→Measure S) (T : Y→Measure Ω)
    [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)] : Prop :=
  ∃ (D : PositiveBandArrow T P) (F : PositiveBandArrow P T),
    OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map ∧ FairExactSameAmbientSection D F ∧
    ∀ E : PositiveBandArrow P T,OddsLatticeExtension E→E.toSignedLinear=F.toSignedLinear

def OddsMarkedCanonicalExtension (P : Y→Measure S) (T : Y→Measure Ω)
    [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)] (p : S→B) (q : Ω→B) : Prop :=
  ∃ (D : MarkedBandPositiveDecoder P T p q) (F : PositiveBandArrow P T),
    FairExactSameAmbientSection D.toArrow F ∧ SignedBandMapBase F.toSignedLinear p q ∧
    ∀ E : PositiveBandArrow P T,OddsLatticeExtension E→SignedBandMapBase E.toSignedLinear p q→
      E.toSignedLinear=F.toSignedLinear

theorem oddsUnmarked_canonical_from_all (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) {R : ℕ→Set B}
    (hR : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (h₂ : μ (R 2)ᶜ=0) (hM : ∀ y,T y univ=P y univ)
    (hT : ∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j))
    (hOdds : ∀ c : ℝ≥0,0<c→ExactOddsTest P T c) : OddsUnmarkedCanonicalExtension hp P T := by
  obtain ⟨D,F,hD,hF⟩ := oddsSection_unmarked_from_all hp hP hFull hR h₂ hM hT hOdds
  refine ⟨D,F,hD,hF,?_⟩
  intro E hE
  exact oddsSection_unique hp hP hFull (oddsOriginalEvent_readout hp hD)
    (oddsUnmarked_lattice_is_section hp hP hFull hR h₂ hD.imageMass hD.recover hE) hF

theorem oddsMarked_canonical_from_all (hp : Measurable p) {q : Ω→B} (hq : Measurable q)
    (hP : ∀ y,(P y).map p=μ) (hQ : ∀ y,(T y).map q=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (hMarked : MarkedBasePasting P T p q)
    (hT : ∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j))
    (hOdds : ∀ c : ℝ≥0,0<c→ExactOddsTest P T c) : OddsMarkedCanonicalExtension P T p q := by
  obtain ⟨D,A,E,y₀,hD,hE,_,hA,hSD,_,_,_,_⟩ :=
    metricDecodingMarked.{us,uo,ub,uy,uy,uy} P T hp hq μ hP hQ hFull hMarked hT
  have hRead := marked_projection_readout hp hq D hA
  have hRisk := exactOdds_all_fair_risk hOdds
  let F := fairZeroRecoveredArrow hp hP hFull hRead hD.row hRisk
  obtain ⟨hL,hV,hJ,_⟩ := fairZeroRecoveredArrow_signed hp hP hFull hRead hD.row hRisk
  have hF : FairExactSameAmbientSection D.toArrow F :=
    ⟨hL,hV,hJ,fairZeroRecoveredArrow_row hp hP hFull hRead hD.row hRisk⟩
  refine ⟨D,F,hF,?_,?_⟩
  · intro s C hC
    have h := hSD.base (F.toSignedLinear s) C hC
    rw [hL s] at h
    exact h.symm
  · intro J hJ hJb
    exact oddsSection_unique hp hP hFull hRead
      (oddsMarked_lattice_is_section hp hq hP hFull D.toArrow_is_marked hJ hJb) hF

theorem printedOdds_unmarked_four_way (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) {R : ℕ→Set B}
    (hR : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (h₂ : μ (R 2)ᶜ=0) (hM : ∀ y,T y univ=P y univ)
    (hT : ∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j)) :
    (OddsTwoAndThree (P:=P) (T:=T) ↔ OddsNominalAffine P T) ∧
    (OddsNominalAffine P T ↔ OddsUnmarkedCanonicalExtension hp P T) ∧
    (OddsUnmarkedCanonicalExtension hp P T ↔ OddsInformationEquiv (P:=P) (T:=T)) ∧
    (OddsInformationEquiv (P:=P) (T:=T) ↔ ∀ c : ℝ≥0,0<c→ExactOddsTest P T c) := by
  have ha (h : OddsNominalAffine P T) :=
    oddsAll_from_unmarked hp hP hFull hR h₂ hM hT ∅ (Or.inr h)
  have hs := oddsUnmarked_canonical_from_all hp hP hFull hR h₂ hM hT
  have hi (h : OddsUnmarkedCanonicalExtension hp P T) : OddsInformationEquiv (P:=P) (T:=T) := by
    obtain ⟨D,F,hD,hF,_⟩ := h
    exact oddsInfo_from_unmarked_section hp hD hF
  have ht (h : ∀ c : ℝ≥0,0<c→ExactOddsTest P T c) : OddsTwoAndThree (P:=P) (T:=T) :=
    ⟨h _ (by norm_num),h _ (by norm_num)⟩
  refine ⟨⟨?_,fun h=>ht (ha h)⟩,⟨fun h=>hs (ha h),?_⟩,
    ⟨hi,fun h=>hs (oddsAll_from_info h)⟩,⟨oddsAll_from_info,fun h=>hi (hs h)⟩⟩
  · intro h
    have hAll := oddsAll_from_unmarked hp hP hFull hR h₂ hM hT _
      (Or.inl (oddsTwoAndThree_dense_branch h))
    obtain ⟨D,F,_,hF,_⟩ := hs hAll
    exact oddsSection_affine hF
  · rintro ⟨D,F,_,hF,_⟩
    exact oddsSection_affine hF

theorem printedOdds_marked_four_way (hp : Measurable p) {q : Ω→B} (hq : Measurable q)
    (hP : ∀ y,(P y).map p=μ) (hQ : ∀ y,(T y).map q=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (hMarked : MarkedBasePasting P T p q)
    (hT : ∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j)) :
    (OddsTwoAndThree (P:=P) (T:=T) ↔ OddsNominalAffine P T) ∧
    (OddsNominalAffine P T ↔ OddsMarkedCanonicalExtension P T p q) ∧
    (OddsMarkedCanonicalExtension P T p q ↔ OddsInformationEquiv (P:=P) (T:=T)) ∧
    (OddsInformationEquiv (P:=P) (T:=T) ↔ ∀ c : ℝ≥0,0<c→ExactOddsTest P T c) := by
  have ha (h : OddsNominalAffine P T) := oddsAll_from_marked hp hq hP hQ hFull hMarked hT ∅ (Or.inr h)
  have hs := oddsMarked_canonical_from_all hp hq hP hQ hFull hMarked hT
  have hi (h : OddsMarkedCanonicalExtension P T p q) : OddsInformationEquiv (P:=P) (T:=T) := by
    obtain ⟨D,F,hF,_,_⟩ := h
    exact oddsInfo_from_marked_section hp hq hF
  have ht (h : ∀ c : ℝ≥0,0<c→ExactOddsTest P T c) : OddsTwoAndThree (P:=P) (T:=T) :=
    ⟨h _ (by norm_num),h _ (by norm_num)⟩
  refine ⟨⟨?_,fun h=>ht (ha h)⟩,⟨fun h=>hs (ha h),?_⟩,
    ⟨hi,fun h=>hs (oddsAll_from_info h)⟩,⟨oddsAll_from_info,fun h=>hi (hs h)⟩⟩
  · intro h
    have hAll := oddsAll_from_marked hp hq hP hQ hFull hMarked hT _
      (Or.inl (oddsTwoAndThree_dense_branch h))
    obtain ⟨D,F,hF,_,_⟩ := hs hAll
    exact oddsSection_affine hF
  · rintro ⟨D,F,hF,_,_⟩
    exact oddsSection_affine hF

#print axioms printedOdds_unmarked_four_way
#print axioms printedOdds_marked_four_way
end OddsPrintedEquivalence


section OddsMultiplicativeDensity
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000

abbrev OddsPositive := Set.Ioi (0:ℝ)

def oddsPhysicalNN (a : OddsPositive) : ℝ≥0 := ⟨a.val,a.property.le⟩

theorem oddsPhysicalNN_pos (a : OddsPositive) : 0<oddsPhysicalNN a := by exact_mod_cast a.property

noncomputable def oddsPhysicalUnit (a : OddsPositive) : ℝ≥0ˣ :=
  Units.mk0 (oddsPhysicalNN a) (oddsPhysicalNN_pos a).ne'

def oddsUnitPhysical (a : ℝ≥0ˣ) : OddsPositive :=
  ⟨(↑(a:ℝ≥0):ℝ),by exact_mod_cast (pos_iff_ne_zero.mpr (Units.ne_zero a) : 0<(a:ℝ≥0))⟩

noncomputable def oddsExpUnit : Multiplicative ℝ →* ℝ≥0ˣ where
  toFun t := oddsPhysicalUnit (Real.expOrderIso t.toAdd)
  map_one' := by
    apply Units.ext
    apply Subtype.ext
    change Real.exp 0=1
    exact Real.exp_zero
  map_mul' := by
    intro x y
    apply Units.ext
    apply Subtype.ext
    change Real.exp (x.toAdd+y.toAdd)=Real.exp x.toAdd*Real.exp y.toAdd
    exact Real.exp_add _ _

theorem oddsPhysicalUnit_round_trip (a : OddsPositive) :
    oddsUnitPhysical (oddsPhysicalUnit a)=a := by
  apply Subtype.ext
  rfl

def oddsLogScales (S : Set OddsPositive) : Set ℝ := Real.expOrderIso.symm '' S

noncomputable def oddsMultiplicativeGenerated (S : Set OddsPositive) : Set OddsPositive :=
  oddsUnitPhysical '' (Subgroup.closure (oddsPhysicalUnit '' S) : Set ℝ≥0ˣ)

theorem oddsMultiplicativeGenerated_is_exp (S : Set OddsPositive) :
    oddsMultiplicativeGenerated S=Real.expOrderIso '' (AddSubgroup.closure (oddsLogScales S):Set ℝ) := by
  let L := oddsLogScales S
  let f := oddsExpUnit
  have hS : f '' (Multiplicative.toAdd ⁻¹' L) = oddsPhysicalUnit '' S := by
    ext a
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨z,hz,he⟩ := ht
      have he' : Real.expOrderIso t.toAdd=z :=
        (congrArg Real.expOrderIso he.symm).trans (Real.expOrderIso.apply_symm_apply z)
      exact ⟨z,hz,(congrArg oddsPhysicalUnit he').symm⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨Multiplicative.ofAdd (Real.expOrderIso.symm z),⟨z,hz,rfl⟩,?_⟩
      change oddsPhysicalUnit (Real.expOrderIso (Real.expOrderIso.symm z))=oddsPhysicalUnit z
      rw [Real.expOrderIso.apply_symm_apply]
  change oddsUnitPhysical '' (Subgroup.closure (oddsPhysicalUnit '' S) : Set ℝ≥0ˣ)=_
  rw [←hS,←f.map_closure,←AddSubgroup.toSubgroup_closure]
  ext a
  constructor
  · rintro ⟨z,⟨t,ht,htz⟩,rfl⟩
    refine ⟨t.toAdd,ht,?_⟩
    rw [←htz]
    exact (oddsPhysicalUnit_round_trip _).symm
  · rintro ⟨t,ht,rfl⟩
    refine ⟨f (Multiplicative.ofAdd t),⟨Multiplicative.ofAdd t,ht,rfl⟩,?_⟩
    exact oddsPhysicalUnit_round_trip _

theorem oddsMultiplicativeGenerated_dense_iff (S : Set OddsPositive) :
    Dense (oddsMultiplicativeGenerated S) ↔ Dense (AddSubgroup.closure (oddsLogScales S) : Set ℝ) := by
  rw [oddsMultiplicativeGenerated_is_exp]
  exact Real.expOrderIso.toHomeomorph.isDenseEmbedding.isDenseInducing.dense_image

theorem oddsExp_of_logScale (a : OddsPositive) :
    oddsExp (Real.expOrderIso.symm a)=oddsPhysicalNN a := by
  apply Subtype.ext
  change (↑(Real.exp (Real.expOrderIso.symm a)).toNNReal:ℝ)=a.val
  exact (Real.coe_toNNReal _ (Real.exp_nonneg _)).trans
    (congrArg Subtype.val (Real.expOrderIso.apply_symm_apply a))

#print axioms oddsMultiplicativeGenerated_is_exp
#print axioms oddsMultiplicativeGenerated_dense_iff
end OddsMultiplicativeDensity

section OddsExactCriterion
open InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.StatisticalExperiments
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1500000

universe us uo ub uy
variable {X : Type us} {Ω : Type uo} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B]
variable {P : Y→Measure X} {T : Y→Measure Ω} {p : X→B} {μ : Measure B}
variable [IsFiniteMeasure μ] [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)] [Nonempty Y]

theorem printedOdds_unmarked_multiplicative (Scales : Set OddsPositive)
    (hDense : Dense (oddsMultiplicativeGenerated Scales))
    (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) {R : ℕ→Set B}
    (hR : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (h₂ : μ (R 2)ᶜ=0) (hM : ∀ y,T y univ=P y univ)
    (hT : ∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j))
    (hTest : ∀ a∈Scales,ExactOddsTest P T (oddsPhysicalNN a)) :
    OddsUnmarkedCanonicalExtension hp P T := by
  apply oddsUnmarked_canonical_from_all hp hP hFull hR h₂ hM hT
  apply oddsAll_from_unmarked hp hP hFull hR h₂ hM hT (oddsLogScales Scales)
  refine Or.inl ⟨(oddsMultiplicativeGenerated_dense_iff _).mp hDense,?_⟩
  rintro t ⟨a,ha,rfl⟩
  simpa only [oddsExp_of_logScale] using hTest a ha

theorem printedOdds_marked_multiplicative (Scales : Set OddsPositive)
    (hDense : Dense (oddsMultiplicativeGenerated Scales))
    (hp : Measurable p) {q : Ω→B} (hq : Measurable q)
    (hP : ∀ y,(P y).map p=μ) (hQ : ∀ y,(T y).map q=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (hMarked : MarkedBasePasting P T p q)
    (hT : ∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j))
    (hTest : ∀ a∈Scales,ExactOddsTest P T (oddsPhysicalNN a)) :
    OddsMarkedCanonicalExtension P T p q := by
  apply oddsMarked_canonical_from_all hp hq hP hQ hFull hMarked hT
  apply oddsAll_from_marked hp hq hP hQ hFull hMarked hT (oddsLogScales Scales)
  refine Or.inl ⟨(oddsMultiplicativeGenerated_dense_iff _).mp hDense,?_⟩
  rintro t ⟨a,ha,rfl⟩
  simpa only [oddsExp_of_logScale] using hTest a ha

def OddsTestsForceMarked (Scales : Set OddsPositive) : Prop :=
  ∀ (X Ω B Y : Type) [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B] [Nonempty Y]
    (P : Y→Measure X) (T : Y→Measure Ω) [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
    (p : X→B) (q : Ω→B) (μ : Measure B) [IsFiniteMeasure μ],
    Measurable p→Measurable q→(∀ i,(P i).map p=μ)→(∀ i,(T i).map q=μ)→
    GeneratedCompleteLiftFamily P p μ→MarkedBasePasting P T p q→
    (∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j))→
    (∀ a∈Scales,ExactOddsTest P T (oddsPhysicalNN a))→ OddsMarkedCanonicalExtension P T p q

def OddsTestsForceUnmarked (Scales : Set OddsPositive) : Prop :=
  ∀ (X Ω B Y : Type) [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace B] [Nonempty Y]
    (P : Y→Measure X) (T : Y→Measure Ω) [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
    (p : X→B) (μ : Measure B) [IsFiniteMeasure μ] (hp : Measurable p),
    (∀ i,(P i).map p=μ)→GeneratedCompleteLiftFamily P p μ→
    ∀ R : ℕ→Set B,(∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))→
    μ (R 2)ᶜ=0→(∀ i,T i univ=P i univ)→
    (∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j))→
    (∀ a∈Scales,ExactOddsTest P T (oddsPhysicalNN a))→OddsUnmarkedCanonicalExtension hp P T

theorem printed_odds_subgroup_criterion (Scales : Set OddsPositive) :
    (OddsTestsForceUnmarked Scales ∧ OddsTestsForceMarked Scales) ↔
    Dense (oddsMultiplicativeGenerated Scales) := by
  constructor
  · rintro ⟨_,hM⟩
    by_contra hd
    obtain ⟨T,hProb,hQ,hMark,hTV,hOdd,hNot⟩ :=
      printedOdds_nondense_physical (oddsLogScales Scales)
        (fun hd' => hd ((oddsMultiplicativeGenerated_dense_iff _).mpr hd'))
    letI (i : UnitOddsRow) := hProb i
    have hOdd' (a : OddsPositive) (ha : a∈Scales) :
        ExactOddsTest printedOddsBinaryLaw T (oddsPhysicalNN a) := by
      rw [←oddsExp_of_logScale]
      exact hOdd _ ⟨a,ha,rfl⟩
    obtain ⟨D,F,hF,hb,hU⟩ := hM Bool BinaryTagSurface Unit UnitOddsRow printedOddsBinaryLaw T
      (fun _=>()) (fun _=>()) (Measure.dirac ()) measurable_const measurable_const
      (fun i=>printedOddsBinaryLaw_singleton_map _) hQ printedOddsBinaryLaw_complete hMark hTV hOdd'
    exact hNot (oddsSection_affine hF)
  · intro h
    constructor
    · intro X Ω B Y _ _ _ _ P T _ _ p μ _ hp hP hFull R hR h₂ hm hTV htest
      exact printedOdds_unmarked_multiplicative Scales h hp hP hFull hR h₂ hm hTV htest
    · intro X Ω B Y _ _ _ _ P T _ _ p q μ _ hp hq hP hQ hFull hM hTV htest
      exact printedOdds_marked_multiplicative Scales h hp hq hP hQ hFull hM hTV htest

theorem printed_odds_single_scale_never_forces (a : OddsPositive) :
    ¬ (OddsTestsForceUnmarked {a} ∧ OddsTestsForceMarked {a}) := by
  rw [printed_odds_subgroup_criterion,oddsMultiplicativeGenerated_dense_iff,oddsLogScales,image_singleton]
  exact oddsLog_singleton_not_dense _

#print axioms printedOdds_unmarked_multiplicative
#print axioms printedOdds_marked_multiplicative
#print axioms printed_odds_subgroup_criterion
#print axioms printed_odds_single_scale_never_forces
end OddsExactCriterion

end
end InvariantsAndUniversality.MeasureGeometry
