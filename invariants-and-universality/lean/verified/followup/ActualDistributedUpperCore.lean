module
public import PrintedOddsAdditiveSubgroups
import all PrintedOddsAdditiveSubgroups
public import Solution
import all Solution
public import MetricDecoding
import all MetricDecoding
import Mathlib.Tactic.Linarith

import Mathlib.Data.Nat.Pairing
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod

public import QuotaFeas
import all QuotaFeas
public import Mathlib.Algebra.Order.Floor.Ring
public import FairBinaryGlobalSectionUpper
import all FairBinaryGlobalSectionUpper
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public section
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal
set_option linter.style.haveILetI false

namespace InvariantsAndUniversality.MeasureGeometry
variable {X Ω I K : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
variable {G : I→Measure X} {H : K→Measure Ω}

theorem PositiveBandArrow.signedVal_totalVariation_order
    (A : PositiveBandArrow G H) (s : signedGeneratedBand G) :
    (A.signedVal s).totalVariation≤A.map s.val.totalVariation := by
  let p := s.val.toJordanDecomposition.posPart
  let n := s.val.toJordanDecomposition.negPart
  have hs := (signed_parts_sum G s.val).mp s.property
  letI := A.finite p hs.1
  letI := A.finite n hs.2
  change ((A.map p).toSignedMeasure-(A.map n).toSignedMeasure).totalVariation≤A.map (p+n)
  rw [A.add,SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  exact add_le_add Measure.sub_le Measure.sub_le

theorem PositiveBandArrow.map_order_of_finite_measures
    (A : PositiveBandArrow G H) {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ≤ν) : A.map μ≤A.map ν := by
  have hcongr {a b : Measure X} [IsFiniteMeasure a] [IsFiniteMeasure b] (hab : a=b) :
      A.map a=A.map b := by subst b; rfl
  have ha : A.map ((ν-μ)+μ)=A.map ν := hcongr (Measure.sub_add_cancel_of_le h)
  rw [A.add] at ha
  rw [←ha]
  exact Measure.le_add_left le_rfl

end InvariantsAndUniversality.MeasureGeometry

open InvariantsAndUniversality.MeasureGeometry
namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

noncomputable def oddsPrior (t : ℝ) : ℝ := Real.exp t/(1+Real.exp t)

theorem oddsPrior_unit (t : ℝ) : oddsPrior t∈Icc (0:ℝ) 1 :=
  ⟨div_nonneg (Real.exp_nonneg _) (by positivity),
    (div_le_one₀ (by positivity)).2 (by linarith)⟩

theorem oddsPrior_lipschitz : LipschitzWith 1 oddsPrior := by
  have mon (t s : ℝ) (hts : t≤s) : oddsPrior t≤oddsPrior s := by
    unfold oddsPrior
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [Real.exp_le_exp.2 hts]
  have H (t s : ℝ) (hts : t≤s) : oddsPrior s-oddsPrior t≤s-t := by
    have hE : 0<Real.exp s := Real.exp_pos _
    have hD : 0<(1+Real.exp s)*(1+Real.exp t) := by positivity
    have hD' : Real.exp s≤(1+Real.exp s)*(1+Real.exp t) := by
      nlinarith [Real.exp_nonneg t,mul_nonneg (Real.exp_nonneg s) (Real.exp_nonneg t)]
    have hc : 0≤Real.exp s-Real.exp t := sub_nonneg.2 (Real.exp_le_exp.2 hts)
    have he : oddsPrior s-oddsPrior t =
        (Real.exp s-Real.exp t)/((1+Real.exp s)*(1+Real.exp t)) := by
      unfold oddsPrior
      field_simp
      ring
    rw [he]
    refine (div_le_div_of_nonneg_left hc hE hD').trans ?_
    rw [sub_div,div_self hE.ne',←Real.exp_sub]
    linarith [Real.add_one_le_exp (t-s)]
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
  rcases le_total t s with h|h
  · rw [abs_of_nonpos (sub_nonpos.2 (mon t s h)),abs_of_nonpos (sub_nonpos.2 h),neg_sub,neg_sub]
    exact H t s h
  · rw [abs_of_nonneg (sub_nonneg.2 (mon s t h)),abs_of_nonneg (sub_nonneg.2 h)]
    exact H s t h

section PhysicalNormalizedGain
variable {Ω S B Y P : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace B]
theorem oddsTotalVariation_add_le (u v : SignedMeasure Ω) :
    (u+v).totalVariation ≤ u.totalVariation+v.totalVariation := by
  let a := u.toJordanDecomposition.posPart+v.toJordanDecomposition.posPart
  let b := u.toJordanDecomposition.negPart+v.toJordanDecomposition.negPart
  have h : u+v = a.toSignedMeasure-b.toSignedMeasure := by
    have hu := u.toSignedMeasure_toJordanDecomposition
    have hv := v.toSignedMeasure_toJordanDecomposition
    rw [JordanDecomposition.toSignedMeasure] at hu hv
    refine (congrArg₂ (· + ·) hu.symm hv.symm).trans ?_
    dsimp [a,b]
    rw [Measure.toSignedMeasure_add,Measure.toSignedMeasure_add]
    abel
  have hB : a+b = u.totalVariation+v.totalVariation := by
    simp only [a,b,SignedMeasure.totalVariation]
    ac_rfl
  rw [←hB,h]
  rw [SignedMeasure.totalVariation,Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,
    Measure.jordanDecompositionOfToSignedMeasureSub_negPart]
  exact add_le_add Measure.sub_le Measure.sub_le

theorem oddsTotalVariation_smul (r : ℝ) (hr : 0≤r) (u : SignedMeasure Ω) :
    (r • u).totalVariation=r.toNNReal • u.totalVariation := by
  rw [SignedMeasure.totalVariation,SignedMeasure.toJordanDecomposition_smul_real,
    JordanDecomposition.real_smul_posPart_nonneg _ _ hr,
    JordanDecomposition.real_smul_negPart_nonneg _ _ hr]
  exact (smul_add r.toNNReal _ _).symm


theorem oddsTotalVariation_toSigned (u : Measure Ω) [IsFiniteMeasure u] :
    u.toSignedMeasure.totalVariation=u := by
  let J : JordanDecomposition Ω := ⟨u,0,Measure.MutuallySingular.zero_right⟩
  have H : u.toSignedMeasure=J.toSignedMeasure := by
    simp [J,JordanDecomposition.toSignedMeasure,Measure.toSignedMeasure_zero]
  rw [SignedMeasure.totalVariation,SignedMeasure.toJordanDecomposition_eq H]
  simp [J]

theorem oddsTotalVariation_smul_abs (r : ℝ) (u : SignedMeasure Ω) :
    (r • u).totalVariation=(|r|).toNNReal • u.totalVariation := by
  by_cases h : 0≤r
  · simpa [abs_of_nonneg h] using oddsTotalVariation_smul r h u
  · have h₀ : r≤0 := le_of_not_ge h
    rw [abs_of_nonpos h₀,show r • u=-((-r) • u) by
      have h := neg_smul (-r) u
      simpa only [neg_neg] using h, SignedMeasure.totalVariation_neg]
    exact oddsTotalVariation_smul (-r) (neg_nonneg.2 h₀) u

noncomputable def oddsSignedPair
    {T : Y→Measure Ω} (u v : signedGeneratedBand T) (a : ℝ) : signedGeneratedBand T :=
  a • (u+v)-v

theorem oddsSignedPair_delta {T : Y→Measure Ω} (u v : signedGeneratedBand T) (a b : ℝ) :
    oddsSignedPair u v a=oddsSignedPair u v b+(a-b) • (u+v) := by
  apply Subtype.ext
  change a • (u.val+v.val)-v.val=b • (u.val+v.val)-v.val+(a-b) • (u.val+v.val)
  rw [sub_smul a b (u.val+v.val)]
  abel

theorem oddsSignedPair_convex_diff {T : Y→Measure Ω} (u v : signedGeneratedBand T) (a : ℝ) :
    oddsSignedPair u v a=a • u-(1-a) • v := by
  apply Subtype.ext
  change a • (u.val+v.val)-v.val=a • u.val-(1-a) • v.val
  rw [sub_smul (1:ℝ) a v.val,one_smul,smul_add]
  abel

noncomputable def baseOddsVariation {T : Y→Measure Ω} {U : P→Measure S}
    (D : PositiveBandArrow T U) (p : S→B) (u : signedGeneratedBand T) : Measure B :=
  (D.map u.val.totalVariation).map p

theorem baseOddsVariation_finite {T : Y→Measure Ω} {U : P→Measure S}
    (D : PositiveBandArrow T U) (p : S→B) (u : signedGeneratedBand T) :
    IsFiniteMeasure (baseOddsVariation D p u) := by
  unfold baseOddsVariation
  letI := D.finite u.val.totalVariation ((signedGeneratedBand_mem_iff T u.val).mp u.property)
  infer_instance

theorem baseOddsVariation_add_le {T : Y→Measure Ω} {U : P→Measure S}
    (D : PositiveBandArrow T U) {p : S→B} (hp : Measurable p) (u v : signedGeneratedBand T) :
    baseOddsVariation D p (u+v)≤baseOddsVariation D p u+baseOddsVariation D p v := by
  change (D.map (u.val+v.val).totalVariation).map p≤_
  have hl := D.map_order_of_finite_measures (oddsTotalVariation_add_le u.val v.val)
  rw [D.add] at hl
  exact (Measure.map_mono hl hp).trans_eq (Measure.map_add _ _ hp)

theorem baseOddsVariation_smul_abs {T : Y→Measure Ω} {U : P→Measure S}
    (D : PositiveBandArrow T U) {p : S→B} (hp : Measurable p) (c : ℝ)
    (u : signedGeneratedBand T) :
    baseOddsVariation D p (c • u)=(|c|).toNNReal • baseOddsVariation D p u := by
  change (D.map (c • u.val).totalVariation).map p=_
  have hcongr {a b : Measure Ω} [IsFiniteMeasure a] [IsFiniteMeasure b] (h : a=b) :
      D.map a=D.map b := by subst b; rfl
  exact (congrArg (fun m : Measure S=>m.map p)
    ((hcongr (oddsTotalVariation_smul_abs c u.val)).trans (D.smul _ _))).trans
      (Measure.map_smul (|c|).toNNReal hp.aemeasurable)

theorem baseOddsVariation_positive {T : Y→Measure Ω} {U : P→Measure S}
    (D : PositiveBandArrow T U) (p : S→B) (u : Measure Ω) [IsFiniteMeasure u]
    (hu : CountablyGeneratedAC T u) :
    baseOddsVariation D p (⟨u.toSignedMeasure,signed_toSignedMeasure_mem T u hu⟩) =
      (D.map u).map p := by
  have hc {a b : Measure Ω} [IsFiniteMeasure a] [IsFiniteMeasure b] (h : a=b) :
      D.map a=D.map b := by subst b; rfl
  exact congrArg (fun r : Measure S=>r.map p) (hc (oddsTotalVariation_toSigned u))

theorem baseOddsVariation_pair_delta_le {T : Y→Measure Ω} {U : P→Measure S}
    (D : PositiveBandArrow T U) {p : S→B} (hp : Measurable p) (u v : signedGeneratedBand T)
    (a b : ℝ) :
    baseOddsVariation D p (oddsSignedPair u v a) ≤
      baseOddsVariation D p (oddsSignedPair u v b)+(|a-b|).toNNReal • baseOddsVariation D p (u+v) := by
  rw [oddsSignedPair_delta u v a b]
  refine (baseOddsVariation_add_le D hp _ _).trans_eq ?_
  rw [baseOddsVariation_smul_abs D hp]

#print axioms baseOddsVariation_pair_delta_le
end PhysicalNormalizedGain

#print axioms InvariantsAndUniversality.MeasureGeometry.PositiveBandArrow.signedVal_totalVariation_order
#print axioms oddsPrior_lipschitz
theorem baseOddsVariation_pair_range {Ω S B Y P : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace B]
    {T : Y→Measure Ω} {U : P→Measure S}
    (D : PositiveBandArrow T U) {p : S→B} (hp : Measurable p) (u v : signedGeneratedBand T)
    (μ : Measure B) (hu : baseOddsVariation D p u=μ) (hv : baseOddsVariation D p v=μ)
    {a : ℝ} (ha : a∈Icc (0:ℝ) 1) :
    baseOddsVariation D p (oddsSignedPair u v a)≤μ := by
  rw [oddsSignedPair_convex_diff,sub_eq_add_neg (a • u) ((1-a) • v),←neg_smul (1-a) v]
  refine (baseOddsVariation_add_le D hp _ _).trans_eq ?_
  rw [baseOddsVariation_smul_abs D hp,baseOddsVariation_smul_abs D hp,hu,hv,abs_neg,
    abs_of_nonneg ha.1,abs_of_nonneg (sub_nonneg.2 ha.2),←add_smul]
  have h : a.toNNReal+(1-a).toNNReal=1 := by
    apply Subtype.ext
    change (a.toNNReal:ℝ)+((1-a).toNNReal:ℝ)=1
    rw [Real.coe_toNNReal a ha.1,Real.coe_toNNReal (1-a) (sub_nonneg.2 ha.2)]
    ring
  rw [h,one_smul]

theorem baseOddsVariation_pair_real_lipschitz {Ω S B Y P : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace B]
    {T : Y→Measure Ω} {U : P→Measure S}
    (D : PositiveBandArrow T U) {p : S→B} (hp : Measurable p) (u v : signedGeneratedBand T)
    (μ : Measure B) [IsFiniteMeasure μ]
    (hu : baseOddsVariation D p u=μ) (hv : baseOddsVariation D p v=μ)
    (a b : ℝ) (W : Set B) :
    abs ((baseOddsVariation D p (oddsSignedPair u v a)).real W-
        (baseOddsVariation D p (oddsSignedPair u v b)).real W)≤2*abs (a-b)*μ.real W := by
  have hUV : baseOddsVariation D p (u+v)≤μ+μ := by
    have H := baseOddsVariation_add_le D hp u v
    rwa [hu,hv] at H
  have hle (a b : ℝ) : (baseOddsVariation D p (oddsSignedPair u v a)).real W≤
      (baseOddsVariation D p (oddsSignedPair u v b)).real W+2*abs (a-b)*μ.real W := by
    let r : ℝ≥0 := (|a-b|).toNNReal
    let av := baseOddsVariation D p (oddsSignedPair u v a)
    let bv := baseOddsVariation D p (oddsSignedPair u v b)
    haveI : IsFiniteMeasure bv := baseOddsVariation_finite D p _
    have H : av≤bv+r • (μ+μ) := (baseOddsVariation_pair_delta_le D hp u v a b).trans
      (add_le_add le_rfl (by
        intro E
        rw [Measure.coe_nnreal_smul_apply,Measure.coe_nnreal_smul_apply]
        exact mul_le_mul_right (hUV E) _))
    change av.real W≤bv.real W+_
    apply (ENNReal.toReal_mono (measure_ne_top (bv+r • (μ+μ)) W) (H W)).trans_eq
    rw [←measureReal_def,measureReal_add_apply,finite_real_scalar,measureReal_add_apply,Real.coe_toNNReal _ (abs_nonneg _)]
    ring
  have h₁ := hle a b
  have h₂ := hle b a
  rw [abs_sub_comm] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def oddsBandIdentity {X I : Type*} [MeasurableSpace X] (G : I→Measure X) :
    PositiveBandArrow G G where
  map μ := μ
  finite _ _ := inferInstance
  mem _ _ h := h
  add _ _ := rfl
  smul _ _ := rfl

noncomputable def physicalOddsGainLaw {Ω S B Y P : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace B]
    {T : Y→Measure Ω} {U : P→Measure S}
    (D : PositiveBandArrow T U) (p : S→B) (u v : signedGeneratedBand T) (t : ℝ) :
    Measure B :=
  let Z := oddsSignedPair u v (oddsPrior t)
  (1/2:ℝ≥0) • (baseOddsVariation D p Z-
    baseOddsVariation (oddsBandIdentity U) p (D.toSignedLinear Z))

theorem physicalOddsGainLaw_actual_budget_and_lipschitz {Ω S B Y P : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace B]
    {T : Y→Measure Ω} {U : P→Measure S}
    (D : PositiveBandArrow T U) {p : S→B} (hp : Measurable p)
    (u v : Measure Ω) [IsFiniteMeasure u] [IsFiniteMeasure v]
    (hu : CountablyGeneratedAC T u) (hv : CountablyGeneratedAC T v)
    (μ : Measure B) [IsFiniteMeasure μ]
    (hmU : (D.map u).map p=μ) (hmV : (D.map v).map p=μ) :
    let a : signedGeneratedBand T := ⟨u.toSignedMeasure,signed_toSignedMeasure_mem T u hu⟩
    let b : signedGeneratedBand T := ⟨v.toSignedMeasure,signed_toSignedMeasure_mem T v hv⟩
    let ν := physicalOddsGainLaw D p a b
    (∀ t,ν t≤μ) ∧ (∀ (t s : ℝ) (W : Set B),MeasurableSet W →
      abs ((ν t).real W-(ν s).real W)≤2*abs (t-s)*μ.real W) := by
  let a : signedGeneratedBand T := ⟨u.toSignedMeasure,signed_toSignedMeasure_mem T u hu⟩
  let b : signedGeneratedBand T := ⟨v.toSignedMeasure,signed_toSignedMeasure_mem T v hv⟩
  let J := oddsBandIdentity U
  let A (t : ℝ) := baseOddsVariation D p (oddsSignedPair a b (oddsPrior t))
  let B' (t : ℝ) := baseOddsVariation J p (D.toSignedLinear (oddsSignedPair a b (oddsPrior t)))
  let ν := physicalOddsGainLaw D p a b
  have hA : ∀ t, A t≤μ := fun t =>baseOddsVariation_pair_range D hp a b μ
    ((baseOddsVariation_positive D p u hu).trans hmU)
    ((baseOddsVariation_positive D p v hv).trans hmV) (oddsPrior_unit t)
  have hsrc (t : ℝ) : D.toSignedLinear (oddsSignedPair a b t)=
      oddsSignedPair (D.toSignedLinear a) (D.toSignedLinear b) t := by
    apply Subtype.ext
    change D.signedVal (t • (a+b)-b)=t • (D.signedVal a+D.signedVal b)-D.signedVal b
    rw [sub_eq_add_neg (t • (a+b)) b,D.signedVal_add,D.signedVal_smul,D.signedVal_add,D.signedVal_neg]
    rfl
  have hpos {r : Measure Ω} [IsFiniteMeasure r] (hr : CountablyGeneratedAC T r) :
      baseOddsVariation J p (D.toSignedLinear
        (⟨r.toSignedMeasure,signed_toSignedMeasure_mem T r hr⟩ : signedGeneratedBand T))=
          (D.map r).map p := by
    haveI : IsFiniteMeasure (D.map r) := D.finite _ hr
    change ((D.signedVal ⟨r.toSignedMeasure,signed_toSignedMeasure_mem T r hr⟩).totalVariation).map p=_
    rw [D.signedVal_positive r hr]
    change Measure.map p (D.map r).toSignedMeasure.totalVariation=_
    rw [oddsTotalVariation_toSigned]
  have hB (t : ℝ) : B' t≤A t := by
    change ((D.signedVal (oddsSignedPair a b (oddsPrior t))).totalVariation).map p ≤_
    exact Measure.map_mono (D.signedVal_totalVariation_order _) hp
  have hAL (t s : ℝ) (W : Set B) :
      abs ((A t).real W-(A s).real W)≤2*abs (oddsPrior t-oddsPrior s)*μ.real W :=
    baseOddsVariation_pair_real_lipschitz D hp a b μ
      ((baseOddsVariation_positive D p u hu).trans hmU)
      ((baseOddsVariation_positive D p v hv).trans hmV) _ _ W
  have hBL (t s : ℝ) (W : Set B) :
      abs ((B' t).real W-(B' s).real W)≤2*abs (oddsPrior t-oddsPrior s)*μ.real W := by
    have hJ := baseOddsVariation_pair_real_lipschitz J hp (D.toSignedLinear a) (D.toSignedLinear b) μ
      ((hpos hu).trans hmU) ((hpos hv).trans hmV) (oddsPrior t) (oddsPrior s) W
    unfold B'
    rwa [hsrc,hsrc]
  have hν (t : ℝ) : ν t=(1/2:ℝ≥0) • (A t-B' t) := rfl
  have hreal (t : ℝ) (W : Set B) (hW : MeasurableSet W) :
      (ν t).real W=((A t).real W-(B' t).real W)/2 := by
    haveI : IsFiniteMeasure (A t) := baseOddsVariation_finite D p _
    haveI : IsFiniteMeasure (B' t) := baseOddsVariation_finite J p _
    rw [hν,finite_real_scalar,measureReal_def,Measure.sub_apply hW (hB t),
      ENNReal.toReal_sub_of_le (hB t W) (measure_ne_top _ _)]
    change (1/2:ℝ)*((A t W).toReal-(B' t W).toReal)=_
    simp only [measureReal_def]
    ring
  refine ⟨?_,?_⟩
  · intro t
    change ν t≤μ
    rw [hν]
    have h := (Measure.sub_le : A t-B' t≤A t).trans (hA t)
    apply (show (1/2:ℝ≥0) • (A t-B' t)≤(1/2:ℝ≥0) • μ by
      intro W
      rw [Measure.coe_nnreal_smul_apply,Measure.coe_nnreal_smul_apply]
      exact mul_le_mul_right (h W) _).trans
    have h₁ : (1/2:ℝ≥0)≤1 := by norm_num
    intro W
    rw [Measure.coe_nnreal_smul_apply]
    simpa only [ENNReal.coe_one,one_mul] using
      (mul_le_mul_left (ENNReal.coe_le_coe.mpr h₁) (μ W))
  · intro t s W hW
    change abs ((ν t).real W-(ν s).real W)≤_
    rw [hreal t W hW,hreal s W hW]
    rw [show ((A t).real W-(B' t).real W)/2-((A s).real W-(B' s).real W)/2=
      (((A t).real W-(A s).real W)+((B' s).real W-(B' t).real W))/2 by ring,
      abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
    have h := (oddsPrior_lipschitz.dist_le_mul t s)
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at h
    have h₁ := hAL t s W
    have h₂ := (abs_sub_comm ((B' s).real W) ((B' t).real W)).trans_le (hBL t s W)
    have h₃ := mul_le_mul_of_nonneg_right h (measureReal_nonneg (μ:=μ) (s:=W))
    calc
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h₁ h₂)
      _ = 4*(abs (oddsPrior t-oddsPrior s)*μ.real W) := by ring
      _ ≤ 4*(abs (t-s)*μ.real W) := mul_le_mul_of_nonneg_left h₃ (by norm_num)
      _ = _ := by ring

#print axioms physicalOddsGainLaw_actual_budget_and_lipschitz

theorem oddsBandPhysicalSignedPair_readout {Ω S Y P : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {T : Y→Measure Ω} {U : P→Measure S}
    (D : PositiveBandArrow T U) (u v : Measure Ω) [IsFiniteMeasure u] [IsFiniteMeasure v]
    (hu : CountablyGeneratedAC T u) (hv : CountablyGeneratedAC T v) (a : ℝ) :
    letI := D.finite u hu
    letI := D.finite v hv
    D.signedVal (oddsSignedPair
      ⟨u.toSignedMeasure,signed_toSignedMeasure_mem T u hu⟩
      ⟨v.toSignedMeasure,signed_toSignedMeasure_mem T v hv⟩ a)=
        a • (D.map u).toSignedMeasure-(1-a) • (D.map v).toSignedMeasure := by
  letI := D.finite u hu
  letI := D.finite v hv
  let U₀ : signedGeneratedBand T := ⟨u.toSignedMeasure,signed_toSignedMeasure_mem T u hu⟩
  let V₀ : signedGeneratedBand T := ⟨v.toSignedMeasure,signed_toSignedMeasure_mem T v hv⟩
  change D.signedVal (oddsSignedPair U₀ V₀ a)=_
  rw [oddsSignedPair_convex_diff,sub_eq_add_neg (a • U₀) ((1-a) • V₀),D.signedVal_add,
    D.signedVal_neg,D.signedVal_smul,D.signedVal_smul]
  rw [D.signedVal_positive u hu,D.signedVal_positive v hv]
  rfl

theorem physicalOddsGainLaw_exact_classification_univ {Ω S B Y P : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace B]
    {T : Y→Measure Ω} {U : P→Measure S}
    (D : PositiveBandArrow T U) {p : S→B} (hp : Measurable p)
    (hMass : ∀ (m : Measure Ω) [IsFiniteMeasure m],CountablyGeneratedAC T m → D.map m univ=m univ)
    (u v : Measure Ω) [IsFiniteMeasure u] [IsFiniteMeasure v]
    (hu : CountablyGeneratedAC T u) (hv : CountablyGeneratedAC T v) (t : ℝ) :
    letI := D.finite u hu
    letI := D.finite v hv
    let x : signedGeneratedBand T := ⟨u.toSignedMeasure,signed_toSignedMeasure_mem T u hu⟩
    let y : signedGeneratedBand T := ⟨v.toSignedMeasure,signed_toSignedMeasure_mem T v hv⟩
    let a := oddsPrior t
    (physicalOddsGainLaw D p x y t).real univ=
      ((a • u.toSignedMeasure-(1-a) • v.toSignedMeasure).totalVariation.real univ-
        (a • (D.map u).toSignedMeasure-(1-a) • (D.map v).toSignedMeasure).totalVariation.real univ)/2 := by
  letI := D.finite u hu
  letI := D.finite v hv
  let x : signedGeneratedBand T := ⟨u.toSignedMeasure,signed_toSignedMeasure_mem T u hu⟩
  let y : signedGeneratedBand T := ⟨v.toSignedMeasure,signed_toSignedMeasure_mem T v hv⟩
  let a := oddsPrior t
  let z := oddsSignedPair x y a
  let μ := baseOddsVariation D p z
  let ν := baseOddsVariation (oddsBandIdentity U) p (D.toSignedLinear z)
  have hm : ν≤μ := Measure.map_mono (D.signedVal_totalVariation_order z) hp
  haveI : IsFiniteMeasure ν := baseOddsVariation_finite _ _ _
  haveI : IsFiniteMeasure μ := baseOddsVariation_finite _ _ _
  change ((1/2:ℝ≥0) • (μ-ν)).real univ=_
  rw [finite_real_scalar,measureReal_def,Measure.sub_apply MeasurableSet.univ hm,
    ENNReal.toReal_sub_of_le (hm _) (measure_ne_top _ _)]
  have hμ : μ univ=z.val.totalVariation univ := by
    change (D.map z.val.totalVariation).map p univ=_
    rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ,hMass _
      ((signedGeneratedBand_mem_iff T z.val).mp z.property)]
  have hν : ν univ=(D.signedVal z).totalVariation univ := by
    change ((D.signedVal z).totalVariation.map p) univ=_
    rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ]
  have he : z.val=a • u.toSignedMeasure-(1-a) • v.toSignedMeasure := by
    unfold z
    rw [oddsSignedPair_convex_diff]
    rfl
  rw [hμ,hν,he,oddsBandPhysicalSignedPair_readout D u v hu hv]
  change (1/2:ℝ)*(_-_) = (_-_)/2
  simp only [measureReal_def]
  ring

#print axioms physicalOddsGainLaw_exact_classification_univ

section ActualOddsProjection
universe us uo ub uy
variable {X : Type us} {B : Type ub} {Ω : Type uo} {Y : Type uy}
variable [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure X} {T : Y→Measure Ω}
variable [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
variable {p : X→B} {m : Measure B} [IsFiniteMeasure m]

theorem unmarked_nonlinear_original_event_cut (hp : Measurable p)
    {D : PositiveBandArrow T P} {A : PartialRowRepresentation P T p} {E}
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    (hE : NonlinearMeasureSolidExtensionSpec P p hp m T D.map D.toSignedLinear E)
    {ν : Measure X} (hν : InMeasureSolidHull P p m ν) {C : Set X} (hC : MeasurableSet C) :
    letI := hE.finite ν hν
    E (ν.restrict C) = finiteBandPart (partialRowBandImage A (sourceEventFamily P C)) (E ν) := by
  let G := partialRowBandImage A (sourceEventFamily P C)
  let r := ν.restrict C
  have hr := hν.downward hp (Measure.restrict_le_self (s:=C))
  letI : IsFiniteMeasure ν := measure_solidHull_finite hp hν.2
  letI : IsFiniteMeasure r := inferInstanceAs (IsFiniteMeasure (ν.restrict C))
  letI : IsFiniteMeasure (E r) := hE.finite r hr
  letI : IsFiniteMeasure (E ν) := hE.finite ν hν
  have hMono : E r≤E ν :=
    le_of_inf_eq (by rw [← hE.inf _ _ hr hν,inf_eq_left.mpr Measure.restrict_le_self])
  have hComm (u : Measure X) [IsFiniteMeasure u] (hu : InMeasureSolidHull P p m u)
      [IsFiniteMeasure (E u)] : D.map (finiteBandPart G (E u))=u.restrict C := by
    simpa only [hE.recover u hu,sourceEventFamily_projection hu.1 hC] using
      (hA.intertwine (sourceEventFamily P C) (E u) (hE.image u hu))
  have hh (u : Measure X) [IsFiniteMeasure u] (hu : InMeasureSolidHull P p m u)
      [IsFiniteMeasure (E u)] :
      finiteBandPart G (E u) univ=(u.restrict C) univ := by
    rw [←hD.imageMass _ (finiteBandPart_mem G (E u) |>.of_generators
        (fun j=>partialRowBandImage_mem A (sourceEventFamily P C) j)),hComm u hu]
  have hId : finiteBandPart G (E r)=E r := by
    refine Measure.eq_of_le_of_measure_univ_eq (finiteBandPart_le _ _) ?_
    rw [hh r hr,Measure.restrict_restrict hC,inter_self,hE.mass r hr]
  have hl : E r≤finiteBandPart G (E ν) :=
    finiteBandPart_greatest G (by rw [← hId]; exact finiteBandPart_mem G (E r)) hMono
  refine Measure.eq_of_le_of_measure_univ_eq hl ?_
  rw [hE.mass r hr,hh ν hν]


theorem signedTotalVariation_restrict_exact {S : Type*} [MeasurableSpace S]
    (s : SignedMeasure S) {C : Set S} (hC : MeasurableSet C) :
    SignedMeasure.totalVariation (s.restrict C)=s.totalVariation.restrict C := by
  let J := s.toJordanDecomposition
  let K : JordanDecomposition S :=
    ⟨J.posPart.restrict C,J.negPart.restrict C,
      J.mutuallySingular.mono Measure.restrict_le_self Measure.restrict_le_self⟩
  have he : s.restrict C=K.toSignedMeasure := by
    change s.restrict C=(J.posPart.restrict C).toSignedMeasure-(J.negPart.restrict C).toSignedMeasure
    rw [←Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure _ _ hC,
      ←Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure _ _ hC,←VectorMeasure.restrict_sub]
    exact congrArg (fun z : SignedMeasure S=>z.restrict C) (signed_eq_diff_parts s)
  rw [SignedMeasure.totalVariation,SignedMeasure.toJordanDecomposition_eq he]
  exact (Measure.restrict_add _ _ _).symm

theorem signedScaledDiff_restrict_exact {S : Type*} [MeasurableSpace S]
    (a b : Measure S) [IsFiniteMeasure a] [IsFiniteMeasure b] {C : Set S}
    (hC : MeasurableSet C) (c : ℝ) :
    (a.toSignedMeasure-c • b.toSignedMeasure).restrict C=
      (a.restrict C).toSignedMeasure-c • (b.restrict C).toSignedMeasure := by
  rw [VectorMeasure.restrict_sub,VectorMeasure.restrict_smul,
    ←Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure _ _ hC,
    ←Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure _ _ hC]

theorem unmarked_fairBinaryVariation_actualReadout (hp : Measurable p)
    {D : PositiveBandArrow T P} {A : PartialRowRepresentation P T p} {E}
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    (hE : NonlinearMeasureSolidExtensionSpec P p hp m T D.map D.toSignedLinear E)
    {u v : Measure X} (hu : InMeasureSolidHull P p m u) (hv : InMeasureSolidHull P p m v)
    {C : Set X} (hC : MeasurableSet C) (c : ℝ) :
    letI := hE.finite u hu
    letI := hE.finite v hv
    letI := hE.finite (u.restrict C) (hu.downward hp Measure.restrict_le_self)
    letI := hE.finite (v.restrict C) (hv.downward hp Measure.restrict_le_self)
    D.map ((E u).toSignedMeasure-c • (E v).toSignedMeasure).totalVariation C =
      ((E (u.restrict C)).toSignedMeasure-c • (E (v.restrict C)).toSignedMeasure).totalVariation univ := by
  letI : IsFiniteMeasure (E u) := hE.finite u hu
  letI : IsFiniteMeasure (E v) := hE.finite v hv
  letI : IsFiniteMeasure (E (u.restrict C)) := hE.finite _ (hu.downward hp Measure.restrict_le_self)
  letI : IsFiniteMeasure (E (v.restrict C)) := hE.finite _ (hv.downward hp Measure.restrict_le_self)
  let a := E u
  let b := E v
  let z := a.toSignedMeasure-c • b.toSignedMeasure
  have hza : CountablyGeneratedAC T z.totalVariation := by
    let sa : signedGeneratedBand T := ⟨a.toSignedMeasure,signed_toSignedMeasure_mem T a (hE.image u hu)⟩
    let sb : signedGeneratedBand T := ⟨b.toSignedMeasure,signed_toSignedMeasure_mem T b (hE.image v hv)⟩
    exact (sa-c • sb).2
  let L := z.totalVariation
  let G := partialRowBandImage A (sourceEventFamily P C)
  let M := a+b+L
  let V := bandCarrier G M
  have hV : MeasurableSet V := bandCarrier_measurable _ _
  letI : IsFiniteMeasure (D.map L) := D.finite _ hza
  have hComm : D.map (finiteBandPart G L) = (D.map L).restrict C := by
    have hh := hA.intertwine (sourceEventFamily P C) L hza
    simpa only [sourceEventFamily_projection (D.mem L hza) hC] using hh
  have hMass : D.map L C=finiteBandPart G L univ := by
    rw [←hD.imageMass _ (hza.mono (finiteBandPart_le G L)),hComm,Measure.restrict_apply_univ]
  have ha : E (u.restrict C)=a.restrict V := by
    rw [unmarked_nonlinear_original_event_cut hp hD hA hE hu hC]
    exact finiteBandPart_eq_restrict_of_le G (show a≤M from
      (Measure.le_add_right (le_rfl:a≤a)).trans (Measure.le_add_right le_rfl))
  have hb : E (v.restrict C)=b.restrict V := by
    rw [unmarked_nonlinear_original_event_cut hp hD hA hE hv hC]
    exact finiteBandPart_eq_restrict_of_le G (show b≤M from
      (Measure.le_add_left (le_rfl:b≤b)).trans (Measure.le_add_right le_rfl))
  have hEq (d e : Measure Ω) [IsFiniteMeasure d] [IsFiniteMeasure e] (hde : d=e) :
      d.toSignedMeasure=e.toSignedMeasure := finite_signed_conversion_congr hde
  change D.map L C=((E (u.restrict C)).toSignedMeasure-c • (E (v.restrict C)).toSignedMeasure).totalVariation univ
  rw [hMass,finiteBandPart_eq_restrict_of_le G (show L≤M from Measure.le_add_left le_rfl),
    ←signedTotalVariation_restrict_exact _ hV,signedScaledDiff_restrict_exact a b hV,
    hEq _ _ ha,hEq _ _ hb]


theorem unmarked_odds_variation_measurable_patch (hp : Measurable p)
    {D : PositiveBandArrow T P} {A : PartialRowRepresentation P T p} {E}
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    (hE : NonlinearMeasureSolidExtensionSpec P p hp m T D.map D.toSignedLinear E)
    {u v : Measure X} (hu : InMeasureSolidHull P p m u) (hv : InMeasureSolidHull P p m v)
    {C : Set X} (hC : MeasurableSet C) {a : ℝ} (ha : 0<a) (b : ℝ) :
    letI := hE.finite u hu
    letI := hE.finite v hv
    letI := hE.finite (u.restrict C) (hu.downward hp Measure.restrict_le_self)
    letI := hE.finite (v.restrict C) (hv.downward hp Measure.restrict_le_self)
    D.map (a • (E u).toSignedMeasure-b • (E v).toSignedMeasure).totalVariation C =
      (a • (E (u.restrict C)).toSignedMeasure-b • (E (v.restrict C)).toSignedMeasure).totalVariation univ := by
  letI := hE.finite u hu
  letI := hE.finite v hv
  letI := hE.finite (u.restrict C) (hu.downward hp Measure.restrict_le_self)
  letI := hE.finite (v.restrict C) (hv.downward hp Measure.restrict_le_self)
  have hscale (U V : SignedMeasure Ω) :
      (a • U-b • V).totalVariation = a.toNNReal • (U-(b/a) • V).totalVariation := by
    rw [show a • U-b • V=a • (U-(b/a) • V) by
      rw [smul_sub,←mul_smul,show a*(b/a)=b by exact mul_div_cancel₀ _ ha.ne']]
    exact oddsTotalVariation_smul a ha.le _
  have hcongr {U V : Measure Ω} [IsFiniteMeasure U] [IsFiniteMeasure V] (h : U=V) : D.map U=D.map V := by
    subst V
    rfl
  rw [hcongr (hscale (E u).toSignedMeasure (E v).toSignedMeasure),D.smul,
    hscale (E (u.restrict C)).toSignedMeasure (E (v.restrict C)).toSignedMeasure]
  simp only [Measure.coe_nnreal_smul_apply]
  rw [unmarked_fairBinaryVariation_actualReadout hp hD hA hE hu hv hC]

theorem input_odds_variation_measurable_patch
    (u v : Measure X) [IsFiniteMeasure u] [IsFiniteMeasure v]
    {C : Set X} (hC : MeasurableSet C) (a b : ℝ) :
    (a • u.toSignedMeasure-b • v.toSignedMeasure).totalVariation C =
      (a • (u.restrict C).toSignedMeasure-b • (v.restrict C).toSignedMeasure).totalVariation univ := by
  rw [←Measure.restrict_apply_univ,←signedTotalVariation_restrict_exact _ hC,
    VectorMeasure.restrict_sub,VectorMeasure.restrict_smul,VectorMeasure.restrict_smul,
    ←Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure _ _ hC,
    ←Measure.toSignedMeasure_restrict_eq_restrict_toSignedMeasure _ _ hC]
omit [IsFiniteMeasure m] in
theorem marked_nonlinear_base_cut (hp : Measurable p) {q : Ω→B} (hq : Measurable q) {D E}
    (hE : MarkedGlobalNonlinearSpec P T p q m D E)
    {ν : Measure X} (hν : InMeasureSolidHull P p m ν) {C : Set B} (hC : MeasurableSet C) :
    E (ν.restrict (p ⁻¹' C)) = (E ν).restrict (q ⁻¹' C) := by
  have hr := hν.downward hp (Measure.restrict_le_self (s:=p ⁻¹' C))
  letI : IsFiniteMeasure (E ν) := hE.finite ν hν
  letI : IsFiniteMeasure (E (ν.restrict (p ⁻¹' C))) := hE.finite _ hr
  have hMap : (E (ν.restrict (p ⁻¹' C))).map q = ((E ν).restrict (q ⁻¹' C)).map q := by
    rw [hE.base _ hr,←Measure.restrict_map hp hC,←Measure.restrict_map hq hC,hE.base ν hν]
  have hNull : E (ν.restrict (p ⁻¹' C)) (q ⁻¹' C)ᶜ=0 := by
    have hh := congrArg (fun a : Measure B=>a Cᶜ) hMap
    simpa only [Measure.map_apply hq hC.compl,preimage_compl,
      Measure.restrict_apply (hq hC).compl,compl_inter_self,measure_empty] using hh
  have hSupport : (E (ν.restrict (p ⁻¹' C))).restrict (q ⁻¹' C)=E (ν.restrict (p ⁻¹' C)) :=
    Measure.restrict_eq_self_of_ae_mem (by rwa [ae_iff])
  have hle : E (ν.restrict (p ⁻¹' C))≤(E ν).restrict (q ⁻¹' C) := by
    nth_rw 1 [← hSupport]
    exact Measure.restrict_mono_measure (hE.mono hν Measure.restrict_le_self) _
  refine Measure.eq_of_le_of_measure_univ_eq hle ?_
  have hh := congrArg (fun a : Measure B=>a univ) hMap
  simpa only [Measure.map_apply hq MeasurableSet.univ,preimage_univ] using hh

omit [IsFiniteMeasure m] in
theorem marked_odds_variation_measurable_patch (hp : Measurable p) {q : Ω→B} (hq : Measurable q)
    (D : PositiveBandArrow T P) {E}
    (hD : MarkedGlobalPositiveDecoderSpec P T p q D.map)
    (hE : MarkedGlobalNonlinearSpec P T p q m D.map E)
    {u v : Measure X} (hu : InMeasureSolidHull P p m u) (hv : InMeasureSolidHull P p m v)
    {W : Set B} (hW : MeasurableSet W) (a b : ℝ) :
    letI := hE.finite u hu
    letI := hE.finite v hv
    letI := hE.finite (u.restrict (p ⁻¹' W)) (hu.downward hp Measure.restrict_le_self)
    letI := hE.finite (v.restrict (p ⁻¹' W)) (hv.downward hp Measure.restrict_le_self)
    (D.map (a • (E u).toSignedMeasure-b • (E v).toSignedMeasure).totalVariation).map p W =
      (a • (E (u.restrict (p ⁻¹' W))).toSignedMeasure-
        b • (E (v.restrict (p ⁻¹' W))).toSignedMeasure).totalVariation univ := by
  letI := hE.finite u hu
  letI := hE.finite v hv
  letI := hE.finite (u.restrict (p ⁻¹' W)) (hu.downward hp Measure.restrict_le_self)
  letI := hE.finite (v.restrict (p ⁻¹' W)) (hv.downward hp Measure.restrict_le_self)
  let a' : signedGeneratedBand T := ⟨(E u).toSignedMeasure,
    signed_toSignedMeasure_mem T (E u) (hE.mem u hu)⟩
  let b' : signedGeneratedBand T := ⟨(E v).toSignedMeasure,
    signed_toSignedMeasure_mem T (E v) (hE.mem v hv)⟩
  have hAC : CountablyGeneratedAC T (a • (E u).toSignedMeasure-b • (E v).toSignedMeasure).totalVariation :=
    (signedGeneratedBand_mem_iff T _).mp (a • a'-b • b').property
  rw [hD.base _ hAC,Measure.map_apply hq hW]
  rw [input_odds_variation_measurable_patch (E u) (E v) (hq hW)]
  rw [finite_signed_conversion_congr (marked_nonlinear_base_cut hp hq hE hu hW),
      finite_signed_conversion_congr (marked_nonlinear_base_cut hp hq hE hv hW)]

#print axioms marked_odds_variation_measurable_patch

#print axioms unmarked_odds_variation_measurable_patch
def OddsPairGainLocal (G : ℝ→Y→Y→Measure B) : Prop :=
  ∀ (t : ℝ) (i j i' j' : Y) (W : Set B), MeasurableSet W →
    (P i).restrict (p ⁻¹' W) = (P i').restrict (p ⁻¹' W) →
    (P j).restrict (p ⁻¹' W) = (P j').restrict (p ⁻¹' W) → G t i j W=G t i' j' W

noncomputable def physicalOddsFamilyGain (D : PositiveBandArrow T P) (t : ℝ) (i j : Y) : Measure B :=
  physicalOddsGainLaw D p
    ⟨(T i).toSignedMeasure,signed_toSignedMeasure_mem T (T i) (CountablyGeneratedAC.generator T i)⟩
    ⟨(T j).toSignedMeasure,signed_toSignedMeasure_mem T (T j) (CountablyGeneratedAC.generator T j)⟩ t

theorem physicalOddsFamilyGain_real_on_patch (hp : Measurable p)
    (D : PositiveBandArrow T P) (hRow : ∀ i,D.map (T i)=P i)
    (i j : Y) (t : ℝ) {W : Set B} (hW : MeasurableSet W) :
    let a := oddsPrior t
    (physicalOddsFamilyGain (p:=p) D t i j).real W =
      (((D.map (a • (T i).toSignedMeasure-(1-a) • (T j).toSignedMeasure).totalVariation).map p).real W-
        (a • ((P i).restrict (p ⁻¹' W)).toSignedMeasure-
          (1-a) • ((P j).restrict (p ⁻¹' W)).toSignedMeasure).totalVariation.real univ)/2 := by
  let a := oddsPrior t
  let x : signedGeneratedBand T :=
    ⟨(T i).toSignedMeasure,signed_toSignedMeasure_mem T (T i) (CountablyGeneratedAC.generator T i)⟩
  let y : signedGeneratedBand T :=
    ⟨(T j).toSignedMeasure,signed_toSignedMeasure_mem T (T j) (CountablyGeneratedAC.generator T j)⟩
  let z := oddsSignedPair x y a
  let μ := baseOddsVariation D p z
  let ν := baseOddsVariation (oddsBandIdentity P) p (D.toSignedLinear z)
  have hm : ν≤μ := Measure.map_mono (D.signedVal_totalVariation_order z) hp
  haveI : IsFiniteMeasure ν := baseOddsVariation_finite _ _ _
  haveI : IsFiniteMeasure μ := baseOddsVariation_finite _ _ _
  change ((1/2:ℝ≥0) • (μ-ν)).real W=_
  rw [finite_real_scalar,measureReal_def,Measure.sub_apply hW hm,
    ENNReal.toReal_sub_of_le (hm _) (measure_ne_top _ _)]
  have hz : z.val=a • (T i).toSignedMeasure-(1-a) • (T j).toSignedMeasure := by
    unfold z
    rw [oddsSignedPair_convex_diff]
    rfl
  have hu := CountablyGeneratedAC.generator T i
  have hv := CountablyGeneratedAC.generator T j
  haveI := D.finite (T i) hu
  haveI := D.finite (T j) hv
  have hν : ν W=(a • ((P i).restrict (p ⁻¹' W)).toSignedMeasure-
          (1-a) • ((P j).restrict (p ⁻¹' W)).toSignedMeasure).totalVariation univ := by
    change ((D.signedVal z).totalVariation.map p) W=_
    rw [Measure.map_apply hp hW,oddsBandPhysicalSignedPair_readout D (T i) (T j) hu hv,
      finite_signed_conversion_congr (hRow i),finite_signed_conversion_congr (hRow j),
      input_odds_variation_measurable_patch (P i) (P j) (hp hW)]
  change (1/2:ℝ)*(((D.map z.val.totalVariation).map p W).toReal-(ν W).toReal)=_
  rw [hν,hz]
  simp only [measureReal_def]
  ring

theorem physicalOddsFamilyGain_locally_readable (hp : Measurable p)
    (D : PositiveBandArrow T P) (hRow : ∀ i,D.map (T i)=P i)
    (E : Measure X→Measure Ω)
    (hRead : ∀ i j t (W : Set B),MeasurableSet W →
      let a := oddsPrior t
      ∃ (_ : IsFiniteMeasure (E ((P i).restrict (p ⁻¹' W))))
        (_ : IsFiniteMeasure (E ((P j).restrict (p ⁻¹' W)))),
        ((D.map (a • (T i).toSignedMeasure-(1-a) • (T j).toSignedMeasure).totalVariation).map p W)=
          (a • (E ((P i).restrict (p ⁻¹' W))).toSignedMeasure-
            (1-a) • (E ((P j).restrict (p ⁻¹' W))).toSignedMeasure).totalVariation univ) :
    OddsPairGainLocal (P:=P) (p:=p) (physicalOddsFamilyGain (p:=p) D) := by
  intro t i j i' j' W hW hi hj
  let a := oddsPrior t
  haveI (i : Y) (j : Y) : IsFiniteMeasure (physicalOddsFamilyGain (p:=p) D t i j) := by
    let x : signedGeneratedBand T :=
      ⟨(T i).toSignedMeasure,signed_toSignedMeasure_mem T (T i) (CountablyGeneratedAC.generator T i)⟩
    let y : signedGeneratedBand T :=
      ⟨(T j).toSignedMeasure,signed_toSignedMeasure_mem T (T j) (CountablyGeneratedAC.generator T j)⟩
    let z := oddsSignedPair x y a
    letI := baseOddsVariation_finite D p z
    change IsFiniteMeasure ((1/2:ℝ≥0) • (baseOddsVariation D p z-
        baseOddsVariation (oddsBandIdentity P) p (D.toSignedLinear z)))
    infer_instance
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
  change (physicalOddsFamilyGain (p:=p) D t i j).real W=
    (physicalOddsFamilyGain (p:=p) D t i' j').real W
  rw [physicalOddsFamilyGain_real_on_patch hp D hRow i j t hW,
    physicalOddsFamilyGain_real_on_patch hp D hRow i' j' t hW]
  obtain ⟨hf,hg,H⟩ := hRead i j t W hW
  obtain ⟨hf',hg',H'⟩ := hRead i' j' t W hW
  have hE₁ := finite_signed_conversion_congr (congrArg E hi)
  have hE₂ := finite_signed_conversion_congr (congrArg E hj)
  simp only [measureReal_def]
  rw [H,H',hE₁,hE₂,
    finite_signed_conversion_congr hi,finite_signed_conversion_congr hj]

#print axioms physicalOddsFamilyGain_locally_readable

theorem oddsPrior_strictly_positive (t : ℝ) : 0<oddsPrior t :=
  div_pos (Real.exp_pos _) (by positivity)

theorem unmarked_actualOddsFamily_locality (hp : Measurable p) (hP : ∀ i,(P i).map p=m)
    {D : PositiveBandArrow T P} {A : PartialRowRepresentation P T p} {E}
    (hD : OriginalEventDecoderSpec (measurablePullbackBase hp) P T D.map)
    (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    (hE : NonlinearMeasureSolidExtensionSpec P p hp m T D.map D.toSignedLinear E) :
    OddsPairGainLocal (P:=P) (p:=p) (physicalOddsFamilyGain (p:=p) D) := by
  apply physicalOddsFamilyGain_locally_readable hp D hD.recover E
  intro i j t W hW
  let h (i : Y) : InMeasureSolidHull P p m (P i) :=
    ⟨CountablyGeneratedAC.generator _ _,(hP i).le⟩
  let hr (i : Y) : InMeasureSolidHull P p m ((P i).restrict (p ⁻¹' W)) :=
    (h i).downward hp Measure.restrict_le_self
  letI (k : Y) : IsFiniteMeasure (E (P k)) := hE.finite _ (h k)
  letI (k : Y) : IsFiniteMeasure (E ((P k).restrict (p ⁻¹' W))) := hE.finite _ (hr k)
  refine ⟨inferInstance,inferInstance,?_⟩
  have hObs (k : Y) : (E (P k)).toSignedMeasure=(T k).toSignedMeasure :=
    finite_signed_conversion_congr (hE.row k)
  rw [Measure.map_apply hp hW,←hObs i,←hObs j]
  exact unmarked_odds_variation_measurable_patch hp hD hA hE (h i) (h j) (hp hW)
    (oddsPrior_strictly_positive t) _
omit [IsFiniteMeasure m] in
theorem marked_actualOddsFamily_locality (hp : Measurable p) {q : Ω→B} (hq : Measurable q)
    (hP : ∀ i,(P i).map p=m) {D : PositiveBandArrow T P} {E}
    (hD : MarkedGlobalPositiveDecoderSpec P T p q D.map)
    (hE : MarkedGlobalNonlinearSpec P T p q m D.map E) :
    OddsPairGainLocal (P:=P) (p:=p) (physicalOddsFamilyGain (p:=p) D) := by
  apply physicalOddsFamilyGain_locally_readable hp D hD.row E
  intro i j t W hW
  let h (i : Y) : InMeasureSolidHull P p m (P i) :=
    ⟨CountablyGeneratedAC.generator _ _,(hP i).le⟩
  let hr (i : Y) : InMeasureSolidHull P p m ((P i).restrict (p ⁻¹' W)) :=
    (h i).downward hp Measure.restrict_le_self
  letI (k : Y) : IsFiniteMeasure (E (P k)) := hE.finite _ (h k)
  letI (k : Y) : IsFiniteMeasure (E ((P k).restrict (p ⁻¹' W))) := hE.finite _ (hr k)
  refine ⟨inferInstance,inferInstance,?_⟩
  have hObs (k : Y) : (E (P k)).toSignedMeasure=(T k).toSignedMeasure :=
    finite_signed_conversion_congr (hE.row k)
  rw [←hObs i,←hObs j]
  exact marked_odds_variation_measurable_patch hp hq D hD hE (h i) (h j) hW _ _

#print axioms unmarked_actualOddsFamily_locality
#print axioms marked_actualOddsFamily_locality

end ActualOddsProjection

theorem finite_uniform_measurable_band_rational_readout {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : ℚ→Measure X)
    (hν : ∀ r,ν r≤μ) (L : ℝ≥0)
    (hLip : ∀ (r s : ℚ) (W : Set X), MeasurableSet W →
      abs ((ν r).real W-(ν s).real W)≤(L:ℝ)*abs ((r:ℝ)-(s:ℝ))*μ.real W) :
    ∃ G : ℚ→X→ℝ, (∀ r,Measurable (G r)) ∧ (∀ r x,G r x∈Icc (0:ℝ) 1) ∧
      (∀ (r : ℚ) (W : Set X),MeasurableSet W → (∫ x in W,G r x ∂μ)=(ν r).real W) ∧
      ∀ᵐ x ∂μ,∀ r s,abs (G r x-G s x)≤(L:ℝ)*abs ((r:ℝ)-(s:ℝ)) := by
  letI (r : ℚ) : IsFiniteMeasure (ν r) := isFiniteMeasure_of_le _ (hν r)
  let G (r : ℚ) (x : X) := min 1 ((ν r).rnDeriv μ x).toReal
  have hg (r : ℚ) : Measurable (G r) := measurable_const.min
    (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _))
  have h01 (r : ℚ) (x : X) : G r x∈Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one ENNReal.toReal_nonneg,min_le_left _ _⟩
  have hI (r : ℚ) : Integrable (G r) μ := (integrable_const (1:ℝ)).mono' (hg r).aestronglyMeasurable
    (ae_of_all μ fun x=>by rw [Real.norm_of_nonneg (h01 r x).1]; exact (h01 r x).2)
  have hEq (r : ℚ) (W : Set X) (hW : MeasurableSet W) : (∫ x in W,G r x ∂μ)=(ν r).real W := by
    have hA : G r=ᵐ[μ] fun x=>((ν r).rnDeriv μ x).toReal := by
      filter_upwards [Measure.rnDeriv_le_one_of_le (hν r)] with x hx
      exact min_eq_right (by simpa only [ENNReal.toReal_one] using
        (ENNReal.toReal_mono ENNReal.one_ne_top hx))
    exact (integral_congr_ae (ae_restrict_le hA)).trans
      (Measure.setIntegral_toReal_rnDeriv' (Measure.absolutelyContinuous_of_le (hν r)) hW)
  have hAE (r s : ℚ) : G r ≤ᵐ[μ] fun x=>G s x+(L:ℝ)*abs ((r:ℝ)-(s:ℝ)) := by
    apply ae_le_of_forall_setIntegral_le (hI r) ((hI s).add (integrable_const _))
    intro W hW _
    change (∫ x in W,G r x ∂μ)≤ ∫ x in W,G s x+(L:ℝ)*abs ((r:ℝ)-(s:ℝ)) ∂μ
    rw [hEq r W hW,integral_add (hI s).integrableOn (integrable_const _),
      hEq s W hW,integral_const,smul_eq_mul]
    have hW' : (μ.restrict W).real univ=μ.real W := by simp only [measureReal_def,Measure.restrict_apply_univ]
    rw [hW',mul_comm (μ.real W)]
    have hh := (sub_le_iff_le_add).1 (abs_le.mp (hLip r s W hW)).2
    simpa only [add_comm] using hh
  refine ⟨G,hg,h01,hEq,?_⟩
  have hA : ∀ᵐ x ∂μ,∀ r s : ℚ,G r x≤G s x+(L:ℝ)*abs ((r:ℝ)-(s:ℝ)) :=
    ae_all_iff.2 fun r=>ae_all_iff.2 fun s=>hAE r s
  filter_upwards [hA] with x hx
  intro r s
  have h := hx s r
  rw [abs_sub_comm] at h
  exact abs_le.mpr ⟨by linarith,by linarith [hx r s]⟩

#print axioms finite_uniform_measurable_band_rational_readout
theorem odds_real_lipschitz_add_bound (u v a b c : ℝ)
    (hu : u≤v+a) (ha : a≤b+c) : u-b≤v+c := by linarith

theorem odds_real_two_sided_bound (x y d : ℝ) (hxy : x≤y+d) (hyx : y≤x+d) :
    abs (x-y)≤d :=
  abs_le.mpr ⟨by linarith,by linarith⟩

theorem measurable_rational_profiles_extend_jointly {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G : ℚ→X→ℝ) (L : ℝ≥0)
    (hg : ∀ q,Measurable (G q)) (hG : ∀ q x,G q x∈Icc (0:ℝ) 1)
    (hLip : ∀ᵐ x ∂μ,∀ r s,abs (G r x-G s x)≤(L:ℝ)*abs ((r:ℝ)-(s:ℝ))) :
    ∃ F : X×ℝ→ℝ,Measurable F ∧ (∀ x,F x∈Icc (0:ℝ) 1) ∧
      (∀ x,LipschitzWith L (fun t=>F (x,t))) ∧
      (∀ᵐ x ∂μ,∀ q : ℚ,F (x,q)=G q x) := by
  classical
  let A : Set X := {x | ∀ r s,abs (G r x-G s x)≤(L:ℝ)*abs ((r:ℝ)-(s:ℝ))}
  have hA : MeasurableSet A := by
    have he : A=⋂ r : ℚ,⋂ s : ℚ,{x | abs (G r x-G s x)≤(L:ℝ)*abs ((r:ℝ)-(s:ℝ))} := by
      ext x
      simp [A]
    rw [he]
    exact MeasurableSet.iInter fun r=>MeasurableSet.iInter fun s=>
      measurableSet_le (continuous_abs.measurable.comp ((hg r).sub (hg s))) measurable_const
  let g (q : ℚ) (z : X×ℝ) := G q z.1+(L:ℝ)*abs (z.2-q)
  let f (z : X×ℝ) := ⨅ q,g q z
  let F (z : X×ℝ) := if z.1∈A then min 1 (f z) else 0
  have h0 (q : ℚ) (z : X×ℝ) : 0≤g q z :=
    add_nonneg (hG q z.1).1 (mul_nonneg L.property (abs_nonneg _))
  have hB (z : X×ℝ) : BddBelow (range fun q=>g q z) :=
    ⟨0,fun x ⟨q,hq⟩=>by rw [←hq]; exact h0 q z⟩
  have h1 (z : X×ℝ) : 0≤f z := le_ciInf fun q=>h0 q z
  have h2 (z : X×ℝ) (q : ℚ) : f z≤g q z := ciInf_le (hB z) q
  have hFm : Measurable F := by
    have hgm (q : ℚ) : Measurable (g q) := ((hg q).comp measurable_fst).add
      (measurable_const.mul (continuous_abs.measurable.comp (measurable_snd.sub measurable_const)))
    exact Measurable.ite (measurable_fst hA) (measurable_const.min (Measurable.iInf hgm)) measurable_const
  refine ⟨F,hFm,?_,?_,?_⟩
  · intro z
    unfold F
    split
    · exact ⟨le_min zero_le_one (h1 z),min_le_left _ _⟩
    · exact ⟨le_rfl,zero_le_one⟩
  · intro x
    by_cases hx : x∈A
    · apply LipschitzWith.of_dist_le_mul
      intro t s
      rw [Real.dist_eq,Real.dist_eq]
      simp only [F,hx,ite_true]
      have hd (t s : ℝ) : f (x,t)≤f (x,s)+(L:ℝ)*abs (t-s) := by
        apply sub_le_iff_le_add.mp
        apply le_ciInf
        intro q
        have ha := h2 (x,t) q
        have ht : abs (t-q)≤abs (t-s)+abs (s-q) := by
          rw [show t-(q:ℝ)=(t-s)+(s-q) by ring]
          exact abs_add_le _ _
        have hm := mul_le_mul_of_nonneg_left ht L.property
        simp only [g] at ha ⊢
        rw [mul_add] at hm
        exact odds_real_lipschitz_add_bound _ _ _ _ _ ha hm
      have hmin (u v d : ℝ) (hd' : 0≤d) (h : u≤v+d) : min 1 u≤min 1 v+d := by
        rw [←min_add_add_right]
        exact min_le_min (by linarith) h
      have hu := hmin _ _ _ (mul_nonneg L.property (abs_nonneg (t-s))) (hd t s)
      have hv := hmin _ _ _ (mul_nonneg L.property (abs_nonneg (s-t))) (hd s t)
      rw [abs_sub_comm] at hv
      change abs (min 1 (f (x,t))-min 1 (f (x,s)))≤(L:ℝ)*abs (t-s)
      exact odds_real_two_sided_bound _ _ _ hu hv
    · have hf0 : (fun t : ℝ=>F (x,t))=fun _=>0 := by funext t; simp [F,hx]
      rw [hf0]
      apply LipschitzWith.of_dist_le_mul
      intro t s
      rw [dist_self,Real.dist_eq]
      positivity
  · filter_upwards [hLip] with x hx
    intro q
    have hx' : x∈A := hx
    have he : f (x,q)=G q x := by
      apply le_antisymm
      · simpa [g] using h2 (x,q) q
      · apply le_ciInf
        intro r
        have ha := (abs_le.mp (hx q r)).2
        change G q x≤G r x+(L:ℝ)*abs ((q:ℝ)-(r:ℝ))
        linarith
    simp only [F,hx',ite_true,he,min_eq_right (hG q x).2]

theorem uniform_band_real_parameter_joint_density {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : ℝ→Measure X)
    (hν : ∀ t,ν t≤μ) (L : ℝ≥0)
    (hLip : ∀ (t s : ℝ) (W : Set X),MeasurableSet W →
      abs ((ν t).real W-(ν s).real W)≤(L:ℝ)*abs (t-s)*μ.real W) :
    ∃ F : X×ℝ→ℝ,Measurable F ∧ (∀ x,F x∈Icc (0:ℝ) 1) ∧
      (∀ x,LipschitzWith L (fun t=>F (x,t))) ∧
      ∀ t (W : Set X),MeasurableSet W → (∫ x in W,F (x,t) ∂μ)=(ν t).real W := by
  obtain ⟨G,hG,h01,hE,hL⟩ := finite_uniform_measurable_band_rational_readout μ
    (fun q : ℚ=>ν q) (fun q=>hν q) L (fun r s=>hLip r s)
  obtain ⟨F,hF,hFin,hFL,hFQ⟩ := measurable_rational_profiles_extend_jointly μ G L hG h01 hL
  refine ⟨F,hF,hFin,hFL,?_⟩
  intro t W hW
  let f (t : ℝ) := ∫ x in W,F (x,t) ∂μ
  let k (t : ℝ) := (ν t).real W
  let C : ℝ≥0 := ⟨(L:ℝ)*μ.real W, mul_nonneg L.property measureReal_nonneg⟩
  have hf (t : ℝ) : Integrable (fun x=>F (x,t)) (μ.restrict W) :=
    (integrable_const (1:ℝ)).mono' (hF.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun x=>by rw [Real.norm_of_nonneg (hFin _).1]; exact (hFin _).2)
  have hfL : LipschitzWith C f := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq,Real.dist_eq]
    unfold f
    rw [←integral_sub (hf s) (hf t),←Real.norm_eq_abs]
    have he : ∀ᵐ x ∂(μ.restrict W), ‖F (x,s)-F (x,t)‖≤(L:ℝ)*abs (s-t) := by
      apply ae_of_all
      intro x
      rw [Real.norm_eq_abs]
      have h := (hFL x).dist_le_mul s t
      simpa only [Real.dist_eq] using h
    exact (norm_integral_le_of_norm_le_const he).trans_eq (by
      rw [measureReal_def,Measure.restrict_apply_univ]
      change _= (L:ℝ)*μ.real W*abs (s-t)
      simp only [measureReal_def]
      ring)
  have hkL : LipschitzWith C k := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq,Real.dist_eq]
    exact (hLip s t W hW).trans_eq (by change _=(L:ℝ)*μ.real W*abs (s-t); ring)
  have he : f ∘ ((↑) : ℚ→ℝ)=k ∘ ((↑) : ℚ→ℝ) := by
    funext q
    change (∫ x in W,F (x,q) ∂μ)=(ν q).real W
    exact (integral_congr_ae (ae_restrict_le (hFQ.mono fun x h=>h q))).trans (hE q W hW)
  exact congrFun (Rat.denseRange_cast.equalizer hfL.continuous hkL.continuous he) t

#print axioms uniform_band_real_parameter_joint_density

theorem bounded_uniform_lipschitz_iSup {I : Type*} [Nonempty I]
    (F : I→ℝ→ℝ) (L : ℝ≥0)
    (hf : ∀ i t,F i t∈Icc (0:ℝ) 1) (hL : ∀ i,LipschitzWith L (F i)) :
    LipschitzWith L (fun t=> ⨆ i,F i t) ∧
      (∀ t,(⨆ i,F i t)∈Icc (0:ℝ) 1) := by
  have hb (t : ℝ) : BddAbove (range fun i=>F i t) :=
    ⟨1,fun _ ⟨i,hi⟩=> hi ▸ (hf i t).2⟩
  have hi (i : I) (t : ℝ) : F i t≤⨆ j,F j t := le_ciSup (hb t) i
  have hh (t s : ℝ) : (⨆ i,F i t)≤(⨆ i,F i s)+(L:ℝ)*abs (t-s) := by
    apply ciSup_le
    intro i
    have h : abs (F i t-F i s)≤(L:ℝ)*abs (t-s) := by
      simpa only [Real.dist_eq] using (hL i).dist_le_mul t s
    have he := (sub_le_iff_le_add).1 (abs_le.mp h).2
    exact he.trans (by rw [add_comm]; exact add_le_add (hi i s) le_rfl)
  refine ⟨?_,fun t=>⟨(hf (Classical.choice ‹Nonempty I›) t).1.trans (hi _ _),
    ciSup_le fun i=>(hf i t).2⟩⟩
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [Real.dist_eq,Real.dist_eq]
  have H := hh s t
  rw [abs_sub_comm] at H
  exact odds_real_two_sided_bound _ _ _ (hh t s) H

theorem measurable_rational_probe_bank_controls_all_real_parameters
    {I X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : I→X×ℝ→ℝ) (L : ℝ≥0)
    (hFm : ∀ i,Measurable (F i)) (hF : ∀ i z,F i z∈Icc (0:ℝ) 1)
    (hL : ∀ i x,LipschitzWith L (fun t=> F i (x,t)))
    (hq : ∀ q : ℚ,∃ r : ℕ→I,∀ i,∀ᵐ x ∂μ,F i (x,q)≤⨆ n,F (r n) (x,q)) :
    ∃ r : ℚ×ℕ→I, ∃ G : X×ℝ→ℝ, Measurable G ∧ (∀ z,G z∈Icc (0:ℝ) 1) ∧
      (∀ x,LipschitzWith L (fun t=>G (x,t))) ∧
      (∀ z,G z=⨆ j,F (r j) z) ∧
      ∀ i,∀ᵐ x ∂μ,∀ t,F i (x,t)≤G (x,t) := by
  classical
  choose r hr using hq
  let a (j : ℚ×ℕ) := r j.1 j.2
  let G (z : X×ℝ) := ⨆ j : ℚ×ℕ,F (a j) z
  have hG (x : X) : LipschitzWith L (fun t=>G (x,t)) ∧
      ∀ t,G (x,t)∈Icc (0:ℝ) 1 :=
    bounded_uniform_lipschitz_iSup (fun j t=>F (a j) (x,t)) L
      (fun j t=>hF (a j) (x,t)) (fun j=>hL (a j) x)
  refine ⟨a,G,Measurable.iSup (fun j=>hFm (a j)),fun z=>(hG z.1).2 z.2,
    fun x=>(hG x).1,fun _=>rfl,?_⟩
  intro i
  have hr' : ∀ᵐ x ∂μ,∀ q : ℚ,F i (x,q)≤⨆ n,F (r q n) (x,q) :=
    ae_all_iff.2 (fun q=>hr q i)
  filter_upwards [hr'] with x hx
  intro t
  refine Rat.denseRange_cast.induction_on t
    (isClosed_le (hL i x).continuous (hG x).1.continuous) ?_
  intro q
  have hbf : BddAbove (range fun j : ℚ×ℕ=>F (a j) (x,q)) :=
    ⟨1,fun _ ⟨j,he⟩=>he ▸ (hF (a j) (x,q)).2⟩
  apply (hx q).trans
  apply ciSup_le
  intro n
  exact le_ciSup hbf (q,n)

#print axioms measurable_rational_probe_bank_controls_all_real_parameters


noncomputable def clippedUnitDensity {X : Type*} [MeasurableSpace X]
    (m a : Measure X) (x : X) : ℝ := (min (a.rnDeriv m x) 1).toReal

theorem clippedUnitDensity_bounds {X : Type*} [MeasurableSpace X] (m a : Measure X) (x : X) :
    clippedUnitDensity m a x∈Icc (0:ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top (min_le_right _ _))⟩

theorem clippedUnitDensity_measurable {X : Type*} [MeasurableSpace X] (m a : Measure X) :
    Measurable (clippedUnitDensity m a) :=
  ((Measure.measurable_rnDeriv _ _).min measurable_const).ennreal_toReal

theorem clippedUnitDensity_rep {X : Type*} [MeasurableSpace X] (m a : Measure X)
    [IsFiniteMeasure m] (h : a≤m) :
    m.withDensity (fun x=>ENNReal.ofReal (clippedUnitDensity m a x))=a := by
  let _ : IsFiniteMeasure a := isFiniteMeasure_of_le _ h
  have ha : a≪m := Measure.absolutelyContinuous_of_le h
  refine (withDensity_congr_ae (μ:=m) ?_).trans (Measure.withDensity_rnDeriv_eq a m ha)
  filter_upwards [Measure.rnDeriv_le_one_of_le h] with x hx
  change a.rnDeriv m x ≤ 1 at hx
  simp [clippedUnitDensity,min_eq_left hx,ENNReal.ofReal_toReal (ne_of_lt (hx.trans_lt ENNReal.one_lt_top))]

theorem threshold_real_bounded_integrable {S : Type*} [MeasurableSpace S]
    (m : Measure S) [IsFiniteMeasure m] {f : S→ℝ} (hf : Measurable f)
    (hBound : ∀ s,f s∈Icc (0:ℝ) 1) : Integrable f m := by
  apply Integrable.of_bound hf.aestronglyMeasurable 1
  exact ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hBound x).1]; exact (hBound x).2

theorem threshold_real_weight_mass {S : Type*} [MeasurableSpace S] (m : Measure S) [IsFiniteMeasure m]
    {f : S→ℝ} (hf : Measurable f) (hBound : ∀ s,f s∈Icc (0:ℝ) 1) :
    ((m.withDensity (fun x=>ENNReal.ofReal (f x))) univ).toReal=∫ x,f x ∂m := by
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x=>(hBound x).1) hf.aestronglyMeasurable]

section CountableFairProbeSelection
variable {S B Y : Type*} [MeasurableSpace S] [MeasurableSpace B]
variable {P : Y→Measure S} [∀ y,IsFiniteMeasure (P y)]
variable {p : S→B} {μ : Measure B} [IsFiniteMeasure μ]
set_option linter.style.haveILetI false

def fairProbePatch (j : B→ℕ) (i : ℕ) : Set B := j ⁻¹' {i}

lemma fairProbePatch_measurable {j : B→ℕ} (hj : Measurable j) (i : ℕ) :
    MeasurableSet (fairProbePatch j i) := hj (measurableSet_singleton i)

omit [MeasurableSpace B] in
lemma fairProbePatch_disjoint (j : B→ℕ) :
    Pairwise (Disjoint on fairProbePatch j) := by
  intro i k hik
  exact Set.disjoint_left.mpr (fun x hi hk=>hik (hi.symm.trans hk))

omit [MeasurableSpace B] in
lemma fairProbePatch_iUnion (j : B→ℕ) :
    (⋃ i,fairProbePatch j i)=univ := by
  ext x
  simp only [mem_iUnion,mem_univ,iff_true]
  exact ⟨j x,rfl⟩

noncomputable def fairProbePastings (P : Y→Measure S) (p : S→B) (r : ℕ→Y) (j : B→ℕ) : Measure S :=
  Measure.sum (fun i=>(P (r i)).restrict (p ⁻¹' fairProbePatch j i))

omit [∀ (y : Y), IsFiniteMeasure (P y)] [IsFiniteMeasure μ] in
theorem fairProbePastings_map (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (r : ℕ→Y) (j : B→ℕ) (hj : Measurable j) :
    (fairProbePastings P p r j).map p=μ := by
  ext W hW
  rw [Measure.map_apply hp hW,fairProbePastings,Measure.sum_apply _ (hp hW)]
  have he (i : ℕ) : (P (r i)).restrict (p ⁻¹' fairProbePatch j i) (p ⁻¹' W) =
      μ (W∩fairProbePatch j i) := by
    rw [Measure.restrict_apply (hp hW),←preimage_inter,
      ←Measure.map_apply hp (hW.inter (fairProbePatch_measurable hj i)),hP]
  simp_rw [he]
  have hd : Pairwise (Disjoint on fun i=>W∩fairProbePatch j i) :=
    fun i k hik=>(fairProbePatch_disjoint j hik).mono inter_subset_right inter_subset_right
  rw [←measure_iUnion hd (fun i=>hW.inter (fairProbePatch_measurable hj i)),
    ←inter_iUnion,fairProbePatch_iUnion,inter_univ]

omit [∀ (y : Y), IsFiniteMeasure (P y)] [IsFiniteMeasure μ] in
theorem fairProbePastings_cut (hp : Measurable p)
    (r : ℕ→Y) (j : B→ℕ) (hj : Measurable j) (i : ℕ) :
    (fairProbePastings P p r j).restrict (p ⁻¹' fairProbePatch j i) =
      (P (r i)).restrict (p ⁻¹' fairProbePatch j i) := by
  let W := fun k=>p ⁻¹' fairProbePatch j k
  have hW (k : ℕ) : MeasurableSet (W k) := hp (fairProbePatch_measurable hj k)
  change (Measure.sum (fun k=>(P (r k)).restrict (W k))).restrict (W i) = _
  rw [Measure.restrict_sum _ (hW i)]
  have hi : ((P (r i)).restrict (W i)).restrict (W i)=(P (r i)).restrict (W i) := by
    rw [Measure.restrict_restrict (hW i),inter_self]
  have hZero (k : ℕ) (hk : k≠i) : ((P (r k)).restrict (W k)).restrict (W i)=0 := by
    have hd : Disjoint (W i) (W k) := (fairProbePatch_disjoint j hk.symm).preimage p
    rw [Measure.restrict_restrict (hW i),hd.inter_eq,Measure.restrict_empty]
  ext A hA
  rw [Measure.sum_apply _ hA,tsum_eq_single i]
  · rw [hi]
  · intro k hk
    rw [hZero k hk]
    rfl

omit [∀ (y : Y), IsFiniteMeasure (P y)] in
theorem exists_actual_fairProbePasting (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ) (r : ℕ→Y) (j : B→ℕ) (hj : Measurable j) :
    ∃ y, ∀ i,(P y).restrict (p ⁻¹' fairProbePatch j i) =
      (P (r i)).restrict (p ⁻¹' fairProbePatch j i) := by
  have h := fairProbePastings_map hp hP r j hj
  letI : IsFiniteMeasure (fairProbePastings P p r j) := measure_solidHull_finite hp h.le
  have hG : CountablyGeneratedAC P (fairProbePastings P p r j) :=
    CountablyGeneratedAC.sum fun i=>(CountablyGeneratedAC.generator P (r i)).mono Measure.restrict_le_self
  obtain ⟨y,hy⟩ := hFull _ hG h
  exact ⟨y,fun i=>hy ▸ fairProbePastings_cut hp r j hj i⟩

/-- The quantifiers permit only one pair per selector. In an application
one pastes its two actual states first, before doing any prior integral. -/
theorem countableFairProbeSup_integral_le (μ : Measure B) [IsFiniteMeasure μ]
    (g : ℕ→B→ℝ) (hg : ∀ i,Measurable (g i)) (hG : ∀ i x,g i x∈Icc (0:ℝ) 1)
    (ε : ℝ)
    (hBudget : ∀ (j : B→ℕ), Measurable j→(∫ x,g (j x) x ∂μ)≤ε) :
    (∫ x,⨆ i,g i x ∂μ)≤ε := by
  let e : B→ℝ := fun x=>⨆ i,g i x
  have he : Measurable e := Measurable.iSup hg
  have hB (x : B) : BddAbove (range fun i=>g i x) := ⟨1,by
    rintro _ ⟨i,rfl⟩
    exact (hG i x).2⟩
  have hE (x : B) : e x∈Icc (0:ℝ) 1 :=
    ⟨(hG 0 x).1.trans (le_ciSup (hB x) 0),ciSup_le fun i=>(hG i x).2⟩
  have hiE : Integrable e μ := threshold_real_bounded_integrable _ he hE
  by_contra hn
  let t := ((∫ x,e x ∂μ)-ε)/(2*(1+(μ univ).toReal))
  have ht : 0<t := by
    apply div_pos (sub_pos.mpr (lt_of_not_ge hn))
    positivity
  obtain ⟨j,hj,hJ⟩ := measurable_first_nat (E:=fun x i=>e x-t<g i x)
    (fun i=>measurableSet_lt (he.sub measurable_const) (hg i))
  have hs (x : B) : e x≤g (j x) x+t := by
    have hx : e x-t<e x := sub_lt_self _ ht
    have hp : ∃ i,e x-t<g i x := (lt_ciSup_iff (hB x)).mp hx
    linarith [hJ x hp]
  have hm : Measurable (fun x=>g (j x) x) := by
    have hP : Measurable (fun z : ℕ×B=>g z.1 z.2) :=
      measurable_from_prod_countable_right (fun i=>hg i)
    exact hP.comp (hj.prodMk measurable_id)
  have hi : Integrable (fun x=>g (j x) x) μ :=
    threshold_real_bounded_integrable _ hm fun x=>hG (j x) x
  have hh := integral_mono hiE (hi.add (integrable_const t)) hs
  change (∫ x,e x ∂μ) ≤ ∫ x,g (j x) x+t ∂μ at hh
  rw [integral_add hi (integrable_const t),integral_const,smul_eq_mul,measureReal_def] at hh
  have hNum : t*(2*(1+(μ univ).toReal))=(∫ x,e x ∂μ)-ε := by
    dsimp [t]
    exact div_mul_cancel₀ _ (by positivity)
  have hnneg : 0≤t*(μ univ).toReal := mul_nonneg ht.le ENNReal.toReal_nonneg
  have hb := hBudget j hj
  nlinarith

#print axioms exists_actual_fairProbePasting
#print axioms countableFairProbeSup_integral_le
end CountableFairProbeSelection

section FairProbeActualBudget
variable {S B Y : Type*} [MeasurableSpace S] [MeasurableSpace B]
variable {P : Y→Measure S} [∀ y,IsFiniteMeasure (P y)]
variable {p : S→B} {μ : Measure B} [IsFiniteMeasure μ]

/-- Locality of an actual finite gain measure, tested on all original
measurable patches, not only a chosen collection of probe sections. -/
def FairGainLocal (P : Y→Measure S) (p : S→B) (G : Y→Y→Measure B) : Prop :=
  ∀ (i j i' j' : Y) (W : Set B), MeasurableSet W →
    (P i).restrict (p ⁻¹' W) = (P i').restrict (p ⁻¹' W) →
    (P j).restrict (p ⁻¹' W) = (P j').restrict (p ⁻¹' W) → G i j W=G i' j' W

omit [∀ (y : Y), IsFiniteMeasure (P y)] in
theorem actualFairProbeGain_onePair (hp : Measurable p)
    (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (G : Y→Y→Measure B) (hG : ∀ i j,G i j≤μ) (hLoc : FairGainLocal P p G)
    (r s : ℕ→Y) (j : B→ℕ) (hj : Measurable j) :
    ∃ y z,(∫ x,clippedUnitDensity μ (G (r (j x)) (s (j x))) x ∂μ)=(G y z univ).toReal := by
  obtain ⟨y,hy⟩ := exists_actual_fairProbePasting hp hP hFull r j hj
  obtain ⟨z,hz⟩ := exists_actual_fairProbePasting hp hP hFull s j hj
  let g := fun i=>clippedUnitDensity μ (G (r i) (s i))
  let f := fun x=>g (j x) x
  have hF : Measurable f := by
    have hM : Measurable (fun z : ℕ×B=>g z.1 z.2) :=
      measurable_from_prod_countable_right (fun i=>show Measurable (g i) from clippedUnitDensity_measurable _ _)
    exact hM.comp (hj.prodMk measurable_id)
  have hF' (x : B) : f x∈Icc (0:ℝ) 1 := clippedUnitDensity_bounds _ _ _
  have hRep : μ.withDensity (fun x=>ENNReal.ofReal (f x))=G y z := by
    ext W hW
    let C := fun i=>W∩fairProbePatch j i
    have hC (i : ℕ) : MeasurableSet (C i) := hW.inter (fairProbePatch_measurable hj i)
    have hDisj : Pairwise (Disjoint on C) :=
      fun i k hik=>(fairProbePatch_disjoint j hik).mono inter_subset_right inter_subset_right
    have hUnion : (⋃ i,C i)=W := by
      dsimp [C]
      rw [←inter_iUnion,fairProbePatch_iUnion,inter_univ]
    rw [←hUnion,measure_iUnion hDisj hC,measure_iUnion hDisj hC]
    congr 1
    funext i
    have hCutY : (P y).restrict (p ⁻¹' C i) = (P (r i)).restrict (p ⁻¹' C i) := by
      change (P y).restrict (p ⁻¹' (W∩fairProbePatch j i))=_
      have hh := congrArg (fun a : Measure S=>a.restrict (p ⁻¹' W)) (hy i)
      simpa only [Measure.restrict_restrict (hp hW),←preimage_inter] using hh
    have hCutZ : (P z).restrict (p ⁻¹' C i) = (P (s i)).restrict (p ⁻¹' C i) := by
      change (P z).restrict (p ⁻¹' (W∩fairProbePatch j i))=_
      have hh := congrArg (fun a : Measure S=>a.restrict (p ⁻¹' W)) (hz i)
      simpa only [Measure.restrict_restrict (hp hW),←preimage_inter] using hh
    rw [hLoc y z (r i) (s i) (C i) (hC i) hCutY hCutZ,
      ←clippedUnitDensity_rep μ (G (r i) (s i)) (hG (r i) (s i)),
      withDensity_apply _ (hC i),withDensity_apply _ (hC i)]
    apply setLIntegral_congr_fun (hC i)
    intro x hx
    have hjx : j x=i := hx.2
    change ENNReal.ofReal (g (j x) x)=ENNReal.ofReal (g i x)
    rw [hjx]
  refine ⟨y,z,?_⟩
  rw [←hRep]
  exact (threshold_real_weight_mass _ hF hF').symm

omit [∀ (y : Y), IsFiniteMeasure (P y)] in
theorem actualFairProbeGain_sup_budget (hp : Measurable p)
    (hP : ∀ y,(P y).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (G : Y→Y→Measure B) (hG : ∀ i j,G i j≤μ) (hLoc : FairGainLocal P p G)
    (r s : ℕ→Y) (ε : ℝ) (hBudget : ∀ y z,(G y z univ).toReal≤ε) :
    (∫ x,⨆ i,clippedUnitDensity μ (G (r i) (s i)) x ∂μ)≤ε := by
  apply countableFairProbeSup_integral_le μ (fun i=>clippedUnitDensity μ (G (r i) (s i)))
    (fun _=>clippedUnitDensity_measurable _ _) (fun _ _=>clippedUnitDensity_bounds _ _ _) ε
  intro j hj
  obtain ⟨y,z,h⟩ := actualFairProbeGain_onePair hp hP hFull G hG hLoc r s j hj
  exact h.trans_le (hBudget y z)

#print axioms actualFairProbeGain_sup_budget
end FairProbeActualBudget

section CountableProbeEnvelope
variable {B I : Type*} [MeasurableSpace B] [Nonempty I]
set_option maxHeartbeats 650000

/-- A countable maximizing family of real, genuine probes controls every
probe a.e. No separability of the class of probes or the base is assumed. -/
theorem fairCountableProbeEnvelope (μ : Measure B) [IsFiniteMeasure μ]
    (f : I→B→ℝ) (hf : ∀ i,Measurable (f i)) (hF : ∀ i x,f i x∈Icc (0:ℝ) 1)
    {ε : ℝ} (h : ∀ r : ℕ→I,(∫ x,⨆ n,f (r n) x ∂μ)≤ε) :
    ∃ r : ℕ→I, ∀ i, f i ≤ᵐ[μ] (fun x=>⨆ n,f (r n) x) := by
  let g (r : ℕ→I) (x : B) := ⨆ n,f (r n) x
  let V (r : ℕ→I) := ∫ x,g r x ∂μ
  have hDb (r : ℕ→I) (x : B) : BddAbove (range (fun n=>f (r n) x)) :=
    ⟨1,by rintro _ ⟨n,rfl⟩; exact (hF _ _).2⟩
  have hG (r : ℕ→I) (x : B) : g r x∈Icc (0:ℝ) 1 :=
    ⟨(hF (r 0) x).1.trans (le_ciSup (hDb r x) 0),ciSup_le (fun n=>(hF (r n) x).2)⟩
  have hM (r : ℕ→I) : Measurable (g r) := Measurable.iSup (fun n=>hf (r n))
  have hI (r : ℕ→I) : Integrable (g r) μ := threshold_real_bounded_integrable _ (hM r) (hG r)
  let S := range V
  have hSN : S.Nonempty := range_nonempty V
  have hSB : BddAbove S := ⟨ε,by rintro _ ⟨q,rfl⟩; exact h q⟩
  let a := sSup S
  have hSeq (n : ℕ) : ∃ r : ℕ→I,a-1/(n+1:ℝ)<V r := by
    have he : (0:ℝ)<1/(n+1:ℝ) := by positivity
    obtain ⟨c,⟨r,rfl⟩,hc⟩ := exists_lt_of_lt_csSup hSN (sub_lt_self a he)
    exact ⟨r,hc⟩
  choose r hr using hSeq
  let R (k : ℕ) := r (Nat.unpair k).1 (Nat.unpair k).2
  have hVa : V R≤a := le_csSup hSB (mem_range_self R)
  have hRV (n : ℕ) : V (r n)≤V R := by
    apply integral_mono (hI _) (hI _)
    intro x
    apply ciSup_le
    intro m
    convert le_ciSup (hDb R x) (Nat.pair n m) using 1
    simp [R,Nat.unpair_pair]
  have hRa : V R=a := by
    apply hVa.antisymm
    by_contra! hLt
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hLt)
    linarith [hr n,hRV n]
  refine ⟨R,fun i=>?_⟩
  let Ri : ℕ→I := fun n=>match n with | 0=>i | k+1=>R k
  have hRRi (x : B) : g R x≤g Ri x := by
    apply ciSup_le
    intro n
    exact le_ciSup (hDb Ri x) (n+1)
  have hV' : V Ri≤V R := (le_csSup hSB (mem_range_self Ri)).trans_eq hRa.symm
  have hEq := (integral_eq_iff_of_ae_le (hI R) (hI Ri) (ae_of_all μ hRRi)).mp
    ((integral_mono (hI R) (hI Ri) hRRi).antisymm hV')
  filter_upwards [hEq] with x hx
  exact (le_ciSup (hDb Ri x) 0).trans_eq hx.symm

#print axioms fairCountableProbeEnvelope
end CountableProbeEnvelope

section ActualOddsLocalization
universe us uo ub uy
variable {X : Type us} {B : Type ub} {Ω : Type uo} {Y : Type uy}
variable [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω] [Nonempty Y]
variable {P : Y→Measure X} {T : Y→Measure Ω}
variable [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
variable {p : X→B} {m : Measure B} [IsProbabilityMeasure m]

noncomputable def physicalOddsFamilyWorst (D : PositiveBandArrow T P) (t : ℝ) : ℝ :=
  ⨆ ij : Y×Y,(physicalOddsFamilyGain (p:=p) D t ij.1 ij.2).real univ

omit [Nonempty Y] [∀ (i : Y), IsFiniteMeasure (P i)] in
theorem actualOddsFamily_budget_and_slope (hp : Measurable p) (hP : ∀ i,(P i).map p=m)
    (D : PositiveBandArrow T P) (hRow : ∀ i,D.map (T i)=P i) (i j : Y) :
    (∀ t,physicalOddsFamilyGain (p:=p) D t i j≤m) ∧
      ∀ t s (W : Set B),MeasurableSet W →
        abs ((physicalOddsFamilyGain (p:=p) D t i j).real W-
          (physicalOddsFamilyGain (p:=p) D s i j).real W)≤2*abs (t-s)*m.real W := by
  exact physicalOddsGainLaw_actual_budget_and_lipschitz D hp (T i) (T j)
    (CountablyGeneratedAC.generator T i) (CountablyGeneratedAC.generator T j)
    m (by rw [hRow,hP]) (by rw [hRow,hP])

theorem actual_clipped_unit_density_restrict
    (m v : Measure B) [IsFiniteMeasure m] (hv : v≤m) (W : Set B) (hW : MeasurableSet W) :
    (∫ x in W,clippedUnitDensity m v x ∂m)=v.real W := by
  have : IsFiniteMeasure v := isFiniteMeasure_of_le _ hv
  have he : clippedUnitDensity m v=ᵐ[m] fun x => (v.rnDeriv m x).toReal := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hv] with x hx
    change (min (v.rnDeriv m x) 1).toReal=_
    change v.rnDeriv m x ≤ 1 at hx
    rw [min_eq_left hx]
  exact (integral_congr_ae (ae_restrict_le he)).trans
    (Measure.setIntegral_toReal_rnDeriv' (Measure.absolutelyContinuous_of_le hv) hW)

omit [∀ (i : Y), IsFiniteMeasure (P i)] in
theorem actualOddsFamily_joint_countable_localization (hp : Measurable p) (hP : ∀ i,(P i).map p=m)
    (hFull : GeneratedCompleteLiftFamily P p m) (D : PositiveBandArrow T P)
    (hRow : ∀ i,D.map (T i)=P i)
    (hLoc : OddsPairGainLocal (P:=P) (p:=p) (physicalOddsFamilyGain (p:=p) D)) :
    ∃ (F : (Y×Y)→B×ℝ→ℝ) (e : B×ℝ→ℝ) (q : ℕ→Y×Y),
      (∀ ij,Measurable (F ij)) ∧
      (∀ ij z,F ij z∈Icc (0:ℝ) 1) ∧
      (∀ ij t W,MeasurableSet W →
        (∫ x in W,F ij (x,t) ∂m)=(physicalOddsFamilyGain (p:=p) D t ij.1 ij.2).real W) ∧
      Measurable e ∧ (∀ z,e z∈Icc (0:ℝ) 1) ∧
      (∀ z,e z=⨆ j,F (q j) z) ∧
      (∀ ij,∀ᵐ x ∂m,∀ t,F ij (x,t)≤e (x,t)) ∧
      (∀ t,(∫ x,e (x,t) ∂m)≤physicalOddsFamilyWorst (p:=p) D t) ∧
      LipschitzWith 2 (physicalOddsFamilyWorst (p:=p) D) := by
  classical
  let Q (t : ℝ) (ij : Y×Y) := physicalOddsFamilyGain (p:=p) D t ij.1 ij.2
  have hd (t : ℝ) (ij : Y×Y) : Q t ij≤m :=
    (actualOddsFamily_budget_and_slope hp hP D hRow ij.1 ij.2).1 t
  have he (t s : ℝ) (ij : Y×Y) (W : Set B) (hW : MeasurableSet W) :
      abs ((Q t ij).real W-(Q s ij).real W)≤2*abs (t-s)*m.real W :=
    (actualOddsFamily_budget_and_slope hp hP D hRow ij.1 ij.2).2 t s W hW
  let G := physicalOddsFamilyWorst (p:=p) D
  have hGlim (ij : Y×Y) (t : ℝ) : (Q t ij).real univ∈Icc (0:ℝ) 1 := by
    exact ⟨measureReal_nonneg,(ENNReal.toReal_mono (measure_ne_top m _) (hd t ij _)).trans_eq
      (by rw [measure_univ,ENNReal.toReal_one])⟩
  have hGL (ij : Y×Y) : LipschitzWith 2 (fun t=>(Q t ij).real univ) := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    rw [Real.dist_eq,Real.dist_eq]
    have h := he t s ij univ MeasurableSet.univ
    simpa [measureReal_def] using h
  have hGL' : LipschitzWith 2 G := (bounded_uniform_lipschitz_iSup
    (fun ij t=>(Q t ij).real univ) 2 hGlim hGL).1
  have hbound (t : ℝ) : BddAbove (range fun ij=>(Q t ij).real univ) :=
    ⟨1,fun _ ⟨ij,hr⟩=>hr ▸ (hGlim ij t).2⟩
  have hFamily (ij : Y×Y) := uniform_band_real_parameter_joint_density m
    (fun t=>Q t ij) (fun t=>hd t ij) 2 (fun t s W hW=>by simpa using he t s ij W hW)
  choose F hF h01 hL hEq using hFamily
  have hbudget (t : ℝ) (r : ℕ→Y×Y) : (∫ x,⨆ n,F (r n) (x,t) ∂m)≤G t := by
    let H (i j : Y) := Q t (i,j)
    have ha (n : ℕ) : (fun x=>F (r n) (x,t)) =ᵐ[m] clippedUnitDensity m (Q t (r n)) := by
      have hInt {g : B→ℝ} (hg : Measurable g) (hg01 : ∀ x,g x∈Icc (0:ℝ) 1) :
          Integrable g m := (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
        (ae_of_all _ fun x=>by rw [Real.norm_of_nonneg (hg01 x).1]; exact (hg01 x).2)
      exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
        (fun W _ _=>(hInt ((hF (r n)).comp (measurable_id.prodMk measurable_const))
          (fun x=>h01 (r n) (x,t))).integrableOn)
        (fun W _ _=>(hInt (clippedUnitDensity_measurable _ _) (clippedUnitDensity_bounds _ _)).integrableOn)
        (fun W hW _=>(hEq (r n) t W hW).trans
          (actual_clipped_unit_density_restrict m (Q t (r n)) (hd _ _) _ hW).symm)
    have Hae : ∀ᵐ x ∂m,∀ n,F (r n) (x,t)=clippedUnitDensity m (Q t (r n)) x :=
      ae_all_iff.2 ha
    have hAe : (fun x=>⨆ n,F (r n) (x,t))=ᵐ[m]
        fun x=>⨆ n,clippedUnitDensity m (Q t (r n)) x := by
      filter_upwards [Hae] with x hx
      simp only [hx]
    rw [integral_congr_ae hAe]
    exact actualFairProbeGain_sup_budget hp hP hFull H (fun i j=>hd t (i,j))
      (hLoc t) (fun n=>(r n).1) (fun n=>(r n).2) (G t) (fun i j=>le_ciSup (hbound t) (i,j))
  have hq (q : ℚ) : ∃ r : ℕ→Y×Y,∀ i,∀ᵐ x ∂m,F i (x,q)≤⨆ n,F (r n) (x,q) :=
    fairCountableProbeEnvelope m (fun i x=>F i (x,q))
      (fun i=>(hF i).comp (measurable_id.prodMk measurable_const))
      (fun i x=>h01 i (x,q)) (hbudget q)
  obtain ⟨r,e,hem,he01,_,heq,hbound'⟩ :=
    measurable_rational_probe_bank_controls_all_real_parameters m F 2 hF h01 hL hq
  obtain ⟨l,hl⟩ := exists_surjective_nat (ℚ×ℕ)
  let q := r ∘ l
  have he' (z : B×ℝ) : e z=⨆ n,F (q n) z := by
    rw [heq]
    change sSup (range (fun j=>F (r j) z))=sSup (range ((fun j=>F (r j) z) ∘ l))
    rw [range_comp,hl.range_eq,image_univ]
  exact ⟨F,e,q,hF,h01,hEq,hem,he01,he',hbound',fun t=>by
    simp_rw [he' ]; exact hbudget t q,hGL'⟩

#print axioms actualOddsFamily_joint_countable_localization
end ActualOddsLocalization


section MeasurableOddsRow
variable {B : Type*} [MeasurableSpace B]

/-- Recover moving sublaw readouts from constant-weight profiles, purely by
measurable-event localization, on an arbitrary finite measurable base. -/
theorem actual_moving_weight_readout
    (m : Measure B) [IsFiniteMeasure m] (R : (B→ℝ)→Measure B)
    (L : ℝ≥0)
    (hDom : ∀ u,Measurable u→R u≤m)
    (hClose : ∀ u v : B→ℝ,Measurable u→Measurable v→
      ∀ (W : Set B),MeasurableSet W→∀ d : ℝ,0≤d →
        (∀ x∈W,abs (u x-v x)≤d) →
        abs ((R u).real W-(R v).real W)≤(L:ℝ)*d*m.real W) :
    ∃ F : B×ℝ→ℝ,Measurable F ∧ (∀ z,F z∈Icc (0:ℝ) 1) ∧
      (∀ x,LipschitzWith L (fun t=>F (x,t))) ∧
      ∀ u : B→ℝ,Measurable u → ∀ W : Set B,MeasurableSet W →
        (∫ x in W,F (x,u x) ∂m)=(R u).real W := by
  let C (t : ℝ) := R (fun _=>t)
  have hC (t : ℝ) : C t≤m := hDom _ measurable_const
  have hSlope (t s : ℝ) (W : Set B) (hW : MeasurableSet W) :
      abs ((C t).real W-(C s).real W)≤(L:ℝ)*abs (t-s)*m.real W :=
    hClose _ _ measurable_const measurable_const W hW _ (abs_nonneg _) (fun _ _=>le_rfl)
  obtain ⟨F,hFm,hF01,hF,literal⟩ := uniform_band_real_parameter_joint_density m C hC L hSlope
  refine ⟨F,hFm,hF01,hF,?_⟩
  intro u hu W hW
  let g := clippedUnitDensity m (R u)
  have hgm : Measurable g := clippedUnitDensity_measurable _ _
  have hg01 : ∀ x,g x∈Icc (0:ℝ) 1 := clippedUnitDensity_bounds _ _
  have hg (A : Set B) (hA : MeasurableSet A) : (∫ x in A,g x ∂m)=(R u).real A :=
    actual_clipped_unit_density_restrict m (R u) (hDom _ hu) A hA
  have ht : ∀ᵐ x ∂m,∀ q d : ℚ,0≤d→abs (u x-(q:ℝ))≤d →
      abs (g x-F (x,q))≤(L:ℝ)*d := by
    rw [ae_all_iff]
    intro q
    rw [ae_all_iff]
    intro d
    by_cases hd : 0≤d
    · have hd0 : (0:ℝ)≤(d:ℝ) := by exact_mod_cast hd
      let A : Set B := {x | abs (u x-(q:ℝ))≤(d:ℝ)}
      have hA : MeasurableSet A := measurableSet_le (continuous_abs.measurable.comp (hu.sub measurable_const)) measurable_const
      let f := fun x : B => F (x,(q:ℝ))
      let c : ℝ := (L:ℝ)*(d:ℝ)
      have hfM : Measurable f := hFm.comp (measurable_id.prodMk measurable_const)
      have hgI : Integrable g (m.restrict A) :=
        (threshold_real_bounded_integrable m hgm hg01).integrableOn
      have hfI : Integrable f (m.restrict A) :=
        (threshold_real_bounded_integrable m hfM (fun x=>hF01 (x,q))).integrableOn
      have hcI : Integrable (fun _ : B=>c) (m.restrict A) := integrable_const _
      have hAt (V : Set B) (hV : MeasurableSet V) :
          abs ((∫ x in V,g x ∂m.restrict A)-(∫ x in V,f x ∂m.restrict A))
            ≤ c*(m.restrict A).real V := by
        have h := hClose u (fun _=>(q:ℝ)) hu measurable_const (V∩A) (hV.inter hA)
          (d:ℝ) hd0 (fun x hx=>hx.2)
        simp only [Measure.restrict_restrict hV]
        rw [hg _ (hV.inter hA),literal (q:ℝ) _ (hV.inter hA)]
        simpa only [c, C, measureReal_def, Measure.restrict_apply hV] using h
      have h1 : g≤ᵐ[m.restrict A] (fun x=>f x+c) := by
        apply ae_le_of_forall_setIntegral_le hgI (hfI.add hcI)
        intro V hV _
        change _ ≤ ∫ x in V,f x+c ∂m.restrict A
        rw [integral_add hfI.integrableOn hcI.integrableOn,integral_const]
        have h := (abs_le.mp (hAt V hV)).2
        change (∫ x in V,g x ∂m.restrict A) ≤
          (∫ x in V,f x ∂m.restrict A) + ((m.restrict A).restrict V).real univ * c
        rw [measureReal_def,Measure.restrict_apply_univ]
        unfold Measure.real at h
        linarith
      have h2 : f≤ᵐ[m.restrict A] (fun x=>g x+c) := by
        apply ae_le_of_forall_setIntegral_le hfI (hgI.add hcI)
        intro V hV _
        change _ ≤ ∫ x in V,g x+c ∂m.restrict A
        rw [integral_add hgI.integrableOn hcI.integrableOn,integral_const]
        have h := (abs_le.mp (hAt V hV)).1
        change (∫ x in V,f x ∂m.restrict A) ≤
          (∫ x in V,g x ∂m.restrict A) + ((m.restrict A).restrict V).real univ * c
        rw [measureReal_def,Measure.restrict_apply_univ]
        unfold Measure.real at h
        linarith
      have h3 : ∀ᵐ x ∂m.restrict A,abs (g x-f x)≤c := by
        filter_upwards [h1,h2] with x h1 h2
        change g x≤f x+c at h1
        change f x≤g x+c at h2
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      filter_upwards [(ae_restrict_iff' hA).mp h3] with x hx _ hxu
      exact hx hxu
    · exact ae_of_all _ fun x hh _=>False.elim (hd hh)
  have he : (fun x=>F (x,u x))=ᵐ[m] g := by
    filter_upwards [ht] with x hx
    by_contra hne
    have hD : 0<abs (F (x,u x)-g x) := abs_pos.mpr (sub_ne_zero.mpr hne)
    let M : ℝ := 2*((L:ℝ)+1)
    have hM : 0<M := by dsimp [M]; positivity
    obtain ⟨d,hd0,hdD⟩ := exists_rat_btwn (div_pos hD hM)
    obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn
      (show u x-(d:ℝ)<u x+(d:ℝ) by linarith)
    have hd : (0:ℚ)≤d := by exact_mod_cast hd0.le
    have hclose : abs (u x-(q:ℝ))≤d := abs_le.mpr ⟨by linarith,by linarith⟩
    have hfg := hx q d hd hclose
    rw [abs_sub_comm] at hfg
    have hfq := hF x |>.dist_le_mul (u x) (q:ℝ)
    simp only [Real.dist_eq] at hfq
    have hlD := (lt_div_iff₀ hM).mp hdD
    have hLp : 0≤(L:ℝ) := L.coe_nonneg
    have hK := mul_le_mul_of_nonneg_left hclose hLp
    have hA := abs_sub_le (F (x,u x)) (F (x,q)) (g x)
    dsimp [M] at hlD
    nlinarith only [hA,hK,hfq,hfg,hlD,hd0]
  rw [integral_congr_ae (ae_restrict_le he),hg _ hW]

#print axioms actual_moving_weight_readout
end MeasurableOddsRow


section PhysicalRowProfile
variable {X B Ω I : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
variable {G : I→Measure Ω} {H : I→Measure X}

def oddsRowClamp (v : ℝ) : ℝ := min (max v 0) 1

theorem oddsRowClamp_mem (v : ℝ) : oddsRowClamp v∈Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

theorem oddsRowClamp_lip : LipschitzWith 1 oddsRowClamp := by
  exact (LipschitzWith.id.max_const (0:ℝ)).min_const 1

noncomputable def oddsPhysicalRowWeight (p : X→B) (r : Measure X) (u : B→ℝ) : Measure X :=
  r.withDensity (fun x=>ENNReal.ofReal (oddsRowClamp (u (p x))))

omit [MeasurableSpace B] in
theorem oddsPhysicalRowWeight_le (p : X→B) (r : Measure X) (u : B→ℝ) :
    oddsPhysicalRowWeight p r u≤r := by
  calc
    _ ≤ r.withDensity 1 := withDensity_mono (ae_of_all _ fun x => by
      change ENNReal.ofReal (oddsRowClamp (u (p x)))≤1
      rw [←ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (oddsRowClamp_mem _).2)
    _ = r := withDensity_one

omit [MeasurableSpace B] in
theorem oddsPhysicalRowWeight_mono (p : X→B) (r : Measure X) {u v : B→ℝ}
    (h : ∀ x,u x≤v x) : oddsPhysicalRowWeight p r u≤oddsPhysicalRowWeight p r v :=
  withDensity_mono (ae_of_all _ fun x=>ENNReal.ofReal_le_ofReal (min_le_min_right _ (max_le_max_right _ (h (p x)))))

noncomputable def oddsPhysicalRowReadout (p : X→B) (r : Measure X)
    (D : PositiveBandArrow G H) (E : Measure X→Measure Ω)
    (hFin : ∀ ξ≤r,IsFiniteMeasure (E ξ)) (A : Set Ω) (u : B→ℝ) : Measure B :=
  letI := hFin (oddsPhysicalRowWeight p r u) (oddsPhysicalRowWeight_le p r u)
  (D.map ((E (oddsPhysicalRowWeight p r u)).restrict A)).map p

theorem odds_physical_row_event_profile (p : X→B) (hp : Measurable p)
    (r : Measure X) [IsFiniteMeasure r] (m : Measure B) [IsFiniteMeasure m] (hr : r.map p≤m)
    (D : PositiveBandArrow G H) (E : Measure X→Measure Ω)
    (hFin : ∀ ξ≤r,IsFiniteMeasure (E ξ))
    (hRecover : ∀ ξ (hξ : ξ≤r),@D.map (E ξ) (hFin ξ hξ)=ξ)
    (hMono : ∀ {ξ ζ},ζ≤r → ξ≤ζ → E ξ≤E ζ)
    (A : Set Ω) (hA : MeasurableSet A) :
    ∃ F : B×ℝ→ℝ,Measurable F ∧ (∀ z,F z∈Icc (0:ℝ) 1) ∧
      (∀ x,LipschitzWith 1 (fun t=>F (x,t))) ∧
      ∀ u : B→ℝ,Measurable u → ∀ W : Set B,MeasurableSet W →
        (∫ x in W,F (x,u x) ∂m)=(oddsPhysicalRowReadout p r D E hFin A u).real W := by
  let V := oddsPhysicalRowWeight p r
  let R := oddsPhysicalRowReadout p r D E hFin A
  let S := oddsPhysicalRowReadout p r D E hFin Aᶜ
  have hV (u : B→ℝ) : V u≤r := oddsPhysicalRowWeight_le p r u
  have hR (Z : Set Ω) (u : B→ℝ) :
      oddsPhysicalRowReadout p r D E hFin Z u≤(V u).map p := by
    letI := hFin (V u) (hV u)
    change (D.map ((E (V u)).restrict Z)).map p≤_
    have hh : D.map ((E (V u)).restrict Z)≤D.map (E (V u)) := D.le_map Measure.restrict_le_self
    exact Measure.map_mono (hh.trans_eq (hRecover (V u) (hV u))) hp
  have hRd (u : B→ℝ) : R u≤m := (hR A u).trans ((Measure.map_mono (hV u) hp).trans hr)
  have hSd (u : B→ℝ) : S u≤m := (hR Aᶜ u).trans ((Measure.map_mono (hV u) hp).trans hr)
  have hsplit (u : B→ℝ) : R u+S u=(V u).map p := by
    letI := hFin (V u) (hV u)
    change (D.map ((E (V u)).restrict A)).map p+(D.map ((E (V u)).restrict Aᶜ)).map p=_
    rw [←Measure.map_add _ _ hp,←D.add]
    have he (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (he : μ=ν) :
        D.map μ=D.map ν := by subst ν; rfl
    exact congrArg (fun ξ : Measure X=>ξ.map p)
      ((he _ _ (Measure.restrict_add_restrict_compl hA)).trans (hRecover (V u) (hV u)))
  have hSmono (Z : Set Ω) {u v : B→ℝ} (h : ∀ x,u x≤v x) :
      oddsPhysicalRowReadout p r D E hFin Z u≤oddsPhysicalRowReadout p r D E hFin Z v := by
    letI := hFin (V u) (hV u)
    letI := hFin (V v) (hV v)
    exact Measure.map_mono
      (D.le_map (Measure.restrict_mono (Set.Subset.rfl) (hMono (hV v) (oddsPhysicalRowWeight_mono p r h)))) hp
  refine actual_moving_weight_readout m R 1 (fun u _=>hRd u) ?_
  intro u v hu hv W hW d hd hNear
  simp only [NNReal.coe_one,one_mul]
  let u₀ := fun x=>min (u x) (v x)
  have h₀u : ∀ x,u₀ x≤u x := fun _=>min_le_left _ _
  have h₀v : ∀ x,u₀ x≤v x := fun _=>min_le_right _ _
  have hu₀ : Measurable u₀ := hu.min hv
  have hStats (w : B→ℝ) (hw : Measurable w) :
      ((V w).map p).real W=∫ x in p ⁻¹' W,oddsRowClamp (w (p x)) ∂r := by
    have hm : Measurable (fun x=>oddsRowClamp (w (p x))) :=
      oddsRowClamp_lip.continuous.measurable.comp (hw.comp hp)
    rw [measureReal_def,Measure.map_apply hp hW]
    change (r.withDensity (fun x=>ENNReal.ofReal (oddsRowClamp (w (p x)))) (p ⁻¹' W)).toReal=_
    rw [withDensity_apply _ (hp hW),integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun x=>(oddsRowClamp_mem (w (p x))).1)) hm.aestronglyMeasurable]
  have htest (w : B→ℝ) (hw : Measurable w) (hlo : ∀ x,u₀ x≤w x)
      (hNear' : ∀ x∈W,abs (w x-u₀ x)≤d) :
      (R w).real W≤(R u₀).real W+d*m.real W := by
    have hD1 (w' : B→ℝ) : IsFiniteMeasure (R w') := isFiniteMeasure_of_le _ (hRd w')
    have hD2 (w' : B→ℝ) : IsFiniteMeasure (S w') := isFiniteMeasure_of_le _ (hSd w')
    have hsplit' (w' : B→ℝ) : (R w').real W+(S w').real W=((V w').map p).real W := by
      rw [←measureReal_add_apply (measure_ne_top (R w') W) (measure_ne_top (S w') W),hsplit]
    have hS0 : (S u₀).real W≤(S w).real W :=
      ENNReal.toReal_mono (measure_ne_top (S w) _) (hSmono Aᶜ hlo W)
    have hm0 : Measurable (fun x=>oddsRowClamp (u₀ (p x))) :=
      oddsRowClamp_lip.continuous.measurable.comp (hu₀.comp hp)
    have hmw : Measurable (fun x=>oddsRowClamp (w (p x))) :=
      oddsRowClamp_lip.continuous.measurable.comp (hw.comp hp)
    have hi0 := (threshold_real_bounded_integrable r hm0
      (fun x=>oddsRowClamp_mem (u₀ (p x)))).integrableOn (s:=p ⁻¹' W)
    have hiw := (threshold_real_bounded_integrable r hmw
      (fun x=>oddsRowClamp_mem (w (p x)))).integrableOn (s:=p ⁻¹' W)
    have hic : IntegrableOn (fun _ : X=>d) (p ⁻¹' W) r := (integrable_const _).integrableOn
    have hcmp : (∫ x in p ⁻¹' W,oddsRowClamp (w (p x)) ∂r) ≤
        ∫ x in p ⁻¹' W,oddsRowClamp (u₀ (p x))+d ∂r := by
      apply setIntegral_mono_on hiw (hi0.add hic) (hp hW)
      intro x hx
      have h := oddsRowClamp_lip.dist_le_mul (w (p x)) (u₀ (p x))
      simp only [Real.dist_eq,NNReal.coe_one,one_mul] at h
      change oddsRowClamp (w (p x))≤oddsRowClamp (u₀ (p x))+d
      have hj := (le_abs_self (oddsRowClamp (w (p x))-oddsRowClamp (u₀ (p x)))).trans (h.trans (hNear' _ hx))
      linarith
    rw [integral_add hi0 hic,integral_const] at hcmp
    simp only [smul_eq_mul,measureReal_def,Measure.restrict_apply_univ] at hcmp
    have hR0 : (r (p ⁻¹' W)).toReal≤m.real W := by
      rw [←Measure.map_apply hp hW]
      exact ENNReal.toReal_mono (measure_ne_top m _) (hr W)
    have hD := mul_le_mul_of_nonneg_right hR0 hd
    rw [←hStats w hw,←hStats u₀ hu₀,←hsplit' w,←hsplit' u₀] at hcmp
    linarith
  have ht1 := htest u hu h₀u (fun x hx=>by
    dsimp [u₀]; rcases le_total (u x) (v x) with h | h
    · simpa [min_eq_left h] using hd
    · simpa only [min_eq_right h] using hNear x hx)
  have ht2 := htest v hv h₀v (fun x hx=>by
    dsimp [u₀]; rcases le_total (u x) (v x) with h | h
    · simpa only [min_eq_left h,abs_sub_comm] using hNear x hx
    · simpa [min_eq_right h] using hd)
  have hNu : (R u₀).real W≤(R u).real W :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top (measure_ne_top m _) (hRd u W)) (hSmono A h₀u W)
  have hNv : (R u₀).real W≤(R v).real W :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top (measure_ne_top m _) (hRd v W)) (hSmono A h₀v W)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms odds_physical_row_event_profile
end PhysicalRowProfile


section PhysicalPrincipalRows
variable {X B Ω Y : Type*}
variable [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure X} {T : Y→Measure Ω}
variable [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
variable {p : X→B} {m : Measure B} [IsFiniteMeasure m]

theorem unmarked_odds_physical_row_event_profile (hp : Measurable p)
    (r : Measure X) [IsFiniteMeasure r] (hr : InMeasureSolidHull P p m r)
    {D : PositiveBandArrow T P} {E}
    (hE : NonlinearMeasureSolidExtensionSpec P p hp m T D.map D.toSignedLinear E)
    (A : Set Ω) (hA : MeasurableSet A) :
    ∃ F : B×ℝ→ℝ,Measurable F ∧ (∀ z,F z∈Icc (0:ℝ) 1) ∧
      (∀ x,LipschitzWith 1 (fun t=>F (x,t))) ∧
      ∀ u : B→ℝ,Measurable u → ∀ W : Set B,MeasurableSet W →
        (∫ x in W,F (x,u x) ∂m)=
          (oddsPhysicalRowReadout p r D E (fun ξ hξ=>hE.finite ξ (hr.downward hp hξ)) A u).real W := by
  apply odds_physical_row_event_profile p hp r m hr.2 D E _ _ _ A hA
  · intro ξ hξ
    exact hE.recover ξ (hr.downward hp hξ)
  · intro ξ ζ hζ hξ
    have he := hE.inf ξ ζ (hr.downward hp (hξ.trans hζ)) (hr.downward hp hζ)
    rw [inf_eq_left.mpr hξ] at he
    exact inf_eq_left.mp he.symm

theorem marked_odds_physical_row_event_profile (hp : Measurable p) {q : Ω→B}
    (r : Measure X) [IsFiniteMeasure r] (hr : InMeasureSolidHull P p m r)
    {D : PositiveBandArrow T P} {E}
    (hE : MarkedGlobalNonlinearSpec P T p q m D.map E)
    (A : Set Ω) (hA : MeasurableSet A) :
    ∃ F : B×ℝ→ℝ,Measurable F ∧ (∀ z,F z∈Icc (0:ℝ) 1) ∧
      (∀ x,LipschitzWith 1 (fun t=>F (x,t))) ∧
      ∀ u : B→ℝ,Measurable u → ∀ W : Set B,MeasurableSet W →
        (∫ x in W,F (x,u x) ∂m)=
          (oddsPhysicalRowReadout p r D E (fun ξ hξ=>hE.finite ξ (hr.downward hp hξ)) A u).real W :=
  odds_physical_row_event_profile p hp r m hr.2 D E _
    (fun ξ hξ=>hE.recover ξ (hr.downward hp hξ))
    (fun hζ hξ=>hE.mono (hr.downward hp hζ) hξ) A hA

#print axioms unmarked_odds_physical_row_event_profile
#print axioms marked_odds_physical_row_event_profile
end PhysicalPrincipalRows

section AlignedNominalRows
open scoped BigOperators
variable {X B Y I : Type*} [MeasurableSpace X] [MeasurableSpace B]
variable {P : Y→Measure X} [∀ y,IsFiniteMeasure (P y)]
variable {p : X→B} {m : Measure B} [IsFiniteMeasure m]

omit [∀ (y : Y), IsFiniteMeasure (P y)] in
/-- Two actual full states with one common spare row. The tested weighted
difference vanishes on the chosen rows, and is positive on the spare. -/
theorem odds_aligned_nominal_group (hp : Measurable p) (hP : ∀ y,(P y).map p=m)
    (hFull : GeneratedCompleteLiftFamily P p m) (base : Y)
    {V : Set B} (hV : MeasurableSet V) (J : Finset I)
    (r : I→Measure X) (hr : ∀ i∈J,PartialAvailableRow P p m V (r i))
    (d : Measure X) (hd : PartialAvailableRow P p m V d)
    (v : I→ℝ) (hv : ∀ i∈J,0≤v i) (hSum : (∑ i∈J,v i)≤1)
    (a : ℝ) (ha : 1≤a) :
    ∃ i j : Y,
      P i=(P base).restrict (p ⁻¹' Vᶜ)+
        ((∑ k∈J,ENNReal.ofReal (v k/a) • r k)+
          ENNReal.ofReal (1-(∑ k∈J,v k)/a) • d) ∧
      P j=(P base).restrict (p ⁻¹' Vᶜ)+
        ((∑ k∈J,ENNReal.ofReal (v k) • r k)+
          ENNReal.ofReal (1-(∑ k∈J,v k)) • d) ∧
      ENNReal.ofReal a • P i=P j+
        ENNReal.ofReal (a-1) • ((P base).restrict (p ⁻¹' Vᶜ)+d) := by
  classical
  let e := (P base).restrict (p ⁻¹' Vᶜ)
  have he : e.map p=m.restrict Vᶜ := by rw [←Measure.restrict_map hp hV.compl,hP]
  have heG : CountablyGeneratedAC P e := (CountablyGeneratedAC.generator P base).mono Measure.restrict_le_self
  let S (w : I→ℝ) := ∑ k∈J,ENNReal.ofReal (w k) • r k
  let L (w : I→ℝ) := e+(S w+(ENNReal.ofReal (1-∑ k∈J,w k)) • d)
  have hS (w : I→ℝ) (hw : ∀ i∈J,0≤w i) :
      (S w).map p=(ENNReal.ofReal (∑ k∈J,w k))•(m.restrict V) := by
    unfold S
    rw [Measure.map_finset_sum hp.aemeasurable, ENNReal.ofReal_sum_of_nonneg hw, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k hk=>by rw [Measure.map_smul _ hp.aemeasurable,(hr k hk).2]
  have hSG (w : I→ℝ) : CountablyGeneratedAC P (S w) := by
    unfold S
    have haux (K : Finset I) (hK : K⊆J) : CountablyGeneratedAC P
        (∑ k∈K,ENNReal.ofReal (w k) • r k) := by
      induction K using Finset.induction_on with
      | empty => simpa using (CountablyGeneratedAC.zero P)
      | @insert k K hk IH =>
        rw [Finset.sum_insert hk]
        exact ((hr k (hK (Finset.mem_insert_self ..))).1.smul _).add
          (IH (fun x hx=>hK (Finset.mem_insert_of_mem hx)))
    exact haux J Finset.Subset.rfl
  have hRealSum (w : I→ℝ) : (∑ k∈J,w k/a)=(∑ k∈J,w k)/a := (Finset.sum_div J w a).symm
  have hmap (w : I→ℝ) (hw0 : ∀ i∈J,0≤w i) (hw1 : (∑ k∈J,w k)≤1) :
      (L w).map p=m := by
    unfold L
    rw [Measure.map_add _ _ hp,Measure.map_add _ _ hp,he,hS w hw0,
      Measure.map_smul _ hp.aemeasurable,hd.2,←add_smul,
      ←ENNReal.ofReal_add (Finset.sum_nonneg hw0) (sub_nonneg.mpr hw1)]
    rw [show (∑ k∈J,w k)+(1-∑ k∈J,w k)=1 by ring,ENNReal.ofReal_one,one_smul]
    rw [add_comm,Measure.restrict_add_restrict_compl hV]
  have hG (w : I→ℝ) : CountablyGeneratedAC P (L w) :=
    heG.add ((hSG w).add (hd.1.smul _))
  have ha0 : 0<a := zero_lt_one.trans_le ha
  have hA0 (k : I) (hk : k∈J) : 0≤v k/a := div_nonneg (hv k hk) ha0.le
  have hA1 : (∑ k∈J,v k/a)≤1 := by rw [hRealSum]; exact (div_le_one ha0).mpr (hSum.trans ha)
  have hM := hmap (fun k=>v k/a) hA0 hA1
  have hM' := hmap v hv hSum
  letI : IsFiniteMeasure (L (fun k=>v k/a)) := measure_solidHull_finite hp hM.le
  letI : IsFiniteMeasure (L v) := measure_solidHull_finite hp hM'.le
  obtain ⟨i,hi⟩ := hFull _ (hG _) hM
  obtain ⟨j,hj⟩ := hFull _ (hG _) hM'
  refine ⟨i,j,?_,hj,?_⟩
  · simpa only [L,S,e,hRealSum] using hi
  rw [hi,hj]
  have hscale (k : I) (hk : k∈J) :
      ENNReal.ofReal a * ENNReal.ofReal (v k/a)=ENNReal.ofReal (v k) := by
    rw [←ENNReal.ofReal_mul ha0.le]
    congr 1
    field_simp
  have hsep : ENNReal.ofReal a • S (fun k=>v k/a)=S v := by
    unfold S
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k hk=>by rw [smul_smul,hscale k hk]
  have hsep' : ENNReal.ofReal a * ENNReal.ofReal (1-(∑ k∈J,v k)/a)=
      ENNReal.ofReal (1-∑ k∈J,v k)+ENNReal.ofReal (a-1) := by
    rw [←ENNReal.ofReal_mul ha0.le,←ENNReal.ofReal_add (sub_nonneg.mpr hSum) (sub_nonneg.mpr ha)]
    congr 1
    field_simp
    ring
  have hea : ENNReal.ofReal a=1+ENNReal.ofReal (a-1) := by
    rw [←ENNReal.ofReal_one,←ENNReal.ofReal_add zero_le_one (sub_nonneg.mpr ha)]
    congr 1
    ring
  unfold L
  rw [smul_add,smul_add,hsep,smul_smul,hRealSum,hsep',add_smul,smul_add]
  conv_lhs => rw [hea,add_smul,one_smul]
  abel

#print axioms odds_aligned_nominal_group
end AlignedNominalRows


section AlignedVariation
variable {X B Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure X} {T : Y→Measure Ω}
variable {p : X→B}

theorem decoded_odds_gain_of_positive_source (hp : Measurable p)
    (D : PositiveBandArrow T P) (z : signedGeneratedBand T) (R : Measure X)
    [IsFiniteMeasure R] (hPos : D.signedVal z=R.toSignedMeasure) :
    (1/2:ℝ≥0) • ((D.map z.val.totalVariation).map p-(D.signedVal z).totalVariation.map p)=
      (D.map z.val.toJordanDecomposition.negPart).map p := by
  let U := z.val.toJordanDecomposition.posPart
  let V := z.val.toJordanDecomposition.negPart
  letI : IsFiniteMeasure (D.map U) := D.finite U ((signed_parts_sum T z.val).mp z.property).1
  letI : IsFiniteMeasure (D.map V) := D.finite V ((signed_parts_sum T z.val).mp z.property).2
  have hb : D.map U=R+D.map V := by
    apply finite_toSignedMeasure_injective
    rw [Measure.toSignedMeasure_add]
    exact sub_eq_iff_eq_add.mp hPos
  let a := R.map p
  let b := (D.map V).map p
  have hm : (D.map z.val.totalVariation).map p=a+(b+b) := by
    change (D.map (U+V)).map p=_
    rw [D.add,hb,Measure.map_add _ _ hp,Measure.map_add _ _ hp,←add_assoc]
  have h0 : (D.signedVal z).totalVariation.map p=a := by
    rw [hPos,oddsTotalVariation_toSigned]
  rw [hm,h0]
  have hab : a≤a+(b+b) := Measure.le_add_right le_rfl
  have ha : a+(b+b)-a=b+b := by
    ext W hW
    rw [Measure.sub_apply hW hab,Measure.add_apply,ENNReal.add_sub_cancel_left
      (show a W≠∞ by exact measure_ne_top (R.map p) W)]
  rw [ha,←two_smul ℝ≥0 b,smul_smul]
  norm_num
  rfl

#print axioms decoded_odds_gain_of_positive_source
end AlignedVariation


section AlignedEventPayoff
variable {X B Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure X} {T : Y→Measure Ω}
variable {p : X→B}

theorem decoded_equal_cut_payoff_le_negative (hp : Measurable p)
    (D : PositiveBandArrow T P) (u v : Measure Ω) [IsFiniteMeasure u] [IsFiniteMeasure v]
    (hu : CountablyGeneratedAC T u) (hv : CountablyGeneratedAC T v)
    {A C : Set Ω} (hAC : A⊆C)
    (hEq : D.map (u.restrict C)=D.map (v.restrict C)) (W : Set B) :
    abs (((D.map (u.restrict A)).map p).real W-((D.map (v.restrict A)).map p).real W) ≤
      ((D.map (u.toSignedMeasure-v.toSignedMeasure).toJordanDecomposition.negPart).map p).real W := by
  let N := u⊓v
  let U := u-N
  let V := v-N
  letI : IsFiniteMeasure N := isFiniteMeasure_of_le u inf_le_left
  have hN : CountablyGeneratedAC T N := hu.mono inf_le_left
  have hU : CountablyGeneratedAC T U := hu.mono Measure.sub_le
  have hV : CountablyGeneratedAC T V := hv.mono Measure.sub_le
  have hu' : U+N=u := Measure.sub_add_cancel_of_le inf_le_left
  have hv' : V+N=v := Measure.sub_add_cancel_of_le inf_le_right
  let f (w : Measure Ω) [IsFiniteMeasure w] (Z : Set Ω) := (D.map (w.restrict Z)).map p
  have hf {r s : Measure Ω} [IsFiniteMeasure r] [IsFiniteMeasure s] (he : r=s) (Z : Set Ω) :
      f r Z=f s Z := by subst s; rfl
  have hAdd (r s : Measure Ω) [IsFiniteMeasure r] [IsFiniteMeasure s] (Z : Set Ω) :
      f (r+s) Z=f r Z+f s Z := by
    unfold f
    have he {a b : Measure Ω} [IsFiniteMeasure a] [IsFiniteMeasure b] (he : a=b) :
        D.map a=D.map b := by subst b; rfl
    have hRes : (r+s).restrict Z=r.restrict Z+s.restrict Z := Measure.restrict_add r s Z
    rw [he hRes,D.add,Measure.map_add _ _ hp]
  have hsumU (Z : Set Ω) : f u Z=f U Z+f N Z := (hf hu'.symm _).trans (hAdd _ _ _)
  have hsumV (Z : Set Ω) : f v Z=f V Z+f N Z := (hf hv'.symm _).trans (hAdd _ _ _)
  have hFinite (r : Measure Ω) [IsFiniteMeasure r] (hr : CountablyGeneratedAC T r) (Z : Set Ω) :
      IsFiniteMeasure (f r Z) := by
    letI := D.finite (r.restrict Z) (hr.mono Measure.restrict_le_self)
    unfold f
    infer_instance
  letI (Z : Set Ω) : IsFiniteMeasure (f U Z) := hFinite U hU Z
  letI (Z : Set Ω) : IsFiniteMeasure (f V Z) := hFinite V hV Z
  letI (Z : Set Ω) : IsFiniteMeasure (f N Z) := hFinite N hN Z
  have hEq' : f u C=f v C := congrArg (fun ξ : Measure X=>ξ.map p) hEq
  rw [hsumU,hsumV] at hEq'
  have hEqW := congrArg (fun ν : Measure B=>ν.real W) hEq'
  rw [measureReal_add_apply,measureReal_add_apply] at hEqW
  have hWhole : IsFiniteMeasure ((D.map V).map p) := by
    letI := D.finite V hV
    infer_instance
  have hUa : (f U A).real W≤(f U C).real W := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    exact Measure.map_mono (D.map_order_of_finite_measures (Measure.restrict_mono hAC le_rfl)) hp W
  have hVa : (f V A).real W≤((D.map V).map p).real W := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    exact Measure.map_mono (D.map_order_of_finite_measures Measure.restrict_le_self) hp W
  have hVc : (f V C).real W≤((D.map V).map p).real W := by
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    exact Measure.map_mono (D.map_order_of_finite_measures Measure.restrict_le_self) hp W
  let j : JordanDecomposition Ω := ⟨U,V,finite_measure_meet_residuals_singular u v⟩
  have hz : (u.toSignedMeasure-v.toSignedMeasure).toJordanDecomposition.negPart=V := by
    have hZ : u.toSignedMeasure-v.toSignedMeasure=j.toSignedMeasure := by
      rw [finite_signed_conversion_congr hu'.symm,finite_signed_conversion_congr hv'.symm,
        Measure.toSignedMeasure_add,Measure.toSignedMeasure_add]
      rw [JordanDecomposition.toSignedMeasure]
      change U.toSignedMeasure+N.toSignedMeasure-(V.toSignedMeasure+N.toSignedMeasure)=
        U.toSignedMeasure-V.toSignedMeasure
      abel
    rw [SignedMeasure.toJordanDecomposition_eq hZ]
  have hCon {a b : Measure Ω} [IsFiniteMeasure a] [IsFiniteMeasure b] (he : a=b) :
      D.map a=D.map b := by subst b; rfl
  have hz' := hCon hz
  change abs ((f u A).real W-(f v A).real W)≤_
  rw [hsumU,hsumV,measureReal_add_apply,measureReal_add_apply,hz']
  have hUp : 0≤(f U A).real W := measureReal_nonneg
  have hVp : 0≤(f V A).real W := measureReal_nonneg
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms decoded_equal_cut_payoff_le_negative
end AlignedEventPayoff


section CalibratedOddsRatio
variable {X B Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure X} {T : Y→Measure Ω}
variable [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
variable {p : X→B}

theorem one_sub_oddsPrior (t : ℝ) : 1-oddsPrior t=(1+Real.exp t)⁻¹ := by
  unfold oddsPrior
  field_simp
  ring

theorem odds_exp_scaled_prior (t : ℝ) : (1-oddsPrior t)*Real.exp t=oddsPrior t := by
  rw [one_sub_oddsPrior,oddsPrior,div_eq_mul_inv,mul_comm]

theorem odds_gain_alignment_calibrated (hp : Measurable p)
    (D : PositiveBandArrow T P) (hRow : ∀ i,D.map (T i)=P i)
    (i j : Y) (t : ℝ) (R : Measure X) [IsFiniteMeasure R]
    (hPos : (Real.exp t).toNNReal • P i=P j+R)
    {A C : Set Ω} (hAC : A⊆C)
    (hEq : D.map (((Real.exp t).toNNReal • T i).restrict C)=D.map ((T j).restrict C))
    (W : Set B) :
    abs (((D.map (((Real.exp t).toNNReal • T i).restrict A)).map p).real W-
        ((D.map ((T j).restrict A)).map p).real W)≤
      (1+Real.exp t)*(physicalOddsFamilyGain (p:=p) D t i j).real W := by
  let e := Real.exp t
  let a := oddsPrior t
  let b := 1-a
  have hE : 0≤e := Real.exp_nonneg _
  have hA : 0≤a := (oddsPrior_unit _).1
  have hB : 0≤b := sub_nonneg.mpr (oddsPrior_unit _).2
  have hbc : b*e=a := odds_exp_scaled_prior t
  let u := e.toNNReal • T i
  let v := T j
  have hu : CountablyGeneratedAC T u := (CountablyGeneratedAC.generator T i).smul _
  have hv : CountablyGeneratedAC T v := CountablyGeneratedAC.generator _ _
  haveI := D.finite (T i) (CountablyGeneratedAC.generator T i)
  haveI := D.finite (T j) (CountablyGeneratedAC.generator T j)
  let x : signedGeneratedBand T :=
    ⟨(T i).toSignedMeasure,signed_toSignedMeasure_mem T _ (CountablyGeneratedAC.generator T i)⟩
  let y : signedGeneratedBand T :=
    ⟨(T j).toSignedMeasure,signed_toSignedMeasure_mem T _ (CountablyGeneratedAC.generator T j)⟩
  let Z := oddsSignedPair x y a
  have hscaled : (e.toNNReal • P i).toSignedMeasure=(P j+R).toSignedMeasure :=
    finite_signed_conversion_congr hPos
  rw [Measure.toSignedMeasure_smul,Measure.toSignedMeasure_add] at hscaled
  have hsource : D.signedVal Z=(b.toNNReal • R).toSignedMeasure := by
    rw [show D.signedVal Z=a • (D.map (T i)).toSignedMeasure-b • (D.map (T j)).toSignedMeasure from
      oddsBandPhysicalSignedPair_readout D (T i) (T j) (CountablyGeneratedAC.generator T i)
        (CountablyGeneratedAC.generator T j) a]
    rw [finite_signed_conversion_congr (hRow i),finite_signed_conversion_congr (hRow j),
      Measure.toSignedMeasure_smul]
    change a • (P i).toSignedMeasure-b • (P j).toSignedMeasure=(b.toNNReal:ℝ) • R.toSignedMeasure
    rw [Real.coe_toNNReal b hB,←hbc,mul_smul]
    have heq : e • (P i).toSignedMeasure=(P j).toSignedMeasure+R.toSignedMeasure := by
      change (e.toNNReal:ℝ) • (P i).toSignedMeasure=_ at hscaled
      rwa [Real.coe_toNNReal e hE] at hscaled
    rw [heq,smul_add]
    abel
  have hz : Z.val=b • (u.toSignedMeasure-v.toSignedMeasure) := by
    have h := congrArg Subtype.val (oddsSignedPair_convex_diff x y a)
    change Z.val=a • (T i).toSignedMeasure-b • (T j).toSignedMeasure at h
    rw [h,←hbc,mul_smul,smul_sub]
    have heq : u.toSignedMeasure=e • (T i).toSignedMeasure := by
      change (e.toNNReal • T i).toSignedMeasure=_
      rw [Measure.toSignedMeasure_smul]
      change (e.toNNReal:ℝ) • (T i).toSignedMeasure=_
      rw [Real.coe_toNNReal e hE]
    rw [heq]
  have hNeg : Z.val.toJordanDecomposition.negPart=
      b.toNNReal • (u.toSignedMeasure-v.toSignedMeasure).toJordanDecomposition.negPart := by
    rw [hz,SignedMeasure.toJordanDecomposition_smul_real,JordanDecomposition.real_smul_negPart_nonneg _ _ hB]
  have hCon {r s : Measure Ω} [IsFiniteMeasure r] [IsFiniteMeasure s] (hr : r=s) :
      D.map r=D.map s := by subst s; rfl
  have hGain : physicalOddsFamilyGain (p:=p) D t i j=
        b.toNNReal • (D.map (u.toSignedMeasure-v.toSignedMeasure).toJordanDecomposition.negPart).map p := by
    change (1/2:ℝ≥0) • ((D.map Z.val.totalVariation).map p-
      (D.signedVal Z).totalVariation.map p)=_
    rw [decoded_odds_gain_of_positive_source hp D Z _ hsource,hCon hNeg,D.smul,
      Measure.map_smul _ hp.aemeasurable]
  have heW := congrArg (fun ξ : Measure B=>ξ.real W) hGain
  rw [finite_real_scalar,Real.coe_toNNReal b hB] at heW
  have hCap := decoded_equal_cut_payoff_le_negative hp D u v hu hv hAC hEq W
  apply hCap.trans_eq
  rw [heW,←mul_assoc,show (1+Real.exp t)*b=1 by
    change (1+Real.exp t)*(1-oddsPrior t)=1
    rw [one_sub_oddsPrior,mul_inv_cancel₀ (by positivity)],one_mul]

#print axioms odds_gain_alignment_calibrated
end CalibratedOddsRatio


section PhysicalOddsDisjointMixtures
open scoped BigOperators
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]

def oddsDownwardFamily (H : Measure X→Prop) : Prop :=
  ∀ {ν ξ},H ξ→ν≤ξ→H ν

structure OddsPhysicalSublawArithmetic (H : Measure X→Prop) (E : Measure X→Measure Ω) : Prop where
  zero_in : H 0
  downward : oddsDownwardFamily H
  finite : ∀ ξ,H ξ→IsFiniteMeasure (E ξ)
  mass : ∀ ξ,H ξ→E ξ univ=ξ univ
  mono : ∀ {ν ξ},H ξ→ν≤ξ→E ν≤E ξ
  meet : ∀ ν ξ,H ν→H ξ→E (ν⊓ξ)=E ν⊓E ξ

theorem odds_physical_disjoint_pair_add {H : Measure X→Prop} {E : Measure X→Measure Ω}
    (h : OddsPhysicalSublawArithmetic H E) {u v : Measure X} (hUV : H (u+v))
    (hs : u⟂ₘv) : E (u+v)=E u+E v := by
  have hu : H u := h.downward hUV (Measure.le_add_right le_rfl)
  have hv : H v := h.downward hUV (Measure.le_add_left le_rfl)
  have hz : E 0=0 := Measure.measure_univ_eq_zero.mp (by rw [h.mass 0 h.zero_in]; simp)
  have hst : E u⟂ₘ E v := by
    rw [Measure.mutuallySingular_iff_disjoint,disjoint_iff,←h.meet u v hu hv]
    rw [Measure.mutuallySingular_iff_disjoint,disjoint_iff] at hs
    rw [show u⊓v=0 from hs,hz]
    rfl
  have hle := sum_le_of_measure_singular hst
    (h.mono hUV (Measure.le_add_right le_rfl)) (h.mono hUV (Measure.le_add_left le_rfl))
  letI := h.finite (u+v) hUV
  letI := h.finite u hu
  letI := h.finite v hv
  exact (Measure.eq_of_le_of_measure_univ_eq hle (by
    rw [Measure.add_apply,h.mass u hu,h.mass v hv,h.mass (u+v) hUV,Measure.add_apply])).symm

theorem odds_physical_supported_finset_add
    {H : Measure X→Prop} {E : Measure X→Measure Ω} (h : OddsPhysicalSublawArithmetic H E)
    {I : Type*} (J : Finset I) (r : I→Measure X) (C : I→Set X)
    (hC : ∀ i∈J,MeasurableSet (C i)) (hCarrier : ∀ i∈J,r i (C i)ᶜ=0)
    (hD : ∀ i∈J,∀ j∈J,i≠j→Disjoint (C i) (C j))
    (hJ : H (∑ i∈J,r i)) : E (∑ i∈J,r i)=∑ i∈J,E (r i) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      apply Measure.measure_univ_eq_zero.mp
      rw [h.mass 0 h.zero_in]; simp
  | @insert i K hi hInd =>
      rw [Finset.sum_insert hi] at hJ
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      have hNext (j : I) (hj : j∈K) : j∈insert i K := Finset.mem_insert_of_mem hj
      have hS : r i⟂ₘ(∑ j∈K,r j) := by
        refine ⟨(C i)ᶜ,(hC i (Finset.mem_insert_self ..)).compl,
          hCarrier i (Finset.mem_insert_self ..),?_⟩
        rw [compl_compl,Measure.finsetSum_apply]
        apply Finset.sum_eq_zero
        intro j hj
        have hIJ : i≠j := fun h=>hi (h ▸ hj)
        exact le_antisymm ((measure_mono
          (disjoint_left.mp (hD i (Finset.mem_insert_self ..) j (hNext j hj) hIJ))).trans_eq
            (hCarrier j (hNext j hj))) zero_le
      have hK : H (∑ j∈K,r j) := h.downward hJ (Measure.le_add_left le_rfl)
      rw [odds_physical_disjoint_pair_add h hJ hS,
        hInd (fun j hj=>hC j (hNext j hj)) (fun j hj=>hCarrier j (hNext j hj))
          (fun j hj k hk hn=>hD j (hNext j hj) k (hNext k hk) hn) hK]

#print axioms odds_physical_disjoint_pair_add
#print axioms odds_physical_supported_finset_add
end PhysicalOddsDisjointMixtures


section ActualOddsBlock
variable {X B Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure X} {T : Y→Measure Ω}
variable [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
variable {p : X→B}

theorem odds_arithmetic_zero {H : Measure X→Prop} {E : Measure X→Measure Ω}
    (h : OddsPhysicalSublawArithmetic H E) : E 0=0 :=
  Measure.measure_univ_eq_zero.mp (by rw [h.mass 0 h.zero_in]; simp)

theorem odds_arithmetic_singular {H : Measure X→Prop} {E : Measure X→Measure Ω}
    (h : OddsPhysicalSublawArithmetic H E) {u v : Measure X} (hu : H u) (hv : H v)
    (hs : u⟂ₘv) : E u⟂ₘ E v := by
  rw [Measure.mutuallySingular_iff_disjoint,disjoint_iff] at hs ⊢
  rw [←h.meet u v hu hv,show u⊓v=0 from hs,odds_arithmetic_zero h]
  rfl

theorem odds_actual_aligned_block_cap (hp : Measurable p) (D : PositiveBandArrow T P)
    (hRow : ∀ i,D.map (T i)=P i) {H : Measure X→Prop} {E : Measure X→Measure Ω}
    (h : OddsPhysicalSublawArithmetic H E) (hP : ∀ i,H (P i)) (hERow : ∀ i,E (P i)=T i)
    (hRecover : ∀ ξ (hξ : H ξ),@D.map (E ξ) (h.finite ξ hξ)=ξ)
    (i j : Y) (t : ℝ) (R : Measure X) [IsFiniteMeasure R]
    (hPos : (Real.exp t).toNNReal • P i=P j+R)
    (u v r s d : Measure X) (hu : H u) (hv : H v) (hd : H d)
    (hUi : P i=u+r) (hVj : P j=v+s) (hr : r≤d) (hs : s≤d)
    (huD : u⟂ₘd) (hvD : v⟂ₘd) (ha : (Real.exp t).toNNReal • u=v)
    (A : Set Ω) (hA : MeasurableSet A) (W : Set B) :
    abs (((@D.map (((Real.exp t).toNNReal • E u).restrict A)
      (letI := h.finite u hu; inferInstance)).map p).real W-
      ((@D.map ((E v).restrict A) (letI := h.finite v hv; inferInstance)).map p).real W)≤
      (1+Real.exp t)*(physicalOddsFamilyGain (p:=p) D t i j).real W := by
  letI := h.finite u hu
  letI := h.finite v hv
  letI := h.finite r (h.downward hd hr)
  letI := h.finite s (h.downward hd hs)
  letI := h.finite d hd
  obtain ⟨C₀,hC₀,h0,h0'⟩ := odds_arithmetic_singular h hu hd huD
  obtain ⟨C₁,hC₁,h1,h1'⟩ := odds_arithmetic_singular h hv hd hvD
  let C := C₀ᶜ∪C₁ᶜ
  have hC : MeasurableSet C := hC₀.compl.union hC₁.compl
  have hdC : E d C=0 := measure_union_null h0' h1'
  have huC : E u Cᶜ=0 := by
    apply le_antisymm _ zero_le
    refine (measure_mono (show Cᶜ⊆C₀ from ?_)).trans_eq h0
    intro z hz
    by_contra h'
    exact hz (Or.inl h')
  have hvC : E v Cᶜ=0 := by
    apply le_antisymm _ zero_le
    refine (measure_mono (show Cᶜ⊆C₁ from ?_)).trans_eq h1
    intro z hz
    by_contra h'
    exact hz (Or.inr h')
  have hir : E (u+r)=E u+E r :=
    odds_physical_disjoint_pair_add h (hUi ▸ hP i)
      (huD.mono le_rfl hr)
  have hjs : E (v+s)=E v+E s :=
    odds_physical_disjoint_pair_add h (hVj ▸ hP j)
      (hvD.mono le_rfl hs)
  have hir' : T i=E u+E r := (hERow i).symm.trans ((congrArg E hUi).trans hir)
  have hjs' : T j=E v+E s := (hERow j).symm.trans ((congrArg E hVj).trans hjs)
  have hCut₀ : (T i).restrict C=E u := by
    rw [hir',Measure.restrict_add,
      Measure.restrict_eq_zero.mpr ((h.mono hd hr).absolutelyContinuous hdC),add_zero]
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    exact huC
  have hCut₁ : (T j).restrict C=E v := by
    rw [hjs',Measure.restrict_add,
      Measure.restrict_eq_zero.mpr ((h.mono hd hs).absolutelyContinuous hdC),add_zero]
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    exact hvC
  have hDc {q w : Measure Ω} [IsFiniteMeasure q] [IsFiniteMeasure w] (he : q=w) :
      D.map q=D.map w := by subst w; rfl
  let a := (Real.exp t).toNNReal
  have hCut : D.map ((a • T i).restrict C)=D.map ((T j).restrict C) := by
    calc
      _ = D.map (a • E u) := hDc ((Measure.restrict_smul a (T i) C).trans (congrArg (a • ·) hCut₀))
      _ = v := by rw [D.smul,hRecover u hu,ha]
      _ = _ := (hDc hCut₁).trans (hRecover v hv) |>.symm
  have hcap := odds_gain_alignment_calibrated hp D hRow i j t R hPos
    (inter_subset_right (s:=A) (t:=C)) hCut W
  have hLeft : D.map ((a • T i).restrict (A∩C))=D.map ((a • E u).restrict A) := by
    apply hDc
    rw [←Measure.restrict_restrict hA,Measure.restrict_smul,hCut₀]
  have hRight : D.map ((T j).restrict (A∩C))=D.map ((E v).restrict A) := by
    apply hDc
    rw [←Measure.restrict_restrict hA,hCut₁]
  rw [hLeft,hRight] at hcap
  exact hcap

#print axioms odds_actual_aligned_block_cap
end ActualOddsBlock


section ActualOddsArithmetic
variable {X B Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure X} {T : Y→Measure Ω}
variable [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
variable {p : X→B} {m : Measure B}

theorem unmarked_odds_physical_arithmetic (hp : Measurable p)
    {D : PositiveBandArrow T P} {E}
    (hE : NonlinearMeasureSolidExtensionSpec P p hp m T D.map D.toSignedLinear E) :
    OddsPhysicalSublawArithmetic (InMeasureSolidHull P p m) E := by
  refine ⟨⟨CountablyGeneratedAC.zero P,by rw [Measure.map_zero]; exact bot_le⟩,
    (fun hA hle=>hA.downward hp hle),hE.finite,hE.mass,?_,hE.inf⟩
  intro u v hv huv
  have he := hE.inf u v (hv.downward hp huv) hv
  rw [inf_eq_left.mpr huv] at he
  exact inf_eq_left.mp he.symm

theorem marked_odds_physical_arithmetic (hp : Measurable p) {q : Ω→B} (hq : Measurable q)
    {D : PositiveBandArrow T P} {E} (hE : MarkedGlobalNonlinearSpec P T p q m D.map E) :
    OddsPhysicalSublawArithmetic (InMeasureSolidHull P p m) E := by
  refine ⟨⟨CountablyGeneratedAC.zero P,by rw [Measure.map_zero]; exact bot_le⟩,
    (fun hA hle=>hA.downward hp hle),hE.finite,?_,hE.mono,hE.inf⟩
  intro ν hν
  have h := congrArg (fun μ : Measure B=>μ univ) (hE.base ν hν)
  simpa only [Measure.map_apply hq MeasurableSet.univ,Measure.map_apply hp MeasurableSet.univ,
    preimage_univ] using h

#print axioms unmarked_odds_physical_arithmetic
#print axioms marked_odds_physical_arithmetic
end ActualOddsArithmetic


section DecodedFiniteReadouts
open scoped BigOperators
variable {X B Ω I Y : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure X} {T : Y→Measure Ω}

theorem odds_finite_input_laws (J : Finset I) (r : I→Measure Ω)
    (hFin : ∀ k,IsFiniteMeasure (r k)) : IsFiniteMeasure (∑ k∈J,r k) := by
  classical
  induction J using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; infer_instance
  | @insert k K hk IH =>
      rw [Finset.sum_insert hk]
      infer_instance

theorem odds_decoded_finset_restriction (D : PositiveBandArrow T P)
    (J : Finset I) (r : I→Measure Ω) (hFin : ∀ k,IsFiniteMeasure (r k)) (A : Set Ω) :
    (@D.map ((∑ k∈J,r k).restrict A)
      (letI := odds_finite_input_laws J r hFin; inferInstance)) =
    ∑ k∈J,@D.map ((r k).restrict A) (letI := hFin k; inferInstance) := by
  classical
  have hEq {a b : Measure Ω} [IsFiniteMeasure a] [IsFiniteMeasure b] (h : a=b) :
      D.map a=D.map b := by subst b; rfl
  induction J using Finset.induction_on with
  | empty =>
      have he : (∑ k∈(∅ : Finset I),r k).restrict A=0 := by
        rw [Finset.sum_empty,Measure.restrict_zero]
      exact (hEq he).trans (D.zero.trans Finset.sum_empty.symm)
  | @insert k K hk IH =>
      letI := hFin k
      letI := odds_finite_input_laws K r hFin
      have he : (∑ q∈insert k K,r q).restrict A=(r k).restrict A+(∑ q∈K,r q).restrict A := by
        rw [Finset.sum_insert hk,Measure.restrict_add]
      exact (hEq he).trans (by rw [D.add,IH,Finset.sum_insert hk])

theorem odds_decoded_readout_real_sum (D : PositiveBandArrow T P) {p : X→B}
    (hp : Measurable p) (J : Finset I) (r : I→Measure Ω)
    (hFin : ∀ k,IsFiniteMeasure (r k)) (hMem : ∀ k,CountablyGeneratedAC T (r k)) (A : Set Ω)
    (W : Set B) :
    ((@D.map ((∑ k∈J,r k).restrict A)
      (letI := odds_finite_input_laws J r hFin; inferInstance)).map p).real W=
    ∑ k∈J,((@D.map ((r k).restrict A) (letI := hFin k; inferInstance)).map p).real W := by
  have hF (k : I) (_hk : k∈J) :
      ((@D.map ((r k).restrict A) (letI := hFin k; inferInstance)).map p) W≠∞ := by
    letI := hFin k
    letI := D.finite ((r k).restrict A) ((hMem k).mono Measure.restrict_le_self)
    exact measure_ne_top _ _
  simp only [odds_decoded_finset_restriction,Measure.map_finset_sum hp.aemeasurable,
    measureReal_def,Measure.finsetSum_apply,ENNReal.toReal_sum hF]

omit [MeasurableSpace B] in
theorem odds_physicalRowWeight_const (p : X→B) (r : Measure X) {t : ℝ}
    (ht : t∈Icc (0:ℝ) 1) :
    oddsPhysicalRowWeight p r (fun _=>t)=ENNReal.ofReal t • r := by
  simp [oddsPhysicalRowWeight,oddsRowClamp,max_eq_left ht.1,min_eq_left ht.2,withDensity_const]

#print axioms odds_decoded_readout_real_sum
#print axioms odds_physicalRowWeight_const
end DecodedFiniteReadouts


section FiniteScalarOddsCap
open scoped BigOperators
variable {X B Ω Y I : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure X} {T : Y→Measure Ω}
variable [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
variable {p : X→B} {m : Measure B} [IsFiniteMeasure m]

theorem odds_finite_scalar_group_integrated_cap (hp : Measurable p)
    (hP : ∀ i,(P i).map p=m) (hFull : GeneratedCompleteLiftFamily P p m)
    (D : PositiveBandArrow T P) (hRow : ∀ i,D.map (T i)=P i)
    (E : Measure X→Measure Ω) (hE : OddsPhysicalSublawArithmetic (InMeasureSolidHull P p m) E)
    (hERow : ∀ i,E (P i)=T i)
    (hRec : ∀ ξ (hξ : InMeasureSolidHull P p m ξ),@D.map (E ξ) (hE.finite ξ hξ)=ξ)
    (hMem : ∀ ξ,InMeasureSolidHull P p m ξ→CountablyGeneratedAC T (E ξ))
    (base : Y) {V : Set B} (hV : MeasurableSet V)
    (r : I→Measure X) (hr : ∀ i,PartialAvailableRow P p m V (r i))
    (C : I→Set X) (hC : ∀ i,MeasurableSet (C i)) (hrC : ∀ i,r i (C i)ᶜ=0)
    (hD : Pairwise (Disjoint on C)) (J : Finset I)
    (s : Measure X) (hs : PartialAvailableRow P p m V s)
    (hsD : ∀ i∈J,r i⟂ₘ((P base).restrict (p ⁻¹' Vᶜ)+s))
    (A : Set Ω) (hA : MeasurableSet A)
    (F : I→B×ℝ→ℝ) (hF : ∀ i,Measurable (F i)) (hF01 : ∀ i z,F i z∈Icc (0:ℝ) 1)
    (hRead : ∀ i (v : ℝ) (W : Set B),MeasurableSet W →
      (∫ x in W,F i (x,v) ∂m)=
        (oddsPhysicalRowReadout p (r i) D E
          (fun ξ hξ=>hE.finite ξ ((show InMeasureSolidHull P p m (r i) from
            ⟨(hr i).1,(hr i).2.le.trans Measure.restrict_le_self⟩).downward hp hξ)) A (fun _=>v)).real W)
    (t : ℝ) (ht : 0≤t) (v : I→ℝ) (hv : ∀ i,0≤v i) (hSum : (∑ i∈J,v i)≤1) :
    ∃ i j,∀ W,MeasurableSet W →
      abs (∫ x in W,∑ k∈J,((Real.exp t)*F k (x,v k/Real.exp t)-F k (x,v k)) ∂m)
      ≤(1+Real.exp t)*(physicalOddsFamilyGain (p:=p) D t i j).real W := by
  classical
  let a := Real.exp t
  have ha : 1≤a := Real.one_le_exp_iff.mpr ht
  have ha0 : 0<a := Real.exp_pos _
  let e := (P base).restrict (p ⁻¹' Vᶜ)
  let d := e+s
  have hMap : d.map p=m := by
    unfold d e
    rw [Measure.map_add _ _ hp,←Measure.restrict_map hp hV.compl,hP,hs.2,add_comm,
      Measure.restrict_add_restrict_compl hV]
  have hd : InMeasureSolidHull P p m d :=
    ⟨((CountablyGeneratedAC.generator P base).mono Measure.restrict_le_self).add hs.1,hMap.le⟩
  letI : IsFiniteMeasure d := measure_solidHull_finite hp hd.2
  obtain ⟨i,j,hi,hj,hPos⟩ := odds_aligned_nominal_group hp hP hFull base hV J r (fun k _=>hr k)
    s hs v (fun k _=>hv k) hSum a ha
  let Sw := fun (w : I→ℝ) => ∑ k∈J,ENNReal.ofReal (w k) • r k
  let q := fun k => if k∈J then v k/a else 0
  let q' := fun k => if k∈J then v k else 0
  have hq0 : ∀ k,q k∈Icc (0:ℝ) 1 := by
    intro k
    by_cases hk : k∈J
    · have h := (Finset.single_le_sum (f:=v) (fun k _=>hv k) hk).trans hSum
      exact ⟨by simpa [q,hk] using div_nonneg (hv k) ha0.le,
        by simpa [q,hk] using (div_le_one ha0).mpr (h.trans ha)⟩
    · simp [q,hk,zero_le_one]
  have hq1 : ∀ k,q' k∈Icc (0:ℝ) 1 := by
    intro k
    by_cases hk : k∈J
    · refine ⟨by simpa [q',hk] using hv k,?_⟩
      exact (show q' k=v k by simp [q',hk]).trans_le
        ((Finset.single_le_sum (f:=v) (fun k _=>hv k) hk).trans hSum)
    · simp [q',hk,zero_le_one]
  let u := Sw q
  let w := Sw q'
  let ze := e+ENNReal.ofReal (1-(∑ k∈J,v k)/a) • s
  let zf := e+ENNReal.ofReal (1-∑ k∈J,v k) • s
  have huEq : u=∑ k∈J,ENNReal.ofReal (v k/a) • r k := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [q,hk]
  have hwEq : w=∑ k∈J,ENNReal.ofReal (v k) • r k := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [q',hk]
  have hi' : P i=u+ze := by rw [huEq]; exact hi.trans (by unfold ze e; ac_rfl)
  have hj' : P j=w+zf := by rw [hwEq]; exact hj.trans (by unfold zf e; ac_rfl)
  have hh (j : Y) : InMeasureSolidHull P p m (P j) :=
    ⟨CountablyGeneratedAC.generator P j,(hP j).le⟩
  have hu : InMeasureSolidHull P p m u := (hh i).downward hp (hi'.symm ▸ Measure.le_add_right le_rfl)
  have hw : InMeasureSolidHull P p m w := (hh j).downward hp (hj'.symm ▸ Measure.le_add_right le_rfl)
  have hscaleL (k : ℝ) (h : k≤1) (r' : Measure X) : ENNReal.ofReal k • r'≤r' := by
    intro A
    rw [Measure.smul_apply,smul_eq_mul]
    calc
      _ ≤ 1*r' A := mul_le_mul_left (by rw [←ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h) _
      _ = _ := one_mul _
  have hSum0 : 0≤∑ k∈J,v k := Finset.sum_nonneg (fun k _=>hv k)
  have hZ1 : ze≤d := add_le_add_right
    (hscaleL (1-(∑ k∈J,v k)/a) (by linarith [div_nonneg hSum0 ha0.le]) s) e
  have hZ2 : zf≤d := add_le_add_right (hscaleL (1-∑ k∈J,v k) (by linarith) s) e
  have hSing (c : I→ℝ) (hC : ∀ k,c k∈Icc (0:ℝ) 1) : Sw c⟂ₘd := by
    have hS (K : Finset I) (hK : K⊆J) : (∑ k∈K,ENNReal.ofReal (c k) • r k)⟂ₘd := by
      induction K using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; exact Measure.MutuallySingular.zero_left
      | @insert k K hk IH =>
        rw [Finset.sum_insert hk,Measure.MutuallySingular.add_left_iff]
        exact ⟨(hsD k (hK (Finset.mem_insert_self ..))).mono (hscaleL _ (hC k).2 _) le_rfl,
          IH (fun x hx=>hK (Finset.mem_insert_of_mem hx))⟩
    exact hS J Finset.Subset.rfl
  have ha' : a.toNNReal • u=w := by
    change ENNReal.ofReal a • u=w
    rw [huEq,hwEq,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [smul_smul,←ENNReal.ofReal_mul ha0.le]
    congr 1
    field_simp
  let R := ENNReal.ofReal (a-1) • d
  haveI : IsFiniteMeasure R := ⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top d _)⟩
  have hPos' : a.toNNReal • P i=P j+R := hPos
  refine ⟨i,j,fun W hW=>?_⟩
  have H := odds_actual_aligned_block_cap hp D hRow hE hh hERow hRec i j t R hPos'
    u w ze zf d hu hw hd hi' hj' hZ1 hZ2 (hSing q hq0) (hSing q' hq1) ha' A hA W
  have hEval (c : I→ℝ) (hc : ∀ k,c k∈Icc (0:ℝ) 1)
      (hS : InMeasureSolidHull P p m (Sw c)) :
      ((@D.map ((E (Sw c)).restrict A) (letI := hE.finite _ hS; inferInstance)).map p).real W
        = (∫ x in W,∑ k∈J,F k (x,c k) ∂m) := by
    let l := fun k=>ENNReal.ofReal (c k) • r k
    have hrl (k : I) : InMeasureSolidHull P p m (r k) :=
      ⟨(hr k).1,(hr k).2.le.trans Measure.restrict_le_self⟩
    have hli (k : I) : InMeasureSolidHull P p m (l k) :=
      (hrl k).downward hp (hscaleL _ (hc k).2 _)
    have hFli (k : I) : IsFiniteMeasure (E (l k)) := hE.finite _ (hli k)
    have hN : E (Sw c)=∑ k∈J,E (l k) :=
      odds_physical_supported_finset_add hE J l C (fun k _=>hC k)
        (fun k _=>(Measure.absolutelyContinuous_of_le (hscaleL _ (hc k).2 _)) (hrC k))
        (fun k _ q _ hn=>hD hn) hS
    have hCon {α β : Measure Ω} [IsFiniteMeasure α] [IsFiniteMeasure β] (he : α=β) :
        D.map (α.restrict A)=D.map (β.restrict A) := by subst β; rfl
    letI := hE.finite _ hS
    letI := odds_finite_input_laws J (fun k=>E (l k)) hFli
    rw [hCon hN,odds_decoded_readout_real_sum D hp J _ hFli (fun k=>hMem _ (hli k))]
    have hfI (k : I) : IntegrableOn (fun x=>F k (x,c k)) W m :=
      (threshold_real_bounded_integrable m ((hF k).comp (measurable_id.prodMk measurable_const))
        (fun x=>hF01 k (x,c k))).integrableOn
    rw [integral_finsetSum J (fun k _=>hfI k)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hRead k (c k) W hW]
    unfold oddsPhysicalRowReadout
    have hWeight : oddsPhysicalRowWeight p (r k) (fun _=>c k)=l k :=
      odds_physicalRowWeight_const p (r k) (hc k)
    have hwgt := congrArg E hWeight
    have hSame := @hCon _ _ (hE.finite _ ((hrl k).downward hp
      (oddsPhysicalRowWeight_le p (r k) (fun _=>c k)))) (hFli k) hwgt
    rw [hSame]
  letI := hE.finite u hu
  letI := hE.finite w hw
  have hA' : D.map ((a.toNNReal • E u).restrict A)=a.toNNReal • D.map ((E u).restrict A) := by
    have hCon {α β : Measure Ω} [IsFiniteMeasure α] [IsFiniteMeasure β] (he : α=β) :
        D.map α=D.map β := by subst β; rfl
    exact (hCon (Measure.restrict_smul a.toNNReal (E u) A)).trans (D.smul _ _)
  have hE1 := hEval q hq0 hu
  have hE2 := hEval q' hq1 hw
  change abs (((D.map ((a.toNNReal • E u).restrict A)).map p).real W-
    ((D.map ((E w).restrict A)).map p).real W)≤_ at H
  rw [hA',Measure.map_smul _ hp.aemeasurable,finite_real_scalar,Real.coe_toNNReal a ha0.le,
    hE1,hE2,←integral_const_mul] at H
  have hFInt (w' : I→ℝ) (k : I) : IntegrableOn (fun x=>F k (x,w' k)) W m :=
    (threshold_real_bounded_integrable m ((hF k).comp (measurable_id.prodMk measurable_const))
      (fun x=>hF01 k (x,w' k))).integrableOn
  have hSumInt (w' : I→ℝ) : IntegrableOn (fun x=>∑ k∈J,F k (x,w' k)) W m :=
    integrable_finsetSum J (fun k _=>hFInt w' k)
  rw [←integral_sub ((hSumInt q).const_mul a) (hSumInt q')] at H
  convert H using 3
  funext x
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k hk=>by simp [q,q',hk,a]

#print axioms odds_finite_scalar_group_integrated_cap
end FiniteScalarOddsCap


open TopologicalSpace


theorem odds_local_test_inequalities_common_ae
    {B Z : Type*} [MeasurableSpace B] [TopologicalSpace Z] [SeparableSpace Z] [Nonempty Z]
    (m : Measure B) [IsFiniteMeasure m] (σ : Measure ℝ) [IsFiniteMeasure σ]
    (F : Z→B×ℝ→ℝ) (U : B×ℝ→ℝ) (hF : ∀ z,Measurable (F z)) (hU : Measurable U)
    (hC : ∀ x,Continuous (fun z=>F z x))
    (hFi : ∀ z t,Integrable (fun b=>F z (b,t)) m)
    (hUi : ∀ t,Integrable (fun b=>U (b,t)) m)
    (h : ∀ z t W,MeasurableSet W →
      abs (∫ b in W,F z (b,t) ∂m)≤∫ b in W,U (b,t) ∂m) :
    (∀ t,∀ᵐ b ∂m,∀ z,abs (F z (b,t))≤U (b,t)) ∧
      ∀ᵐ b ∂m,∀ᵐ t ∂σ,∀ z,abs (F z (b,t))≤U (b,t) := by
  obtain ⟨q,hq⟩ := exists_dense_seq Z
  have hEquiv (x : B×ℝ) : (∀ z,abs (F z x)≤U x) ↔ ∀ n,abs (F (q n) x)≤U x := by
    refine ⟨fun h n=>h (q n),fun hh z=>?_⟩
    have hCl : IsClosed {z | abs (F z x)≤U x} :=
      isClosed_le (continuous_abs.comp (hC x)) continuous_const
    exact closure_minimal (range_subset_iff.mpr hh) hCl (hq z)
  have hFixed (z : Z) (t : ℝ) : ∀ᵐ b ∂m,abs (F z (b,t))≤U (b,t) := by
    have h₁ : (fun b=>F z (b,t)) ≤ᵐ[m] (fun b=>U (b,t)) :=
      ae_le_of_forall_setIntegral_le (hFi z t) (hUi t) (fun W hW _=>
        (le_abs_self _).trans (h z t W hW))
    have h₂ : (fun b=>-F z (b,t)) ≤ᵐ[m] (fun b=>U (b,t)) := by
      apply ae_le_of_forall_setIntegral_le (hFi z t).neg (hUi t)
      intro W hW _
      change (∫ x in W,-F z (x,t) ∂m)≤_
      rw [integral_neg]
      exact (neg_le_abs _).trans (h z t W hW)
    filter_upwards [h₁,h₂] with b h₁ h₂
    exact abs_le.mpr ⟨by linarith, h₁⟩
  have hAt (t : ℝ) : ∀ᵐ b ∂m,∀ z,abs (F z (b,t))≤U (b,t) := by
    filter_upwards [ae_all_iff.mpr (fun n=>hFixed (q n) t)] with b hb
    exact (hEquiv (b,t)).2 hb
  have hMeas : MeasurableSet {x : B×ℝ | ∀ z,abs (F z x)≤U x} := by
    have he : {x : B×ℝ | ∀ z,abs (F z x)≤U x}=
        ⋂ n : ℕ,{x | abs (F (q n) x)≤U x} := by
      ext x
      simpa only [mem_iInter,mem_ofPred_eq] using hEquiv x
    rw [he]
    exact MeasurableSet.iInter (fun n=>measurableSet_le (continuous_abs.measurable.comp (hF _)) hU)
  exact ⟨hAt,(Measure.ae_ae_comm hMeas).2 (ae_of_all _ hAt)⟩

theorem odds_abs_finite_sum_from_all_subsums {I : Type*} (J : Finset I) (F : I→ℝ) (b : ℝ)
    (h : ∀ S⊆J,abs (∑ k∈S,F k)≤b) : (∑ k∈J,abs (F k))≤2*b := by
  classical
  let U := J.filter (fun k=>0≤F k)
  let V := J.filter (fun k=>¬ 0≤F k)
  have hu := (le_abs_self _).trans (h U (Finset.filter_subset _ _))
  have hv := (neg_le_abs _).trans (h V (Finset.filter_subset _ _))
  have hn (k : I) : abs (F k)=(if 0≤F k then F k else 0)-
      (if ¬0≤F k then F k else 0) := by
    by_cases hk : 0≤F k
    · simp [abs_of_nonneg hk,hk]
    · simp [abs_of_nonpos (le_of_not_ge hk),hk]
  simp only [hn,Finset.sum_sub_distrib,←Finset.sum_filter]
  linarith

#print axioms odds_local_test_inequalities_common_ae
#print axioms odds_abs_finite_sum_from_all_subsums

section GroupScalarLocality
variable {B I : Type*} [MeasurableSpace B] [Fintype I]

theorem odds_pointwise_group_local_from_test
    (m : Measure B) [IsFiniteMeasure m] (σ : Measure ℝ) [IsFiniteMeasure σ]
    (F : I→B×ℝ→ℝ) (g : B×ℝ→ℝ) (J : Finset I)
    (hF : ∀ k,Measurable (F k)) (hG : Measurable g)
    (hF01 : ∀ k x,F k x∈Icc (0:ℝ) 1) (hG01 : ∀ x,g x∈Icc (0:ℝ) 1)
    (hC : ∀ k b,Continuous (fun v=>F k (b,v)))
    (hTest : ∀ (t : ℝ),0≤t→∀ v : I→ℝ,(∀ k,0≤v k)→(∑ k∈J,v k)≤1→
      ∀ W : Set B,MeasurableSet W →
        abs (∫ x in W,∑ k∈J,((Real.exp t)*F k (x,v k/Real.exp t)-F k (x,v k)) ∂m)
          ≤(1+Real.exp t)*(∫ x in W,g (x,t) ∂m)) :
    (∀ t,0≤t→∀ᵐ x ∂m,∀ v : I→ℝ,(∀ k,0≤v k)→(∑ k∈J,v k)≤1→
      abs (∑ k∈J,((Real.exp t)*F k (x,v k/Real.exp t)-F k (x,v k)))≤(1+Real.exp t)*g (x,t))
    ∧ ∀ᵐ x ∂m,∀ᵐ t ∂σ,0≤t→∀ v : I→ℝ,(∀ k,0≤v k)→(∑ k∈J,v k)≤1→
      abs (∑ k∈J,((Real.exp t)*F k (x,v k/Real.exp t)-F k (x,v k)))≤(1+Real.exp t)*g (x,t) := by
  classical
  let Z := {v : I→ℝ // (∀ k,0≤v k) ∧ (∑ k∈J,v k)≤1}
  let _ : Nonempty Z := ⟨⟨fun _=>0,by simp⟩⟩
  let h (x : B×ℝ) := 1+Real.exp x.2
  let H (z : Z) (x : B×ℝ) :=
    if 0≤x.2 then ∑ k∈J,((Real.exp x.2)*F k (x.1,z.val k/Real.exp x.2)-F k (x.1,z.val k))
    else 0
  let U (x : B×ℝ) := if 0≤x.2 then h x*g x else 0
  have hM : MeasurableSet {x : B×ℝ | 0≤x.2} := measurableSet_le measurable_const measurable_snd
  have hExp : Measurable (fun x : B×ℝ=>Real.exp x.2) := Real.continuous_exp.measurable.comp measurable_snd
  have hUm : Measurable U := Measurable.ite hM ((measurable_const.add hExp).mul hG) measurable_const
  have hHm (z : Z) : Measurable (H z) := by
    apply Measurable.ite hM _ measurable_const
    apply Finset.measurable_sum
    intro k hk
    apply Measurable.sub
    · exact hExp.mul ((hF k).comp (measurable_fst.prodMk (measurable_const.div hExp)))
    · exact (hF k).comp (measurable_fst.prodMk measurable_const)
  have hHc (x : B×ℝ) : Continuous (fun z=>H z x) := by
    by_cases ht : 0≤x.2
    · simp only [H,ht,ite_true]
      apply continuous_finsetSum _ _
      intro k hk
      have htK : Continuous (fun z : Z=>z.val k) := (continuous_apply k).comp continuous_subtype_val
      exact (continuous_const.mul ((hC k x.1).comp (htK.div_const _))).sub ((hC k x.1).comp htK)
    · simp only [H,ht,ite_false]
      exact continuous_const
  have hFint (k : I) (t : ℝ) : Integrable (fun b=>F k (b,t)) m :=
    Integrable.of_bound ((hF k).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
      (ae_of_all _ fun b=>by rw [Real.norm_of_nonneg (hF01 k (b,t)).1]; exact (hF01 k (b,t)).2)
  have hHi (z : Z) (t : ℝ) : Integrable (fun b=>H z (b,t)) m := by
    by_cases ht : 0≤t
    · simp only [H,ht,ite_true]
      exact integrable_finsetSum J (fun k _=>((hFint k (z.val k/Real.exp t)).const_mul _).sub
        (hFint k (z.val k)))
    · simp only [H,ht,ite_false]
      exact integrable_zero _ _ _
  have hUi (t : ℝ) : Integrable (fun b=>U (b,t)) m := by
    by_cases ht : 0≤t
    · simp only [U,h,ht,ite_true]
      apply Integrable.const_mul
      exact Integrable.of_bound (hG.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable 1
        (ae_of_all _ fun b=>by rw [Real.norm_of_nonneg (hG01 (b,t)).1]; exact (hG01 (b,t)).2)
    · simp only [U,ht,ite_false]
      exact integrable_zero _ _ _
  have hT (z : Z) (t : ℝ) (W : Set B) (hW : MeasurableSet W) :
      abs (∫ b in W,H z (b,t) ∂m)≤∫ b in W,U (b,t) ∂m := by
    by_cases ht : 0≤t
    · simpa only [H,U,h,ht,ite_true,integral_const_mul] using hTest t ht z.val z.2.1 z.2.2 W hW
    · simp [H,U,ht]
  obtain ⟨hFixed,hJoint⟩ := odds_local_test_inequalities_common_ae m σ H U hHm hUm hHc hHi hUi hT
  refine ⟨?_,?_⟩
  · intro t ht
    filter_upwards [hFixed t] with b hb v hv hv'
    simpa only [H,U,h,ht,ite_true] using hb ⟨v, hv,hv'⟩
  · filter_upwards [hJoint] with b hb
    filter_upwards [hb] with t hT ht v hv hv'
    simpa only [H,U,h,ht,ite_true] using hT ⟨v,hv,hv'⟩

#print axioms odds_pointwise_group_local_from_test
end GroupScalarLocality


section AllFiniteOddsGroups
variable {I : Type*} [Fintype I]

theorem odds_absolute_groups_from_proper_groups (i j : I) (hij : i≠j)
    (F : I→ℝ) {e : ℝ} (he : 0≤e) (J : Finset I)
    (h : ∀ S⊆J,(∃ k,k∉S)→abs (∑ k∈S,F k)≤e) :
    (∑ k∈J,abs (F k))≤4*e := by
  classical
  have h2 (S : Finset I) (hS : S⊆J) : abs (∑ k∈S,F k)≤2*e := by
    by_cases hProper : ∃ k,k∉S
    · exact (h S hS hProper).trans (by linarith)
    have hi : i∈S := by
      by_contra hi
      exact hProper ⟨i,hi⟩
    have hErase := h (S.erase i) ((Finset.erase_subset _ _).trans hS)
      ⟨i,Finset.notMem_erase i S⟩
    have hOne := h ({i}:Finset I) (fun k hk=>(Finset.mem_singleton.mp hk).symm ▸ hS hi)
      ⟨j,fun h=>hij (Finset.mem_singleton.mp h).symm⟩
    rw [Finset.sum_singleton] at hOne
    rw [←Finset.sum_erase_add _ _ hi]
    exact (abs_add_le _ _).trans (by linarith)
  have hh := odds_abs_finite_sum_from_all_subsums J F (2*e) h2
  linarith

#print axioms odds_absolute_groups_from_proper_groups
end AllFiniteOddsGroups


section AllFiniteLocalGroups
variable {I B : Type*} [Fintype I] [MeasurableSpace B]

theorem odds_actual_finite_readouts_all_group_caps
    (i j : I) (hij : i≠j)
    (m : Measure B) [IsFiniteMeasure m] (σ : Measure ℝ) [IsFiniteMeasure σ]
    (F : I→B×ℝ→ℝ) (g : B×ℝ→ℝ)
    (hF : ∀ k,Measurable (F k)) (hG : Measurable g)
    (hF01 : ∀ k x,F k x∈Icc (0:ℝ) 1) (hG01 : ∀ x,g x∈Icc (0:ℝ) 1)
    (hC : ∀ k b,Continuous (fun v=>F k (b,v)))
    (hTest : ∀ J : Finset I,(∃ i,i∉J)→∀ (t : ℝ),0≤t→∀ v : I→ℝ,
      (∀ k,0≤v k)→(∑ k∈J,v k)≤1→∀ W : Set B,MeasurableSet W →
        abs (∫ x in W,∑ k∈J,((Real.exp t)*F k (x,v k/Real.exp t)-F k (x,v k)) ∂m)
          ≤(1+Real.exp t)*(∫ x in W,g (x,t) ∂m)) :
    let Bnd := fun (x : B) (t : ℝ)=>4*((1+Real.exp t)*g (x,t))
    let OK := fun (x : B) (t : ℝ)=>∀ J : Finset I,∀ v : I→ℝ,(∀ k∈J,0≤v k)→(∑ k∈J,v k)≤1→
      (∑ k∈J,abs ((Real.exp t)*F k (x,v k*Real.exp (-t))-F k (x,v k)))≤Bnd x t
    (∀ t,0≤t→∀ᵐ x ∂m,OK x t) ∧ ∀ᵐ x ∂m,∀ᵐ t ∂σ,0≤t→OK x t := by
  classical
  dsimp only
  let K := {J : Finset I // ∃ i,i∉J}
  have hEntry (S : K) := odds_pointwise_group_local_from_test m σ F g S.val hF hG hF01 hG01 hC
    (hTest S.val S.2)
  let Good := fun (x : B) (t : ℝ)=>∀ S : K,∀ v : I→ℝ,(∀ k,0≤v k)→(∑ k∈S.val,v k)≤1→
      abs (∑ k∈S.val,((Real.exp t)*F k (x,v k/Real.exp t)-F k (x,v k)))≤(1+Real.exp t)*g (x,t)
  have hBridge (x : B) (t : ℝ) (hx : Good x t) (J : Finset I) (v : I→ℝ)
      (hv : ∀ k∈J,0≤v k) (hSum : (∑ k∈J,v k)≤1) :
      (∑ k∈J,abs ((Real.exp t)*F k (x,v k*Real.exp (-t))-F k (x,v k)))
        ≤4*((1+Real.exp t)*g (x,t)) := by
    apply odds_absolute_groups_from_proper_groups i j hij _ (mul_nonneg (by positivity) (hG01 _).1)
    intro S hSJ hProper
    let w := fun k=>if k∈J then v k else 0
    have hw (k : I) : 0≤w k := by
      by_cases hk : k∈J
      · simpa [w,hk] using hv k hk
      · simp [w,hk]
    have hEq : (∑ k∈S,w k)=∑ k∈S,v k :=
      Finset.sum_congr rfl fun k hk=>ite_eq_left (hSJ hk)
    have hW : (∑ k∈S,w k)≤1 := by
      rw [hEq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hSJ (fun k hk _=>hv k hk)).trans hSum
    have hP := hx ⟨S,hProper⟩ w hw hW
    rw [Real.exp_neg]
    have hE : (∑ k∈S, (Real.exp t*F k (x,v k*(Real.exp t)⁻¹)-F k (x,v k)))=
        ∑ k∈S,(Real.exp t*F k (x,w k/Real.exp t)-F k (x,w k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [show w k=v k from ite_eq_left (hSJ hk),div_eq_mul_inv]
    rw [hE]
    exact hP
  refine ⟨?_,?_⟩
  · intro t ht
    have h : ∀ᵐ x ∂m,Good x t := ae_all_iff.2 fun S=> (hEntry S).1 t ht
    exact h.mono fun x h=>hBridge x t h
  · have hh := ae_all_iff.2 (fun S : K=>(hEntry S).2)
    filter_upwards [hh] with x hx
    have h := ae_all_iff.2 hx
    filter_upwards [h] with t ht ht0
    exact hBridge x t (fun S=>ht S ht0)

#print axioms odds_actual_finite_readouts_all_group_caps
end AllFiniteLocalGroups


section ActualFiniteOddsProfiles
open scoped BigOperators
variable {X B Ω Y I : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
variable [Fintype I]
variable {P : Y→Measure X} {T : Y→Measure Ω}
variable [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
variable {p : X→B} {m : Measure B} [IsFiniteMeasure m]

omit [IsFiniteMeasure m] in
theorem odds_row_singular_to_other_and_off_base (hp : Measurable p) {V : Set B}
    (hV : MeasurableSet V) {r s e : Measure X}
    (hr : r.map p=m.restrict V) {U C : Set X} (hU : MeasurableSet U) (hDis : Disjoint U C)
    (hrU : r Uᶜ=0) (hsC : s Cᶜ=0) :
    r⟂ₘ(e.restrict (p ⁻¹' Vᶜ)+s) := by
  apply (Measure.MutuallySingular.add_right_iff).2
  have hP : r (p ⁻¹' Vᶜ)=0 := by
    rw [←Measure.map_apply hp hV.compl,hr,Measure.restrict_apply hV.compl,compl_inter_self,measure_empty]
  refine ⟨⟨p ⁻¹' Vᶜ,hp hV.compl,hP,?_⟩,⟨Uᶜ,hU.compl,hrU,?_⟩⟩
  · rw [Measure.restrict_apply (hp hV.compl).compl,compl_inter_self,measure_empty]
  · rw [compl_compl]
    exact le_antisymm ((measure_mono (disjoint_left.mp hDis)).trans_eq hsC) zero_le

theorem odds_finite_physical_profiles_with_caps
    (hp : Measurable p) (hP : ∀ i,(P i).map p=m) (hFull : GeneratedCompleteLiftFamily P p m)
    (D : PositiveBandArrow T P) (hRow : ∀ i,D.map (T i)=P i)
    (E : Measure X→Measure Ω) (hE : OddsPhysicalSublawArithmetic (InMeasureSolidHull P p m) E)
    (hERow : ∀ i,E (P i)=T i)
    (hRec : ∀ ξ (hξ : InMeasureSolidHull P p m ξ),@D.map (E ξ) (hE.finite ξ hξ)=ξ)
    (hMem : ∀ ξ,InMeasureSolidHull P p m ξ→CountablyGeneratedAC T (E ξ))
    (base : Y) {V : Set B} (hV : MeasurableSet V)
    (r : I→Measure X) (hr : ∀ i,PartialAvailableRow P p m V (r i))
    (C : I→Set X) (hC : ∀ i,MeasurableSet (C i)) (hrC : ∀ i,r i (C i)ᶜ=0)
    (hD : Pairwise (Disjoint on C)) (i₀ i₁ : I) (hne : i₀≠i₁)
    (A : Set Ω) (hA : MeasurableSet A)
    (σ : Measure ℝ) [IsFiniteMeasure σ]
    (g : B×ℝ→ℝ) (hg : Measurable g) (hg01 : ∀ z,g z∈Icc (0:ℝ) 1)
    (hGain : ∀ i j t W,MeasurableSet W →
      (physicalOddsFamilyGain (p:=p) D t i j).real W≤(∫ x in W,g (x,t) ∂m)) :
    ∃ F : I→B×ℝ→ℝ,(∀ k,Measurable (F k)) ∧ (∀ k z,F k z∈Icc (0:ℝ) 1) ∧
      (∀ k x,LipschitzWith 1 (fun v=>F k (x,v))) ∧
      (∀ᵐ x ∂m,∀ k v,v∈Icc (0:ℝ) 1→F k (x,v)∈Icc (0:ℝ) v) ∧
      (∀ k (v : B→ℝ),Measurable v→∀ W : Set B,MeasurableSet W →
        (∫ x in W,F k (x,v x) ∂m)=
          (oddsPhysicalRowReadout p (r k) D E (fun ξ hξ=>hE.finite ξ
            ((show InMeasureSolidHull P p m (r k) from
              ⟨(hr k).1,(hr k).2.le.trans Measure.restrict_le_self⟩).downward hp hξ)) A v).real W) ∧
      let OK := fun (x : B) (t : ℝ)=>∀ J : Finset I,∀ v : I→ℝ,(∀ k∈J,0≤v k)→(∑ k∈J,v k)≤1→
        (∑ k∈J,abs ((Real.exp t)*F k (x,v k*Real.exp (-t))-F k (x,v k)))
          ≤4*((1+Real.exp t)*g (x,t))
      (∀ t,0≤t→∀ᵐ x ∂m,OK x t) ∧ ∀ᵐ x ∂m,∀ᵐ t ∂σ,0≤t→OK x t := by
  have hR (k : I) : InMeasureSolidHull P p m (r k) :=
    ⟨(hr k).1,(hr k).2.le.trans Measure.restrict_le_self⟩
  letI (k : I) : IsFiniteMeasure (r k) := measure_solidHull_finite hp (hR k).2
  have hh (k : I) := odds_physical_row_event_profile p hp (r k) m (hR k).2 D E
    (fun ξ hξ=>hE.finite ξ ((hR k).downward hp hξ))
    (fun ξ hξ=>hRec ξ ((hR k).downward hp hξ))
    (fun hζ hξ=>hE.mono ((hR k).downward hp hζ) hξ) A hA
  choose F hF h01 hL hRead using hh
  have hTest (J : Finset I) (hJ : ∃ i,i∉J) (t : ℝ) (ht : 0≤t) (v : I→ℝ)
      (hv : ∀ k,0≤v k) (hSum : (∑ k∈J,v k)≤1) (W : Set B) (hW : MeasurableSet W) :
        abs (∫ x in W,∑ k∈J,((Real.exp t)*F k (x,v k/Real.exp t)-F k (x,v k)) ∂m)
          ≤(1+Real.exp t)*(∫ x in W,g (x,t) ∂m) := by
    obtain ⟨s,hs⟩ := hJ
    have hsD (k : I) (hk : k∈J) : r k⟂ₘ((P base).restrict (p ⁻¹' Vᶜ)+r s) :=
      odds_row_singular_to_other_and_off_base hp hV (hr k).2 (hC k)
        (hD (show k≠s from fun he=>hs (he ▸ hk))) (hrC k) (hrC s)
    obtain ⟨i,j,hi⟩ := odds_finite_scalar_group_integrated_cap hp hP hFull D hRow E hE hERow hRec hMem
      base hV r hr C hC hrC hD J (r s) (hr s) hsD A hA F hF h01
      (fun k θ W hW=>hRead k (fun _=>θ) measurable_const W hW) t ht v hv hSum
    exact (hi W hW).trans (mul_le_mul_of_nonneg_left (hGain i j t W hW) (by positivity))
  have hZ (k : I) : ∀ᵐ x ∂m,F k (x,0)=0 := by
    have hv0 : (∫ x,F k (x,0) ∂m)=0 := by
      rw [←Measure.restrict_univ (μ:=m),hRead k (fun _=>0) measurable_const _ MeasurableSet.univ]
      have hW : oddsPhysicalRowWeight p (r k) (fun _=>0)=0 := by
        rw [odds_physicalRowWeight_const p (r k) ⟨le_rfl,zero_le_one⟩,ENNReal.ofReal_zero,zero_smul]
      unfold oddsPhysicalRowReadout
      have hc {u v : Measure Ω} [IsFiniteMeasure u] [IsFiniteMeasure v] (he : u=v) :
          D.map (u.restrict A)=D.map (v.restrict A) := by subst v; rfl
      letI := hE.finite _ ((hR k).downward hp (oddsPhysicalRowWeight_le p (r k) (fun _=>0)))
      have he : E (oddsPhysicalRowWeight p (r k) (fun _=>0))=0 :=
        (congrArg E hW).trans (odds_arithmetic_zero hE)
      have hDC {u v : Measure Ω} [IsFiniteMeasure u] [IsFiniteMeasure v] (hh : u=v) : D.map u=D.map v := by
        subst v; rfl
      have hZero : D.map ((0 : Measure Ω).restrict A)=0 :=
        (hDC (Measure.restrict_zero A)).trans D.zero
      rw [hc he,hZero,Measure.map_zero,measureReal_def]
      simp
    have hInt := threshold_real_bounded_integrable m
      ((hF k).comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : B=>(0:ℝ)))))
      (fun x=>h01 k (x,0))
    exact (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x=>(h01 k (x,0)).1) hInt).mp hv0
  have hFV : ∀ᵐ x ∂m,∀ k v,v∈Icc (0:ℝ) 1→F k (x,v)∈Icc (0:ℝ) v := by
    filter_upwards [ae_all_iff.mpr hZ] with x hx k v hv
    refine ⟨(h01 k (x,v)).1,?_⟩
    have h := (hL k x).dist_le_mul v 0
    simp only [Real.dist_eq,hx k,sub_zero,NNReal.coe_one,one_mul,abs_of_nonneg hv.1] at h
    exact (le_abs_self _).trans h
  exact ⟨F,hF,h01,hL,hFV,hRead,odds_actual_finite_readouts_all_group_caps i₀ i₁ hne
    m σ F g hF hg h01 hg01 (fun k x=>(hL k x).continuous) hTest⟩

#print axioms odds_finite_physical_profiles_with_caps
end ActualFiniteOddsProfiles

theorem odds_profiles_eq_of_rational_readouts
    {B : Type*} [MeasurableSpace B] (μ : Measure B) [IsFiniteMeasure μ]
    (F G : B×ℝ→ℝ)
    (hF : ∀ x,Continuous (fun t=>F (x,t))) (hG : ∀ x,Continuous (fun t=>G (x,t)))
    (hFi : ∀ q : ℚ,Integrable (fun x=>F (x,q)) μ)
    (hGi : ∀ q : ℚ,Integrable (fun x=>G (x,q)) μ)
    (hRead : ∀ (q : ℚ) (W : Set B),MeasurableSet W →
      (∫ x in W,F (x,q) ∂μ)=∫ x in W,G (x,q) ∂μ) :
    ∀ᵐ x ∂μ,∀ t,F (x,t)=G (x,t) := by
  have hEq (q : ℚ) : (fun x=>F (x,q))=ᵐ[μ] (fun x=>G (x,q)) :=
    ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
      (fun W _ _=>(hFi q).integrableOn) (fun W _ _=>(hGi q).integrableOn)
      (fun W hW _=>hRead q W hW)
  filter_upwards [ae_all_iff.2 hEq] with x hx t
  have hC : IsClosed {r : ℝ | F (x,r)=G (x,r)} := isClosed_eq (hF x) (hG x)
  exact closure_minimal (range_subset_iff.mpr hx) hC (Rat.denseRange_cast t)

theorem odds_half_totalVariation_of_all_events {Ω : Type*} [MeasurableSpace Ω]
    (u v : Measure Ω) [IsFiniteMeasure u] [IsFiniteMeasure v] (hMass : u univ=v univ)
    (C : ℝ) (h : ∀ A : Set Ω,MeasurableSet A→abs (u.real A-v.real A)≤C) :
    (u.toSignedMeasure-v.toSignedMeasure).totalVariation.real univ/2≤C := by
  let z := u.toSignedMeasure-v.toSignedMeasure
  let J := z.toJordanDecomposition
  have hz : z=J.posPart.toSignedMeasure-J.negPart.toSignedMeasure :=
    z.toSignedMeasure_toJordanDecomposition.symm
  obtain ⟨A,hA,hAp,hAn⟩ := J.mutuallySingular
  have hAn' : J.negPart A=J.negPart univ := by
    have hh := measure_add_measure_compl (μ:=J.negPart) hA
    rwa [hAn,add_zero] at hh
  have hUniv : J.posPart.real univ=J.negPart.real univ := by
    have he := congrArg (fun s : SignedMeasure Ω=>s univ) hz
    dsimp [z] at he
    rw [_root_.sub_apply,_root_.sub_apply,Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      Measure.toSignedMeasure_apply_measurable MeasurableSet.univ] at he
    unfold Measure.real at he
    rw [hMass,sub_self] at he
    unfold Measure.real
    linarith
  have hh := congrArg (fun s : SignedMeasure Ω=>s A) hz
  dsimp [z] at hh
  rw [_root_.sub_apply,_root_.sub_apply,Measure.toSignedMeasure_apply_measurable hA,
    Measure.toSignedMeasure_apply_measurable hA,Measure.toSignedMeasure_apply_measurable hA,
    Measure.toSignedMeasure_apply_measurable hA] at hh
  have hh' : u.real A-v.real A=-(J.negPart.real univ) := by
    unfold Measure.real at hh ⊢
    simpa only [hAp,hAn',ENNReal.toReal_zero,zero_sub] using hh
  have ha := h A hA
  rw [hh',abs_neg,abs_of_nonneg measureReal_nonneg] at ha
  change (J.posPart+J.negPart).real univ/2≤C
  rw [measureReal_add_apply,hUniv]
  linarith

#print axioms odds_profiles_eq_of_rational_readouts
#print axioms odds_half_totalVariation_of_all_events


section ActualAffineOddsProfiles
variable {X B Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure X} {T : Y→Measure Ω}

omit [MeasurableSpace B] in
theorem oddsPhysicalRowWeight_const_clamp (p : X→B) (r : Measure X) (t : ℝ) :
    oddsPhysicalRowWeight p r (fun _=>t)=(oddsRowClamp t).toNNReal • r := by
  unfold oddsPhysicalRowWeight
  rw [withDensity_const]
  rfl

theorem odds_affine_principal_weight_readout
    {p : X→B} (hp : Measurable p) (μ : Measure B) [IsFiniteMeasure μ]
    (r : Measure X) [IsFiniteMeasure r] (hr : r.map p≤μ)
    (hrG : CountablyGeneratedAC P r)
    (D : PositiveBandArrow T P) (J : PositiveBandArrow P T)
    (hRec : ∀ ξ [IsFiniteMeasure ξ] (hξ : CountablyGeneratedAC P ξ),
        @D.map (J.map ξ) (J.finite ξ hξ)=ξ)
    (A : Set Ω) (hA : MeasurableSet A)
    (f : B→ℝ) (hf : Measurable f) (hf01 : ∀ x,f x∈Icc (0:ℝ) 1)
    (hUnit : ∀ W : Set B,MeasurableSet W →
      (∫ x in W,f x ∂μ)=((@D.map ((J.map r).restrict A)
        (letI := J.finite r hrG; inferInstance)).map p).real W)
    (u : B→ℝ) (hu : Measurable u) (hu01 : ∀ x,u x∈Icc (0:ℝ) 1)
    (W : Set B) (hW : MeasurableSet W) :
    let V := oddsPhysicalRowWeight p r u
    ((@D.map ((@J.map V (isFiniteMeasure_of_le r (oddsPhysicalRowWeight_le p r u))).restrict A)
      (letI := isFiniteMeasure_of_le r (oddsPhysicalRowWeight_le p r u)
       letI := J.finite V (hrG.mono (oddsPhysicalRowWeight_le p r u))
       inferInstance)).map p).real W=∫ x in W,u x*f x ∂μ := by
  classical
  dsimp only
  let E' (ξ : Measure X) : Measure Ω := if h : IsFiniteMeasure ξ then @J.map ξ h else 0
  have hJ' (ξ : Measure X) [IsFiniteMeasure ξ] : E' ξ=J.map ξ := by simp [E',show IsFiniteMeasure ξ from inferInstance]
  have hFin (ξ : Measure X) (hξ : ξ≤r) : IsFiniteMeasure (E' ξ) := by
    letI := isFiniteMeasure_of_le r hξ
    rw [hJ']
    exact J.finite ξ (hrG.mono hξ)
  have hDcong {α β : Measure Ω} [IsFiniteMeasure α] [IsFiniteMeasure β] (h : α=β) :
      D.map α=D.map β := by subst β; rfl
  have hJcong {α β : Measure X} [IsFiniteMeasure α] [IsFiniteMeasure β] (h : α=β) :
      J.map α=J.map β := by subst β; rfl
  have hInv (ξ : Measure X) (hξ : ξ≤r) : @D.map (E' ξ) (hFin ξ hξ)=ξ := by
    letI := isFiniteMeasure_of_le r hξ
    letI := hFin ξ hξ
    letI := J.finite ξ (hrG.mono hξ)
    exact (hDcong (hJ' ξ)).trans (hRec ξ (hrG.mono hξ))
  have hMono {α β : Measure X} (hβ : β≤r) (hα : α≤β) : E' α≤E' β := by
    letI := isFiniteMeasure_of_le r hβ
    letI := isFiniteMeasure_of_le r (hα.trans hβ)
    rw [hJ',hJ']
    exact J.le_map hα
  obtain ⟨K,hK,hK01,hKL,hEv⟩ := odds_physical_row_event_profile p hp r μ hr D E' hFin hInv hMono A hA
  let G := fun z : B×ℝ => oddsRowClamp z.2*f z.1
  have hCm (t : ℝ) (W : Set B) (hW : MeasurableSet W) :
      (∫ x in W,K (x,t) ∂μ)=∫ x in W,G (x,t) ∂μ := by
    rw [hEv (fun _=>t) measurable_const _ hW]
    have he : E' (oddsPhysicalRowWeight p r (fun _=>t))=(oddsRowClamp t).toNNReal • J.map r := by
      letI := isFiniteMeasure_of_le r (oddsPhysicalRowWeight_le p r (fun _=>t))
      exact (hJ' _).trans ((hJcong (oddsPhysicalRowWeight_const_clamp p r t)).trans (J.smul _ _))
    letI := J.finite r hrG
    letI := hFin _ (oddsPhysicalRowWeight_le p r (fun _=>t))
    unfold oddsPhysicalRowReadout
    rw [hDcong (congrArg (fun ξ : Measure Ω=>ξ.restrict A) he),
      hDcong (Measure.restrict_smul (oddsRowClamp t).toNNReal (J.map r) A),
      D.smul,Measure.map_smul _ hp.aemeasurable,
      finite_real_scalar,Real.coe_toNNReal _ (oddsRowClamp_mem t).1,
      ←hUnit W hW]
    change _ = ∫ x in W,oddsRowClamp t*f x ∂μ
    rw [integral_const_mul]
  have hEq := odds_profiles_eq_of_rational_readouts μ K G (fun x=>(hKL x).continuous)
    (fun x=>by
      change Continuous (fun t=>oddsRowClamp t*f x)
      exact oddsRowClamp_lip.continuous.mul continuous_const)
    (fun q=>threshold_real_bounded_integrable μ
      (hK.comp (measurable_id.prodMk measurable_const)) (fun x=>hK01 (x,q)))
    (fun q=>(threshold_real_bounded_integrable μ hf hf01).const_mul (oddsRowClamp q))
    (fun q W hW=>hCm q W hW)
  have hAE : (fun x=>K (x,u x))=ᵐ[μ] fun x=>u x*f x := by
    filter_upwards [hEq] with x hx
    rw [hx]
    change oddsRowClamp (u x)*f x=_
    simp [oddsRowClamp,max_eq_left (hu01 x).1,min_eq_left (hu01 x).2]
  letI := isFiniteMeasure_of_le r (oddsPhysicalRowWeight_le p r u)
  letI := hFin _ (oddsPhysicalRowWeight_le p r u)
  letI := J.finite (oddsPhysicalRowWeight p r u) (hrG.mono (oddsPhysicalRowWeight_le p r u))
  have hM := hDcong (congrArg (fun ξ : Measure Ω=>ξ.restrict A) (hJ' (oddsPhysicalRowWeight p r u)))
  have hI := hEv u hu W hW
  unfold oddsPhysicalRowReadout at hI
  rw [hM] at hI
  exact hI.symm.trans (integral_congr_ae (ae_restrict_le hAE))

#print axioms odds_affine_principal_weight_readout
end ActualAffineOddsProfiles


section ActualPhysicalFiniteDistance
open scoped BigOperators
variable {X B Ω Y I : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
variable [Fintype I]
variable {P : Y→Measure X} {T : Y→Measure Ω}
variable {p : X→B} {m : Measure B} [IsFiniteMeasure m]

theorem odds_event_mass_readout_on_base_patch (hp : Measurable p)
    (D : PositiveBandArrow T P)
    (hMassD : ∀ ξ [IsFiniteMeasure ξ],CountablyGeneratedAC T ξ→D.map ξ univ=ξ univ)
    (w : Measure Ω) [IsFiniteMeasure w] (hw : CountablyGeneratedAC T w)
    (V : Set B) (hV : MeasurableSet V) (hSupport : ((D.map w).map p) Vᶜ=0) (A : Set Ω) :
    ((D.map (w.restrict A)).map p).real V=w.real A := by
  let r := (D.map (w.restrict A)).map p
  have hle : r≤(D.map w).map p := Measure.map_mono (D.le_map Measure.restrict_le_self) hp
  have h0 : r Vᶜ=0 := le_antisymm ((hle _).trans_eq hSupport) zero_le
  have hWhole : r V=r univ := by
    have h := measure_add_measure_compl (μ:=r) hV
    rwa [h0,add_zero] at h
  have hE : r univ=w A := by
    unfold r
    rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ,hMassD _
      (hw.mono Measure.restrict_le_self),Measure.restrict_apply_univ]
  change (r V).toReal=(w A).toReal
  rw [hWhole,hE]

omit [Fintype I] in
theorem odds_positive_map_finite_sum (D : PositiveBandArrow T P)
    (r : I→Measure Ω) (J : Finset I) (hFin : ∀ k,IsFiniteMeasure (r k)) :
    @D.map (∑ k∈J,r k) (odds_finite_input_laws J r hFin)=
      ∑ k∈J,@D.map (r k) (hFin k) := by
  simpa only [Measure.restrict_univ] using odds_decoded_finset_restriction D J r hFin univ

theorem odds_physical_finite_section_event_difference (hp : Measurable p)
    (D : PositiveBandArrow T P) (J : PositiveBandArrow P T)
    (E : Measure X→Measure Ω) (hE : OddsPhysicalSublawArithmetic (InMeasureSolidHull P p m) E)
    (hMassD : ∀ ξ [IsFiniteMeasure ξ],CountablyGeneratedAC T ξ→D.map ξ univ=ξ univ)
    (hDRec : ∀ ξ (hξ : InMeasureSolidHull P p m ξ),@D.map (E ξ) (hE.finite ξ hξ)=ξ)
    (hJRec : ∀ ξ [IsFiniteMeasure ξ] (hξ : CountablyGeneratedAC P ξ),
        @D.map (J.map ξ) (J.finite ξ hξ)=ξ)
    (hMem : ∀ ξ,InMeasureSolidHull P p m ξ→CountablyGeneratedAC T (E ξ))
    {V : Set B} (hV : MeasurableSet V)
    (r : I→Measure X) (hr : ∀ i,PartialAvailableRow P p m V (r i))
    (C : I→Set X) (hC : ∀ i,MeasurableSet (C i)) (hrC : ∀ i,r i (C i)ᶜ=0)
    (hDis : Pairwise (Disjoint on C)) (A : Set Ω)
    (hA : MeasurableSet A)
    (jR : ∀ k,@J.map (r k) (measure_solidHull_finite hp ((hr k).2.le.trans Measure.restrict_le_self))=E (r k))
    (F : I→B×ℝ→ℝ) (hFm : ∀ k,Measurable (F k)) (hF01 : ∀ k x,F k x∈Icc (0:ℝ) 1)
    (hRead : ∀ k (v : B→ℝ),Measurable v→∀ W : Set B,MeasurableSet W →
        (∫ x in W,F k (x,v x) ∂m)=
          (oddsPhysicalRowReadout p (r k) D E (fun ξ hξ=>hE.finite ξ
            ((show InMeasureSolidHull P p m (r k) from
              ⟨(hr k).1,(hr k).2.le.trans Measure.restrict_le_self⟩).downward hp hξ)) A v).real W)
    (v : B→I→ℝ) (hv : ∀ k,Measurable (fun x=>v x k)) (hv01 : ∀ x k,v x k∈Icc (0:ℝ) 1)
    (U : Measure X) [IsFiniteMeasure U] (hU : InMeasureSolidHull P p m U)
    (hUV : U.map p=m.restrict V)
    (hU' : U=∑ k,oddsPhysicalRowWeight p (r k) (fun x=>v x k)) :
    let jU := J.map U
    (E U).real A-jU.real A=
      ∫ x in V,∑ k,(F k (x,v x k)-v x k*F k (x,1)) ∂m := by
  classical
  dsimp only
  let S := fun k=>oddsPhysicalRowWeight p (r k) (fun x=>v x k)
  have hrH (k : I) : InMeasureSolidHull P p m (r k) :=
    ⟨(hr k).1,(hr k).2.le.trans Measure.restrict_le_self⟩
  have hSr (k : I) : S k≤r k := oddsPhysicalRowWeight_le p (r k) (fun x=>v x k)
  have hSH (k : I) : InMeasureSolidHull P p m (S k) := (hrH k).downward hp (hSr k)
  letI (k : I) : IsFiniteMeasure (r k) := measure_solidHull_finite hp (hrH k).2
  letI (k : I) : IsFiniteMeasure (S k) := isFiniteMeasure_of_le (r k) (hSr k)
  letI := hE.finite _ hU
  letI := J.finite U hU.1
  letI (k : I) : IsFiniteMeasure (E (S k)) := hE.finite _ (hSH k)
  letI (k : I) : IsFiniteMeasure (J.map (S k)) := J.finite _ (hSH k).1
  have hUC : (U.map p) Vᶜ=0 := by
    rw [hUV,Measure.restrict_apply hV.compl,compl_inter_self,measure_empty]
  have hA₀ : ((D.map ((E U).restrict A)).map p).real V=(E U).real A := by
    apply odds_event_mass_readout_on_base_patch hp D hMassD _ (hMem _ hU) V hV _ A
    rw [hDRec U hU,hUC]
  have hA₁ : ((D.map ((J.map U).restrict A)).map p).real V=(J.map U).real A := by
    apply odds_event_mass_readout_on_base_patch hp D hMassD _ (J.mem _ hU.1) V hV _ A
    rw [hJRec U hU.1,hUC]
  have hEs : E U=∑ k,E (S k) := by
    rw [hU']
    exact odds_physical_supported_finset_add hE Finset.univ S C
      (fun k _=>hC k) (fun k _=>(Measure.absolutelyContinuous_of_le (hSr k)) (hrC k))
      (fun k _ j _ hn=>hDis hn) (hU' ▸ hU)
  have hJs : J.map U=∑ k,J.map (S k) := by
    have hCJ {a b : Measure X} [IsFiniteMeasure a] [IsFiniteMeasure b] (he : a=b) :
        J.map a=J.map b := by subst b; rfl
    letI := odds_finite_input_laws Finset.univ S (fun _=>inferInstance)
    exact (hCJ hU').trans (odds_positive_map_finite_sum J S Finset.univ (fun _=>inferInstance))
  have hCD {a b : Measure Ω} [IsFiniteMeasure a] [IsFiniteMeasure b] (he : a=b) :
      D.map (a.restrict A)=D.map (b.restrict A) := by subst b; rfl
  letI := odds_finite_input_laws Finset.univ (fun k=>E (S k)) (fun _=>inferInstance)
  letI := odds_finite_input_laws Finset.univ (fun k=>J.map (S k)) (fun _=>inferInstance)
  rw [←hA₀,←hA₁,hCD hEs,hCD hJs]
  rw [odds_decoded_readout_real_sum D hp _ _ (fun k=>inferInstance) (fun k=>hMem _ (hSH k)),
    odds_decoded_readout_real_sum D hp _ _ (fun k=>inferInstance) (fun k=>J.mem _ (hSH k).1)]
  have ERead (k : I) :
      ((D.map ((E (S k)).restrict A)).map p).real V=∫ x in V,F k (x,v x k) ∂m :=
    (hRead k (fun x=>v x k) (hv k) V hV).symm
  have JRead (k : I) :
      ((D.map ((J.map (S k)).restrict A)).map p).real V=∫ x in V,v x k*F k (x,1) ∂m := by
    apply odds_affine_principal_weight_readout hp m (r k) (hrH k).2 (hrH k).1 D J hJRec A hA
      (fun x=>F k (x,1)) ((hFm k).comp (measurable_id.prodMk measurable_const)) (fun x=>hF01 k (x,1))
      _ (fun x=>v x k) (hv k) (fun x=>hv01 x k) V hV
    intro W hW
    rw [hRead k (fun _=>1) measurable_const W hW]
    unfold oddsPhysicalRowReadout
    have he : oddsPhysicalRowWeight p (r k) (fun _=>1)=r k := by
      rw [odds_physicalRowWeight_const p (r k) ⟨zero_le_one,le_rfl⟩,ENNReal.ofReal_one,one_smul]
    have he' := (congrArg E he).trans (jR k).symm
    letI := hE.finite _ ((hrH k).downward hp (oddsPhysicalRowWeight_le p (r k) (fun _=>1)))
    letI := J.finite (r k) (hrH k).1
    rw [hCD he']
  simp only [ERead,JRead]
  rw [←Finset.sum_sub_distrib]
  have hI (k : I) :
      IntegrableOn (fun x=>F k (x,v x k)) V m :=
    (threshold_real_bounded_integrable m ((hFm k).comp (measurable_id.prodMk (hv k)))
      (fun x=>hF01 k (x,v x k))).integrableOn
  have hJ (k : I) :
      IntegrableOn (fun x=>v x k*F k (x,1)) V m :=
    (threshold_real_bounded_integrable m ((hv k).mul
      ((hFm k).comp (measurable_id.prodMk measurable_const)))
      (fun x=>⟨mul_nonneg (hv01 x k).1 (hF01 k (x,1)).1,
        (mul_le_mul_of_nonneg_left (hF01 k (x,1)).2 (hv01 x k).1).trans
          (by simpa using (hv01 x k).2)⟩)).integrableOn
  have hIJ (k : I) (_ : k∈(Finset.univ : Finset I)) :
      IntegrableOn (fun x=>F k (x,v x k)-v x k*F k (x,1)) V m :=
    (hI k).sub (hJ k)
  rw [integral_finsetSum _ hIJ]
  apply Finset.sum_congr rfl
  intro k _
  exact (integral_sub (hI k) (hJ k)).symm

#print axioms odds_physical_finite_section_event_difference
end ActualPhysicalFiniteDistance
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

public section
open scoped Classical BigOperators ENNReal NNReal Topology
open Set Filter MeasureTheory
open InvariantsUniversality.Transport.Quotas

set_option linter.style.haveILetI false

namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups

noncomputable def odStopError {B : ℝ} (w : ℝ) (n : ℕ) (p : OddsTape B) : ℝ :=
  (odStop n).indicator (fun x=>abs (w-odValue n x)) p

theorem odStopError_continuous {B : ℝ} (w : ℝ) (n : ℕ) :
    Continuous (@odStopError B w n) :=
  (isClopen_odStop B n).continuous_indicator (continuous_const.sub (continuous_odValue B n)).abs

theorem odStopError_nonneg {B : ℝ} (w : ℝ) (n : ℕ) (p : OddsTape B) :
    0≤odStopError w n p := by
  unfold odStopError
  by_cases h : p∈odStop n
  · rw [indicator_of_mem h]
    exact abs_nonneg _
  · rw [indicator_of_notMem h]

noncomputable def truncOddsError {B : ℝ} (w : ℝ) (N : ℕ)
    (p : ProbabilityMeasure (OddsTape B)) : ℝ :=
  ∑ n ∈ Finset.range N,∫ x, odStopError w n x ∂(p:Measure (OddsTape B))

theorem truncOddsError_continuous {B : ℝ} (w : ℝ) (N : ℕ) :
    Continuous (@truncOddsError B w N) := by
  unfold truncOddsError
  apply continuous_finsetSum
  intro n _
  let f : C(OddsTape B,ℝ) := ⟨odStopError w n,odStopError_continuous w n⟩
  exact ProbabilityMeasure.continuous_integral_continuousMap f

theorem truncOddsError_nonneg {B : ℝ} (w : ℝ) (N : ℕ)
    (p : ProbabilityMeasure (OddsTape B)) : 0≤truncOddsError w N p :=
  Finset.sum_nonneg fun n _ => integral_nonneg (odStopError_nonneg w n)

theorem truncOddsError_dirac {B w : ℝ} (hB : 0≤B) (N : ℕ) (x : FiniteOddsPath B) :
    truncOddsError w N
      (⟨Measure.dirac (odEncode hB x),inferInstance⟩ : ProbabilityMeasure (OddsTape B))
      ≤abs (w-odListValue x) := by
  unfold truncOddsError
  change (∑ n∈Finset.range N,∫ y,odStopError w n y ∂Measure.dirac (odEncode hB x))≤_
  simp only [integral_dirac]
  have hval : odValue x.1 (odEncode hB x)=odListValue x := by
    have he : odFinitePrefix x.1 (odEncode hB x)=x := by
      cases x with
      | mk n p =>
          change (⟨n,fun i : Fin n => (odEncode hB (⟨n,p⟩ : FiniteOddsPath B)).2 i.val⟩ : FiniteOddsPath B)=⟨n,p⟩
          congr 1
          funext i
          simp [odEncode,i.isLt]
    rw [←odListValue_at_prefix,he]
  have hs := odEncode_stops hB x
  by_cases hn : x.1∈Finset.range N
  · rw [Finset.sum_eq_single_of_mem x.1 hn]
    · simp only [odStopError,indicator_of_mem hs]
      rw [hval]
    · intro n _ hne
      apply indicator_of_notMem
      intro hin
      exact hne (odStop_unique hin hs)
  · rw [Finset.sum_eq_zero]
    · exact abs_nonneg _
    · intro n hm
      apply indicator_of_notMem
      intro hin
      exact hn ((odStop_unique hin hs) ▸ hm)

theorem tapeError_as_sup_truncOddsError {B : ℝ} (w : ℝ) (p : ProbabilityMeasure (OddsTape B))
    (hfin : tapeCounts (p:Measure (OddsTape B)) univ≠∞) :
    tapeError w (p:Measure (OddsTape B))=⨆ N,ENNReal.ofReal (truncOddsError w N p) := by
  let P : Measure (OddsTape B) := p
  have hm (n : ℕ) : Integrable (odStopError w n) P :=
    (odStopError_continuous w n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (fun x : OddsTape B=>ENNReal.ofReal (abs (w-odSum x)))=ᵐ[P]
      fun x=>∑' n, ENNReal.ofReal (odStopError w n x) := by
    filter_upwards [any_finite_count_budget_stops hfin] with x hx
    obtain ⟨n,hn⟩ := hx
    rw [odSum_eq hn,tsum_eq_single n]
    · rw [odStopError,indicator_of_mem hn]
    · intro k hkn
      rw [odStopError,indicator_of_notMem (fun h => hkn (odStop_unique h hn)),ENNReal.ofReal_zero]
  change (∫⁻ x,ENNReal.ofReal (abs (w-odSum x)) ∂P)=_
  rw [lintegral_congr_ae he, lintegral_tsum (f:=fun i x=>ENNReal.ofReal (odStopError w i x))
    (fun i => ENNReal.measurable_ofReal.comp_aemeasurable (hm i).aemeasurable),
    ENNReal.tsum_eq_iSup_nat]
  congr 1
  funext N
  unfold truncOddsError
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg (odStopError_nonneg w i))]
  apply Finset.sum_congr rfl
  intro i _
  exact (ofReal_integral_eq_lintegral_ofReal (hm i) (ae_of_all P (odStopError_nonneg w i))).symm

#print axioms tapeError_as_sup_truncOddsError

abbrev OddsPenaltyQuota :=
  ({U : Set ℝ // IsOpen U}×ℕ) ⊕ ℕ

noncomputable def oddsPenaltyRead {B : ℝ} (w : ℝ) (j : OddsPenaltyQuota)
    (p : ProbabilityMeasure (OddsTape B)) : ℝ :=
  match j with
  | .inl J => oddsQuotaRead w (.inl J) p
  | .inr N => truncOddsError w N p

noncomputable def oddsPenaltyPrice (j : OddsPenaltyQuota) (y : ℝ) : ℝ :=
  match j with
  | .inl J => oddsQuotaPrice (.inl J) y
  | .inr _ => 0

def oddsPenaltyDefectPrice (j : OddsPenaltyQuota) : ℝ :=
  match j with
  | .inl _ => 0
  | .inr _ => 1

def oddsPenaltyCoefficient (σ : Measure ℝ) (j : OddsPenaltyQuota) : ℝ :=
  match j with
  | .inl J => oddsQuotaMarginalCoefficient σ (.inl J)
  | .inr _ => 0

theorem oddsPenaltyRead_lsc {B : ℝ} (w : ℝ) (j : OddsPenaltyQuota) :
    LowerSemicontinuous (@oddsPenaltyRead B w j) := by
  cases j with
  | inl J => exact oddsQuotaRead_lsc w (.inl J)
  | inr N => exact (truncOddsError_continuous w N).lowerSemicontinuous

theorem oddsPenaltyPrice_integrable (σ : Measure ℝ) [IsFiniteMeasure σ] (j : OddsPenaltyQuota) :
    Integrable (oddsPenaltyPrice j) σ := by
  cases j with
  | inl J =>
    change Integrable (J.1.val.indicator (fun _ => (1:ℝ))) σ
    exact (integrable_const (μ:=σ) (1:ℝ)).indicator J.1.property.measurableSet
  | inr N => exact integrable_zero _ _ _

theorem oddsPenaltyPrice_measurable (j : OddsPenaltyQuota) :
    Measurable (oddsPenaltyPrice j) := by
  cases j with
  | inl J => exact measurable_oddsQuotaPrice (.inl J)
  | inr N => exact measurable_const

theorem oddsPenaltyPrice_nonneg (j : OddsPenaltyQuota) (y : ℝ) :
    0≤oddsPenaltyPrice j y := by
  cases j with
  | inl J =>
    change 0≤(if y∈J.1.val then (1:ℝ) else 0)
    split <;> norm_num
  | inr N => exact le_rfl

theorem oddsPenaltyPrice_integral (σ : Measure ℝ) [IsFiniteMeasure σ] (j : OddsPenaltyQuota) :
    (∫ y,oddsPenaltyPrice j y ∂σ)=oddsPenaltyCoefficient σ j := by
  cases j with
  | inl J => exact integral_oddsQuotaPrice σ (.inl J)
  | inr N => simp [oddsPenaltyPrice,oddsPenaltyCoefficient]

theorem oddsPenaltyDefectPrice_nonneg (j : OddsPenaltyQuota) :
    0≤oddsPenaltyDefectPrice j := by cases j <;> simp [oddsPenaltyDefectPrice]

theorem oddsPenaltyRead_dirac_at_finite_word {B : ℝ} (hB : 0≤B)
    (w : ℝ) (j : OddsPenaltyQuota) (x : FiniteOddsPath B) :
    oddsPenaltyRead w j (⟨Measure.dirac (odEncode hB x),inferInstance⟩ : ProbabilityMeasure (OddsTape B)) ≤
      (∑ i : Fin x.1, oddsPenaltyPrice j (x.2 i).2.val)+
        oddsPenaltyDefectPrice j * abs (w-odListValue x) := by
  cases j with
  | inl J => exact oddsQuotaRead_dirac_at_finite_word hB w (.inl J) x
  | inr N => simpa [oddsPenaltyRead,oddsPenaltyPrice,oddsPenaltyDefectPrice] using truncOddsError_dirac hB N x

theorem odds_penalty_reads_admit_joint_mix {B : ℝ} (w : ℝ)
    (p q : ProbabilityMeasure (OddsTape B)) (a b : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    ∃ r : ProbabilityMeasure (OddsTape B),∀ j : OddsPenaltyQuota,
      oddsPenaltyRead w j r=a*oddsPenaltyRead w j p+b*oddsPenaltyRead w j q := by
  let R := ENNReal.ofReal a • (p : Measure (OddsTape B)) + ENNReal.ofReal b • (q : Measure (OddsTape B))
  have hR : IsProbabilityMeasure R := ⟨by
    simp only [R,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    rw [←ENNReal.ofReal_add ha hb,hab,ENNReal.ofReal_one]⟩
  have he (E : Set (OddsTape B)) : R.real E =
      a*(p:Measure (OddsTape B)).real E+b*(q:Measure (OddsTape B)).real E := by
    simp only [R,measureReal_def,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]
  refine ⟨⟨R,hR⟩,?_⟩
  intro j
  cases j with
  | inl J =>
    change (∑ i∈Finset.range J.2,R.real (odSize i ⁻¹' J.1.val ∩ odActive i))=_
    simp only [he,Finset.sum_add_distrib,oddsPenaltyRead,oddsQuotaRead,Finset.mul_sum]
  | inr N =>
    have hi (n : ℕ) (μ : ProbabilityMeasure (OddsTape B)) :
        Integrable (odStopError w n) (μ:Measure (OddsTape B)) :=
      (odStopError_continuous w n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change (∑ n∈Finset.range N,∫ x,odStopError w n x ∂R)=_
    simp only [R,integral_add_measure ((hi _ p).smul_measure ENNReal.ofReal_ne_top)
      ((hi _ q).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
      ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,smul_eq_mul,
      Finset.sum_add_distrib,Finset.mul_sum,oddsPenaltyRead,truncOddsError]

#print axioms odds_penalty_reads_admit_joint_mix

theorem odds_penalty_quota_admissibility
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B w m u : ℝ}
    (hm : 0≤m) (_hu : 0≤u) (p : ProbabilityMeasure (OddsTape B))
    (h : ∀ j : OddsPenaltyQuota, oddsPenaltyRead w j p ≤
      m*oddsPenaltyCoefficient σ j+u*oddsPenaltyDefectPrice j) :
    tapeCounts (p:Measure (OddsTape B))≤ENNReal.ofReal m • σ ∧
    tapeError w (p:Measure (OddsTape B))≤ENNReal.ofReal u := by
  have hcnt : tapeCounts (p:Measure (OddsTape B))≤ENNReal.ofReal m • σ := by
    letI : (ENNReal.ofReal m • σ).OuterRegular := Measure.OuterRegular.smul σ ENNReal.ofReal_ne_top
    apply le_of_open_measure_budget
    intro U hU
    rw [tapeCounts_apply _ hU.measurableSet,ENNReal.tsum_eq_iSup_nat]
    apply iSup_le
    intro N
    have hN := h (Sum.inl (⟨U,hU⟩,N))
    change (∑ i∈Finset.range N,(p:Measure (OddsTape B)).real
      (odSize i ⁻¹' U ∩ odActive i))≤m*σ.real U+u*0 at hN
    rw [mul_zero,add_zero] at hN
    rw [Measure.smul_apply,smul_eq_mul]
    apply (ENNReal.toReal_le_toReal (ENNReal.sum_ne_top.mpr (fun _ _=>measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).1
    rw [ENNReal.toReal_sum (fun _ _=>measure_ne_top _ _),ENNReal.toReal_mul,ENNReal.toReal_ofReal hm]
    exact hN
  have hf : tapeCounts (p:Measure (OddsTape B)) univ≠∞ :=
    ne_top_of_le_ne_top (by rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]; exact ENNReal.ofReal_ne_top)
      (hcnt univ)
  refine ⟨hcnt,?_⟩
  rw [tapeError_as_sup_truncOddsError w p hf]
  apply iSup_le
  intro N
  have he := h (Sum.inr N)
  change truncOddsError w N p≤m*0+u*1 at he
  simp only [mul_zero,mul_one,zero_add] at he
  exact ENNReal.ofReal_le_ofReal he

theorem budgeted_odds_near_price
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B w z d : ℝ}
    (hB : 0≤B) (hz : 0<z) (hd : 0≤d)
    (hdscore : ENNReal.ofReal d < oddsStepScore σ B w (ENNReal.ofReal z)) :
    ∃ (c : ℝ→ℝ) (b k : ℝ), Measurable c ∧ Integrable c σ ∧ (∀ y,0≤c y) ∧
      0≤b ∧ 0<k ∧
      ∀ x : FiniteOddsPath B,
        d*max ((∫ y,c y ∂σ)/z) b+k≤
          (∑ i : Fin x.1,c (x.2 i).2.val)+b*abs (w-odListValue x) := by
  classical
  let M := d/z
  have hM : 0≤M := div_nonneg hd hz.le
  let V := Icc (0:ℝ) M
  letI : CompactSpace V := isCompact_iff_compactSpace.1 isCompact_Icc
  letI : Nonempty V := ⟨⟨0,le_rfl,hM⟩⟩
  let zeroTape : OddsTape B := (fun _ => true,fun _ => (false,⟨0,le_rfl,hB⟩))
  letI : Nonempty (ProbabilityMeasure (OddsTape B)) := ⟨⟨Measure.dirac zeroTape,inferInstance⟩⟩
  let A := V × ProbabilityMeasure (OddsTape B)
  let g (j : OddsPenaltyQuota) (v : A) : ℝ :=
    v.1.val*oddsPenaltyCoefficient σ j+(d-z*v.1.val)*oddsPenaltyDefectPrice j -
      oddsPenaltyRead w j v.2
  let zero (_ : OddsPenaltyQuota) : ℝ := 0
  have hg (j : OddsPenaltyQuota) : UpperSemicontinuous (g j) := by
    have h₁ : Continuous (fun x : A => x.1.val) := continuous_subtype_val.comp continuous_fst
    exact ((h₁.mul_const _).add ((continuous_const.sub (continuous_const.mul h₁)).mul_const _)).upperSemicontinuous.add
      ((oddsPenaltyRead_lsc (B:=B) w j).comp continuous_snd).neg
  have hmix : JointQuotaMix g := by
    intro x y a b ha hb hab
    obtain ⟨p,hp⟩ := odds_penalty_reads_admit_joint_mix w x.2 y.2 a b ha hb hab
    let v := a*x.1.val+b*y.1.val
    have hv : v∈V := ⟨by dsimp [v]; positivity [x.1.property.1,y.1.property.1],by
      have he := add_le_add (mul_le_mul_of_nonneg_left x.1.property.2 ha)
        (mul_le_mul_of_nonneg_left y.1.property.2 hb)
      simpa [v,←add_mul,hab] using he⟩
    refine ⟨(⟨v,hv⟩,p),fun j => le_of_eq ?_⟩
    simp only [g, hp, v]
    linear_combination (d*oddsPenaltyDefectPrice j)*hab
  have hbad : ¬∃ v : A,∀ j,zero j≤g j v := by
    rintro ⟨⟨m,p⟩,h⟩
    have hu : 0≤d-z*m.val := by
      have hh := (le_div_iff₀ hz).1 m.property.2
      linarith
    obtain ⟨hb,he⟩ := odds_penalty_quota_admissibility σ m.property.1 hu p
      (fun j=> by have h' := h j; dsimp [zero,g] at h'; linarith)
    apply hdscore.not_ge
    have hs : oddsStepScore σ B w (ENNReal.ofReal z)≤
        tapeError w (p:Measure (OddsTape B))+ENNReal.ofReal z*ENNReal.ofReal m.val := by
      unfold oddsStepScore
      exact sInf_le ⟨p,ENNReal.ofReal m.val,hb,rfl⟩
    apply hs.trans
    calc
      _ ≤ ENNReal.ofReal (d-z*m.val)+ENNReal.ofReal z*ENNReal.ofReal m.val := add_le_add he le_rfl
      _ = ENNReal.ofReal d := by
        rw [←ENNReal.ofReal_mul hz.le,←ENNReal.ofReal_add hu
          (mul_nonneg hz.le m.property.1),sub_add_cancel]
  have hprice : ¬∀ r : OddsPenaltyQuota→₀ℚ,(∀ j,0≤r j) →
      ∃ v : A,quotaWeight r zero≤quotaWeight r (fun j => g j v) :=
    fun h => hbad ((compact_quotas_iff_rational_tests g zero hg hmix).2 h)
  push Not at hprice
  obtain ⟨r,hr,hbad'⟩ := hprice
  obtain ⟨p,hP,hmax⟩ := quotaSupport_attained (fun v => quotaWeight r (fun j => g j v))
    (quotaWeight_usc g hg r hr)
  let k := -(quotaSupport (fun v => quotaWeight r (fun j => g j v)))
  let b := quotaWeight r oddsPenaltyDefectPrice
  let c (y : ℝ) := quotaWeight r (fun j => oddsPenaltyPrice j y)
  have hm : Measurable c := by
    simp only [c,quotaWeight,Finsupp.sum,Rat.smul_def]
    exact Finset.measurable_sum _ (fun j _=>measurable_const.mul (oddsPenaltyPrice_measurable j))
  have hI : Integrable c σ := by
    simp only [c,quotaWeight,Finsupp.sum,Rat.smul_def]
    exact integrable_finsetSum _ (fun j _=> (oddsPenaltyPrice_integrable σ j).const_mul _)
  have hc (y : ℝ) : 0≤c y := by
    unfold c quotaWeight Finsupp.sum
    simp only [Rat.smul_def]
    exact Finset.sum_nonneg fun j _=>mul_nonneg (Rat.cast_nonneg.2 (hr j)) (oddsPenaltyPrice_nonneg j y)
  have hb : 0≤b := by
    unfold b quotaWeight Finsupp.sum
    simp only [Rat.smul_def]
    exact Finset.sum_nonneg fun j _=>mul_nonneg (Rat.cast_nonneg.2 (hr j)) (oddsPenaltyDefectPrice_nonneg j)
  have hbudget : (∫ y,c y ∂σ)=quotaWeight r (oddsPenaltyCoefficient σ) := by
    unfold c quotaWeight Finsupp.sum
    simp only [Rat.smul_def]
    rw [integral_finsetSum _ (fun j _=> (oddsPenaltyPrice_integrable σ j).const_mul _)]
    simp only [integral_const_mul,oddsPenaltyPrice_integral]
  have hk : 0<k := by
    have H := hbad' p
    rw [hP] at H
    have he : quotaWeight r zero=0 := by simp [quotaWeight,zero]
    rw [he] at H
    exact neg_pos.mpr H
  refine ⟨c,b,k,hm,hI,hc,hb,hk,?_⟩
  intro x
  let P : ProbabilityMeasure (OddsTape B) := ⟨Measure.dirac (odEncode hB x),inferInstance⟩
  have hL (m : V) : m.val*(∫ y,c y ∂σ)+(d-z*m.val)*b+k≤
      (∑ i : Fin x.1,c (x.2 i).2.val)+b*abs (w-odListValue x) := by
    have H := hmax (m,P)
    have he : quotaWeight r (fun j => g j (m,P)) =
        m.val*(∫ y,c y ∂σ)+(d-z*m.val)*b-quotaWeight r (fun j=>oddsPenaltyRead w j P) := by
      rw [hbudget]
      simp only [g,b,quotaWeight,Finsupp.sum,Rat.smul_def,Finset.mul_sum,←Finset.sum_add_distrib,
        ←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he] at H
    refine (show _≤quotaWeight r (fun j=>oddsPenaltyRead w j P) by dsimp [k]; linarith).trans ?_
    apply (quotaWeight_mono hr (fun j=>oddsPenaltyRead_dirac_at_finite_word hB w j x)).trans_eq
    simp only [quotaWeight,Finsupp.sum,Rat.smul_def,c,b,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
  have h0 := hL ⟨0,le_rfl,hM⟩
  have h1 := hL ⟨M,hM,le_rfl⟩
  rw [mul_max_of_nonneg _ _ hd]
  rcases le_total ((∫ y,c y ∂σ)/z) b with ha|ha
  · rw [max_eq_right (mul_le_mul_of_nonneg_left ha hd)]
    simpa using h0
  · rw [max_eq_left (mul_le_mul_of_nonneg_left ha hd)]
    change d/z*(∫ y,c y ∂σ)+(d-z*(d/z))*b+k≤_ at h1
    rw [show z*(d/z)=d from mul_div_cancel₀ _ hz.ne',sub_self,zero_mul,add_zero] at h1
    convert h1 using 1
    ring

#print axioms budgeted_odds_near_price

theorem clipped_odds_price_test {B w L : ℝ} (hw : w∈Icc (0:ℝ) B)
    (c : ℝ→ℝ) (hc : ∀ y,0≤c y)
    (H : ∀ x : FiniteOddsPath B,L≤abs (w-odListValue x)+(∑ i : Fin x.1,c (x.2 i).2.val)) :
    ∃ f : ℝ→ℝ,LipschitzWith 1 f ∧ f 0=0 ∧ (∀ y,f y∈Icc (0:ℝ) B) ∧
      (∀ t∈Icc (0:ℝ) B,∀ y,abs (f (y+t)-f y)≤c t) ∧ L≤f w := by
  classical
  have hB : 0≤B := hw.1.trans hw.2
  let empty : FiniteOddsPath B := ⟨0,fun i => i.elim0⟩
  let val (y : ℝ) (p : FiniteOddsPath B) : ℝ := abs (y-odListValue p)+∑ i : Fin p.1,c (p.2 i).2.val
  let g (y : ℝ) := sInf (range (val y))
  have hn (y : ℝ) : (range (val y)).Nonempty := ⟨val y empty,mem_range_self empty⟩
  have hbd (y : ℝ) : BddBelow (range (val y)) := ⟨0,fun z ⟨p,hp⟩ =>
    hp ▸ add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun i _ => hc _))⟩
  have hgle (y : ℝ) (p : FiniteOddsPath B) : g y≤val y p := csInf_le (hbd y) (mem_range_self _)
  have hgp (y : ℝ) : 0≤g y := le_csInf (hn y) (fun z ⟨p,hp⟩ =>
    hp ▸ add_nonneg (abs_nonneg _) (Finset.sum_nonneg (fun i _ => hc _)))
  have hE (y : ℝ) : val y empty=abs y := by simp [val,empty,odListValue]
  have h0 : g 0=0 := le_antisymm ((hgle 0 empty).trans_eq (by simp [hE])) (hgp _)
  have hl : L≤g w := le_csInf (hn w) (fun r ⟨x,hr⟩=> hr ▸ H x)
  have hBnd : L≤B := ((hl.trans (hgle w empty)).trans_eq (by rw [hE,abs_of_nonneg hw.1])).trans hw.2
  have hLip (y z : ℝ) : g y≤g z+abs (y-z) := by
    apply sub_le_iff_le_add.mp
    apply le_csInf (hn z)
    rintro L ⟨p,rfl⟩
    have H := abs_add_le (y-z) (z-odListValue p)
    rw [show y-z+(z-odListValue p)=y-odListValue p by ring] at H
    have hh := hgle y p
    unfold val at hh ⊢
    linarith
  have hshiftPlus (t : Icc (0:ℝ) B) (y : ℝ) : g (y+t.val)≤g y+c t.val := by
    apply sub_le_iff_le_add.mp
    apply le_csInf (hn y)
    rintro L ⟨p,rfl⟩
    have H := hgle (y+t.val) (odAppendOne p true t)
    unfold val at H ⊢
    rw [odListValue_appendOne,odPriceValue_appendOne] at H
    simp only [ite_true] at H
    rw [show y+t.val-(odListValue p+t.val)=y-odListValue p by ring] at H
    linarith
  have hshiftMinus (t : Icc (0:ℝ) B) (y : ℝ) : g y≤g (y+t.val)+c t.val := by
    apply sub_le_iff_le_add.mp
    apply le_csInf (hn (y+t.val))
    rintro L ⟨p,rfl⟩
    have H := hgle y (odAppendOne p false t)
    unfold val at H ⊢
    rw [odListValue_appendOne,odPriceValue_appendOne] at H
    simp only [Bool.false_eq_true,ite_false] at H
    rw [show y-(odListValue p+ -t.val)=y+t.val-odListValue p by ring] at H
    linarith
  let f (y : ℝ) := min B (g y)
  have hmin (x y k : ℝ) (hk : 0≤k) (hxy : g x≤g y+k) : f x≤f y+k := by
    unfold f
    rcases le_total B (g y) with h|h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans hxy
  refine ⟨f,?_,?_,?_,?_,le_min hBnd hl⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
    have h1 := hmin x y (abs (x-y)) (abs_nonneg _) (hLip x y)
    have h2 := hmin y x (abs (y-x)) (abs_nonneg _) (hLip y x)
    rw [abs_sub_comm] at h2
    exact ⟨by linarith,by linarith⟩
  · change min B (g 0)=0
    rw [h0,min_eq_right hB]
  · exact fun y => ⟨le_min hB (hgp y),min_le_left _ _⟩
  · intro t ht y
    have h1 := hmin (y+t) y (c t) (hc t) (hshiftPlus ⟨t,ht⟩ y)
    have h2 := hmin y (y+t) (c t) (hc t) (hshiftMinus ⟨t,ht⟩ y)
    exact abs_le.mpr ⟨by linarith, by linarith⟩


noncomputable def oddsTranslationModulus (f : ℝ→ℝ) (t : ℝ) : ℝ :=
  sSup (range fun r : ℝ => abs (f (r+t)-f r))

theorem oddsTranslationModulus_spec {B : ℝ} {f : ℝ→ℝ}
    (hf : ∀ r,f r∈Icc (0:ℝ) B) (hLip : LipschitzWith 1 f) :
    LipschitzWith 1 (oddsTranslationModulus f) ∧
    (∀ t,oddsTranslationModulus f t∈Icc (0:ℝ) B) ∧
    (∀ r t,abs (f (r+t)-f r)≤oddsTranslationModulus f t) := by
  have hbound (r t : ℝ) : abs (f (r+t)-f r)≤B := abs_le.mpr
    ⟨by linarith [(hf (r+t)).1,(hf r).2],by linarith [(hf (r+t)).2,(hf r).1]⟩
  have hbd (t : ℝ) : BddAbove (range fun r : ℝ => abs (f (r+t)-f r)) :=
    ⟨B,fun _ ⟨r,hr⟩ => hr ▸ hbound r t⟩
  have hle (r t : ℝ) : abs (f (r+t)-f r)≤oddsTranslationModulus f t :=
    le_csSup (hbd t) (mem_range_self r)
  have hl (t u : ℝ) : oddsTranslationModulus f t≤oddsTranslationModulus f u+abs (t-u) := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨r,rfl⟩
    have h := hLip.dist_le_mul (r+t) (r+u)
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,show r+t-(r+u)=t-u by ring] at h
    change abs (f (r+t)-f r)≤_
    rw [show f (r+t)-f r=(f (r+u)-f r)+(f (r+t)-f (r+u)) by ring]
    exact (abs_add_le _ _).trans (add_le_add (hle r u) h)
  refine ⟨?_,fun t=>⟨(abs_nonneg _).trans (hle 0 t),?_⟩,hle⟩
  · apply LipschitzWith.of_dist_le_mul
    intro t u
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
    have h := hl u t
    rw [abs_sub_comm] at h
    exact ⟨by linarith,by linarith [hl t u]⟩
  · exact csSup_le (range_nonempty _) (fun _ ⟨r,hr⟩=> hr ▸ hbound r t)

theorem oddsTranslationModulus_integrable {B : ℝ} {f : ℝ→ℝ}
    (σ : Measure ℝ) [IsFiniteMeasure σ]
    (hf : ∀ r,f r∈Icc (0:ℝ) B) (hLip : LipschitzWith 1 f) :
    Integrable (oddsTranslationModulus f) σ := by
  obtain ⟨hl,hB,_⟩ := oddsTranslationModulus_spec hf hLip
  apply (integrable_const B).mono' hl.continuous.aestronglyMeasurable
  exact ae_of_all _ fun t=>by rw [Real.norm_of_nonneg (hB t).1]; exact (hB t).2

theorem budgeted_odds_gives_test_function
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B w z d : ℝ}
    (hw : w∈Icc (0:ℝ) B) (hz : 0<z) (hd : 0≤d)
    (hdscore : ENNReal.ofReal d < oddsStepScore σ B w (ENNReal.ofReal z))
    (hσ : σ (Icc (0:ℝ) B)ᶜ=0) :
    ∃ f : ℝ→ℝ,LipschitzWith 1 f ∧ f 0=0 ∧ (∀ y,f y∈Icc (0:ℝ) B) ∧
      (∫ t,oddsTranslationModulus f t ∂σ)≤z ∧ d<f w := by
  classical
  obtain ⟨c,b,k,_,hci,hcn,hb,hk,H⟩ := budgeted_odds_near_price σ (hw.1.trans hw.2) hz hd hdscore
  let A := ∫ y,c y ∂σ
  let L := max (A/z) b
  have hL₀ : 0≤L := hb.trans (le_max_right _ _)
  have hL : 0<L := by
    have H₀ := H (⟨0,fun i=>i.elim0⟩ : FiniteOddsPath B)
    change d*L+k≤(∑ i : Fin 0,c ((fun i : Fin 0 => i.elim0 : Fin 0→Bool×Icc (0:ℝ) B) i).2.val)+
      b*abs (w-odListValue (⟨0,fun i=>i.elim0⟩ : FiniteOddsPath B)) at H₀
    simp only [Finset.univ_eq_empty,Finset.sum_empty,zero_add] at H₀
    by_contra! h
    have he : L=0 := le_antisymm h hL₀
    have hb0 : b=0 := le_antisymm ((le_max_right (A/z) b).trans_eq he) hb
    rw [hb0,he,mul_zero,zero_add,zero_mul] at H₀
    exact hk.not_ge H₀
  let a (y : ℝ) := L⁻¹*c y
  have ha : ∀ y,0≤a y := fun y => mul_nonneg (inv_nonneg.mpr hL.le) (hcn y)
  have hf (x : FiniteOddsPath B) :
      d+k/L≤abs (w-odListValue x)+(∑ i : Fin x.1,a (x.2 i).2.val) := by
    have h1 := H x
    change d*L+k≤_ at h1
    have h2 := mul_le_mul_of_nonneg_right (le_max_right (A/z) b) (abs_nonneg (w-odListValue x))
    have h3 : d*L+k≤(∑ i : Fin x.1,c (x.2 i).2.val)+L*abs (w-odListValue x) :=
      h1.trans (add_le_add le_rfl h2)
    have h4 : d+k/L≤((∑ i : Fin x.1,c (x.2 i).2.val)+L*abs (w-odListValue x))/L := by
      apply (le_div_iff₀ hL).2
      rwa [add_mul,div_mul_cancel₀ _ hL.ne']
    apply h4.trans_eq
    rw [add_div,mul_div_cancel_left₀ _ hL.ne',add_comm,Finset.sum_div]
    apply congrArg (abs (w-odListValue x)+·)
    apply Finset.sum_congr rfl
    intro i _
    dsimp [a]
    ring
  obtain ⟨f,hLip,hf0,hfB,hmove,hfw⟩ := clipped_odds_price_test hw a ha hf
  refine ⟨f,hLip,hf0,hfB,?_, (lt_add_of_pos_right d (div_pos hk hL)).trans_le hfw⟩
  have hμ : ∀ᵐ t ∂σ,t∈Icc (0:ℝ) B := by rwa [ae_iff]
  calc
    _ ≤ ∫ y,a y ∂σ := integral_mono_ae (oddsTranslationModulus_integrable σ hfB hLip)
      (hci.const_mul _) (by
        filter_upwards [hμ] with t ht
        apply csSup_le (range_nonempty _)
        rintro _ ⟨r,rfl⟩
        exact hmove t ht r)
    _ = A/L := by
      rw [show (∫ y,a y ∂σ)=L⁻¹*A from integral_const_mul _ _,div_eq_mul_inv,mul_comm]
    _ ≤ z := by
      have hq := (div_le_iff₀ hz).1 (le_max_left (A/z) b)
      exact (div_le_iff₀ hL).2 (by linarith)

#print axioms budgeted_odds_gives_test_function

theorem odds_modulus_controls_prefix {B : ℝ} {f : ℝ→ℝ}
    (hLip : LipschitzWith 1 f) (h0 : f 0=0) (hf : ∀ x,f x∈Icc (0:ℝ) B)
    (p : OddsTape B) (n : ℕ) :
    f (odValue n p)≤∑ j∈Finset.range n,oddsTranslationModulus f (odSize j p) := by
  obtain ⟨_,_,hd⟩ := oddsTranslationModulus_spec hf hLip
  induction n with
  | zero => simp [odValue,h0]
  | succ n ih =>
    have he : odValue (n+1) p=odValue n p+(if (p.2 n).1 then odSize n p else -(odSize n p)) := by
      rw [odValue,Finset.sum_range_succ]
      rfl
    rw [he,Finset.sum_range_succ]
    by_cases b : (p.2 n).1=true
    · rw [ite_eq_left b]
      have h := (abs_le.mp (hd (odValue n p) (odSize n p))).2
      linarith
    · rw [ite_eq_right b,←sub_eq_add_neg]
      have h := (abs_le.mp (hd (odValue n p-odSize n p) (odSize n p))).1
      rw [sub_add_cancel] at h
      linarith

theorem odds_terms_integral_as_count_price {B : ℝ} (p : Measure (OddsTape B))
    (v : ℝ→ℝ≥0∞) (hv : Measurable v) :
    (∫⁻ x,∑' j, (odActive j).indicator (fun y=>v (odSize j y)) x ∂p)=
      ∫⁻ t,v t ∂tapeCounts p := by
  rw [tapeCounts,lintegral_sum_measure,
    lintegral_tsum (f:=fun j x=>(odActive j).indicator (fun y=>v (odSize j y)) x) (fun j=>
    ((hv.comp (continuous_odSize B j).measurable).indicator
      (isClopen_odActive B j).isOpen.measurableSet).aemeasurable)]
  congr 1
  funext j
  rw [lintegral_indicator (isClopen_odActive B j).isOpen.measurableSet,
    lintegral_map hv (continuous_odSize B j).measurable]

theorem odds_finite_physical_word_weak_duality
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B w z : ℝ}
    (hz : 0<z) {f : ℝ→ℝ} (hLip : LipschitzWith 1 f) (h0 : f 0=0)
    (hf : ∀ x,f x∈Icc (0:ℝ) B) (hfz : (∫ t,oddsTranslationModulus f t ∂σ)≤z) :
    ENNReal.ofReal (f w)≤oddsStepScore σ B w (ENNReal.ofReal z) := by
  classical
  unfold oddsStepScore
  apply le_sInf
  rintro r ⟨p,m,hc,rfl⟩
  by_cases hm : m=∞
  · rw [hm,ENNReal.mul_top (ENNReal.ofReal_pos.2 hz).ne',add_top]
    exact le_top
  have hfin : tapeCounts (p:Measure (OddsTape B)) univ≠∞ := by
    apply ne_top_of_le_ne_top ?_ (hc univ)
    simpa [Measure.smul_apply,smul_eq_mul] using hm
  let P : Measure (OddsTape B) := p
  let D := oddsTranslationModulus f
  obtain ⟨hDl,hDn,_⟩ := oddsTranslationModulus_spec hf hLip
  have hDC : Measurable (fun t=>ENNReal.ofReal (D t)) :=
    ENNReal.measurable_ofReal.comp hDl.continuous.measurable
  let T (j : ℕ) (x : OddsTape B) := (odActive j).indicator (fun y=>ENNReal.ofReal (D (odSize j y))) x
  have hpt : ∀ᵐ x ∂P, ENNReal.ofReal (f w)≤
      ENNReal.ofReal (abs (w-odSum x))+(∑' j,T j x) := by
    filter_upwards [any_finite_count_budget_stops hfin] with x hx
    obtain ⟨n,hn⟩ := hx
    have hg := odds_modulus_controls_prefix hLip h0 hf x n
    have herror : abs (f w-f (odSum x))≤abs (w-odSum x) := by
      simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hLip.dist_le_mul w (odSum x)
    have herr := (abs_le.mp herror).2
    rw [odSum_eq hn] at herr
    have hh : f w≤abs (w-odValue n x)+(∑ j∈Finset.range n,D (odSize j x)) := by
      dsimp [D]
      linarith
    rw [odSum_eq hn,tsum_eq_sum (s:=Finset.range n)]
    · apply (ENNReal.ofReal_le_ofReal hh).trans_eq
      rw [ENNReal.ofReal_add (abs_nonneg _)
        (Finset.sum_nonneg fun j _=>(hDn (odSize j x)).1),
        ENNReal.ofReal_sum_of_nonneg (fun j _=> (hDn (odSize j x)).1)]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [show T j x=(odActive j).indicator (fun y=>ENNReal.ofReal (D (odSize j y))) x from rfl,
        indicator_of_mem (show x∈odActive j from fun i hi=>hn.1 i (hi.trans_lt (Finset.mem_range.1 hj)))]
    · intro j hj
      apply indicator_of_notMem
      intro hj'
      exact Bool.noConfusion (hn.2.symm.trans (hj' n (le_of_not_gt (Finset.mem_range.not.mp hj))))
  have hE : Measurable (fun x : OddsTape B => ENNReal.ofReal (abs (w-odSum x))) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_const.sub (measurable_odSum B)))
  have hL : ENNReal.ofReal (f w)≤tapeError w P+(∫⁻ t,ENNReal.ofReal (D t) ∂tapeCounts P) := by
    rw [←odds_terms_integral_as_count_price P _ hDC,tapeError,←lintegral_add_left hE,
      ←mul_one (ENNReal.ofReal (f w)),←measure_univ (μ:=P),←lintegral_const]
    exact lintegral_mono_ae hpt
  have hg : (∫⁻ t,ENNReal.ofReal (D t) ∂σ)≤ENNReal.ofReal z := by
    rw [←ofReal_integral_eq_lintegral_ofReal (oddsTranslationModulus_integrable σ hf hLip)
      (ae_of_all _ fun t=>(hDn t).1)]
    exact ENNReal.ofReal_le_ofReal hfz
  apply hL.trans
  apply add_le_add le_rfl
  calc
    _ ≤ (∫⁻ t,ENNReal.ofReal (D t) ∂(m • σ)) := lintegral_mono' hc (le_refl _)
    _ ≤ _ := by
      rw [lintegral_smul_measure, mul_comm (ENNReal.ofReal z) m]
      exact mul_le_mul_right hg _

#print axioms odds_finite_physical_word_weak_duality

noncomputable def oddsTranslationDual (σ : Measure ℝ) (B w z : ℝ) : ℝ≥0∞ :=
  sSup {a : ℝ≥0∞ | ∃ f : ℝ→ℝ,LipschitzWith 1 f ∧ f 0=0 ∧
    (∀ y,f y∈Icc (0:ℝ) B) ∧ (∫ t,oddsTranslationModulus f t ∂σ)≤z ∧
    a=ENNReal.ofReal (f w)}

theorem oddsStepScore_eq_translation_dual
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B w z : ℝ}
    (hw : w∈Icc (0:ℝ) B) (hz : 0<z) (hσ : σ (Icc (0:ℝ) B)ᶜ=0) :
    oddsStepScore σ B w (ENNReal.ofReal z)=oddsTranslationDual σ B w z := by
  apply le_antisymm
  · by_contra! hen
    obtain ⟨D,hD,hD'⟩ := exists_between hen
    have hd := ENNReal.ofReal_toReal hD'.ne_top
    obtain ⟨f,hL,h0,hf,hb,hbad⟩ := budgeted_odds_gives_test_function σ hw hz
      ENNReal.toReal_nonneg (hd ▸ hD') hσ
    have hp : ENNReal.ofReal (f w)≤oddsTranslationDual σ B w z := by
      unfold oddsTranslationDual
      exact le_sSup ⟨f,hL,h0,hf,hb,rfl⟩
    have hq := (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hbad)).2 hbad
    rw [hd] at hq
    exact (hD.trans hq).not_ge hp
  · unfold oddsTranslationDual
    apply sSup_le
    rintro a ⟨f,hl,h0,hf,hb,rfl⟩
    exact odds_finite_physical_word_weak_duality σ hz hl h0 hf hb

theorem distributedOddsRate_eq_translation_dual
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B z : ℝ}
    (hz : 0<z) (hσ : σ (Icc (0:ℝ) B)ᶜ=0) :
    distributedOddsRate σ B (ENNReal.ofReal z)=sSup {a : ℝ≥0∞ |
      ∃ (w : ℝ) (f : ℝ→ℝ),w∈Icc (0:ℝ) B ∧
        LipschitzWith 1 f ∧ f 0=0 ∧ (∀ y,f y∈Icc (0:ℝ) B) ∧
        (∫ t,oddsTranslationModulus f t ∂σ)≤z ∧ a=ENNReal.ofReal (f w)} := by
  unfold distributedOddsRate
  simp_rw [oddsStepScore_eq_translation_dual σ (Subtype.property _) hz hσ,oddsTranslationDual]
  apply le_antisymm
  · apply iSup_le
    intro w
    apply sSup_le
    rintro a ⟨f,hL,h0,hf,hb,rfl⟩
    exact le_sSup ⟨w.val,f,w.property,hL,h0,hf,hb,rfl⟩
  · apply sSup_le
    rintro a ⟨w,f,hw,hL,h0,hf,hb,rfl⟩
    apply le_trans ?_ (le_iSup _ (⟨w,hw⟩ : Icc (0:ℝ) B))
    exact le_sSup ⟨f,hL,h0,hf,hb,rfl⟩

#print axioms distributedOddsRate_eq_translation_dual

end InvariantsUniversality.MeasureGeometry.OddsSubgroups

open InvariantsUniversality.MeasureGeometry.OddsSubgroups
namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

noncomputable def oddsPeriodRem (b r : ℝ) : ℝ :=
  r-(⌊r/b⌋:ℝ)*b

theorem oddsPeriodRem_mem {b : ℝ} (hb : 0<b) (r : ℝ) :
    oddsPeriodRem b r∈Ico (0:ℝ) b := by
  have ha : (⌊r/b⌋:ℝ)*b≤r := (le_div_iff₀ hb).1 (Int.floor_le (r/b))
  have hc : r<((⌊r/b⌋:ℝ)+1)*b := (div_lt_iff₀ hb).1 (Int.lt_floor_add_one (r/b))
  exact ⟨by unfold oddsPeriodRem; linarith,by unfold oddsPeriodRem; linarith⟩

theorem oddsPeriodRem_of_mem {b r : ℝ} (hb : 0<b) (hr : r∈Ico (0:ℝ) b) :
    oddsPeriodRem b r=r := by
  have hf := Int.floor_eq_zero_iff.2
    (show r/b∈Ico (0:ℝ) 1 from ⟨div_nonneg hr.1 hb.le,(div_lt_one₀ hb).2 hr.2⟩)
  rw [oddsPeriodRem,hf,Int.cast_zero,zero_mul,sub_zero]

theorem oddsPeriodRem_add_int_mul {b : ℝ} (hb : 0<b) (r : ℝ) (k : ℤ) :
    oddsPeriodRem b (r+(k:ℝ)*b)=oddsPeriodRem b r := by
  have hratio : (r+(k:ℝ)*b)/b=r/b+k := by rw [add_div,mul_div_cancel_right₀ _ hb.ne']
  rw [oddsPeriodRem,hratio,Int.floor_add_intCast,Int.cast_add]
  unfold oddsPeriodRem
  ring

theorem oddsPeriodRem_reduce_shift {b : ℝ} (hb : 0<b) (r t : ℝ) :
    oddsPeriodRem b (r+t)=oddsPeriodRem b (oddsPeriodRem b r+t) := by
  have he : r+t=(oddsPeriodRem b r+t)+(⌊r/b⌋:ℝ)*b := by unfold oddsPeriodRem; ring
  rw [he,oddsPeriodRem_add_int_mul hb]

theorem odds_periodic_lift_Lipschitz
    (G : ℝ→ℝ) {b : ℝ} (hb : 0<b) {K : ℝ≥0}
    (hG : ∀ x∈Icc (0:ℝ) b,∀ y∈Icc (0:ℝ) b,abs (G x-G y)≤(K:ℝ)*abs (x-y))
    (he : G b=G 0) :
    LipschitzWith K (G ∘ oddsPeriodRem b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  suffices h : ∀ u v : ℝ,u≤v →
      abs (G (oddsPeriodRem b u)-G (oddsPeriodRem b v))≤(K:ℝ)*(v-u) by
    change abs (G (oddsPeriodRem b x)-G (oddsPeriodRem b y))≤(K:ℝ)*abs (x-y)
    rcases le_total x y with hxy|hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub]
      exact h x y hxy
    · rw [abs_sub_comm (G (oddsPeriodRem b x)),abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact h y x hyx
  intro u v huv
  let U := oddsPeriodRem b u
  let V := oddsPeriodRem b v
  have hU : U∈Icc (0:ℝ) b := Ico_subset_Icc_self (oddsPeriodRem_mem hb u)
  have hV : V∈Icc (0:ℝ) b := Ico_subset_Icc_self (oddsPeriodRem_mem hb v)
  have hfl : ⌊u/b⌋≤⌊v/b⌋ := Int.floor_mono (div_le_div_of_nonneg_right huv hb.le)
  change abs (G U-G V)≤_
  rcases hfl.eq_or_lt with hf|hf
  · have hUV : U-V=u-v := by simp [U,V,oddsPeriodRem,hf,sub_sub_sub_cancel_right]
    have h := hG U hU V hV
    rwa [hUV,abs_of_nonpos (sub_nonpos.mpr huv),neg_sub] at h
  · have hfl' : (⌊u/b⌋:ℝ)+1≤(⌊v/b⌋:ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hf
    have hD : (b-U)+V≤v-u := by
      dsimp [U,V,oddsPeriodRem]
      nlinarith [mul_le_mul_of_nonneg_right hfl' hb.le]
    have hG1 := hG U hU b ⟨hb.le,le_rfl⟩
    have hG2 := hG 0 ⟨le_rfl,hb.le⟩ V hV
    rw [abs_of_nonpos (sub_nonpos.mpr hU.2),neg_sub] at hG1
    rw [zero_sub,abs_neg,abs_of_nonneg hV.1] at hG2
    rw [show G U-G V=(G U-G b)+(G 0-G V) by linarith [he]]
    exact (abs_add_le _ _).trans ((add_le_add hG1 hG2).trans_eq
      (mul_add (K:ℝ) (b-U) V).symm |>.trans (mul_le_mul_of_nonneg_left hD K.property))

#print axioms odds_periodic_lift_Lipschitz

theorem odds_periodic_lift_approximate_shift
    (γ H : ℝ→ℝ) {B b₀ b : ℝ}
    (hb₀ : 0<b₀) (hb : b∈Icc b₀ B)
    (hH : ∀ t∈Icc (0:ℝ) B,0≤H t)
    (hγ : ∀ x y : ℝ,0≤x → 0≤y →abs (γ x-γ y)≤2*abs (x-y))
    (hstep : ∀ r t : ℝ,r∈Icc (0:ℝ) (2*B) → t∈Icc (0:ℝ) B →
      abs (γ (r+t)-γ r)≤Real.exp r*H t) :
    ∃ Γ : ℝ→ℝ,LipschitzWith 4 Γ ∧ Γ 0=γ 0 ∧
      (∀ r∈Icc (0:ℝ) b,abs (Γ r-γ r)≤H b) ∧
      (∀ r,abs (Γ r-Γ 0)≤4*B) ∧
      ∀ t∈Icc (0:ℝ) B,∀ r : ℝ,abs (Γ (r+t)-Γ r)≤
        (Real.exp (2*B)*(1+2*B/b₀)+1)*(H t+H b) := by
  have hb' : 0<b := hb₀.trans_le hb.1
  have hB : 0<B := hb'.trans_le hb.2
  have hbI : b∈Icc (0:ℝ) B := ⟨hb'.le,hb.2⟩
  let k := γ b-γ 0
  have hk : abs k≤H b := by
    have h := hstep 0 b ⟨le_rfl,by linarith⟩ hbI
    simpa [k] using h
  have hk' : abs k≤2*b := by
    have h := hγ b 0 hb'.le le_rfl
    simpa [k,abs_of_nonneg hb'.le] using h
  let G (r : ℝ) := γ r-(r/b)*k
  have hGend : G b=G 0 := by
    simp [G,k,hb'.ne']
  have hG (x : ℝ) (hx : x∈Icc (0:ℝ) b) (y : ℝ) (hy : y∈Icc (0:ℝ) b) :
      abs (G x-G y)≤(4:ℝ)*abs (x-y) := by
    change abs ((γ x-(x/b)*k)-(γ y-(y/b)*k))≤_
    rw [show ((γ x-(x/b)*k)-(γ y-(y/b)*k)) =
      (γ x-γ y)+((y-x)/b)*k by ring]
    apply (abs_add_le _ _).trans
    have h1 := hγ x y hx.1 hy.1
    have h2 : abs (((y-x)/b)*k)≤2*abs (x-y) := by
      rw [abs_mul,abs_div,abs_of_nonneg hb'.le,abs_sub_comm y x]
      have H := mul_le_mul_of_nonneg_left hk' (div_nonneg (abs_nonneg (x-y)) hb'.le)
      apply H.trans_eq
      field_simp
    linarith
  let Γ := G ∘ oddsPeriodRem b
  have hΓ : LipschitzWith 4 Γ := odds_periodic_lift_Lipschitz G hb' (by exact hG) hGend
  have hΓeq (x : ℝ) (hx : x∈Icc (0:ℝ) b) : Γ x=G x := by
    change G (oddsPeriodRem b x)=G x
    rcases hx.2.eq_or_lt with he|he
    · subst x
      have h0 := oddsPeriodRem_add_int_mul hb' 0 1
      have hrem : oddsPeriodRem b b=0 := by
        simpa [oddsPeriodRem_of_mem hb' (show (0:ℝ)∈Ico 0 b from ⟨le_rfl,hb'⟩)] using h0
      rw [hrem,hGend]
    · rw [oddsPeriodRem_of_mem hb' ⟨hx.1,he⟩]
  have hΓ0 : Γ 0=γ 0 := (hΓeq 0 ⟨le_rfl,hb'.le⟩).trans (by simp [G])
  refine ⟨Γ,hΓ,hΓ0,?_,?_,?_⟩
  · intro r hr
    rw [hΓeq r hr]
    change abs (γ r - r/b*k - γ r)≤_
    rw [show γ r-r/b*k-γ r= -(r/b*k) by ring,abs_neg,abs_mul,
      abs_of_nonneg (div_nonneg hr.1 hb'.le)]
    exact (mul_le_mul_of_nonneg_right ((div_le_one₀ hb').2 hr.2) (abs_nonneg k)).trans
      (by simpa using hk)
  · intro r
    let x := oddsPeriodRem b r
    have hx := oddsPeriodRem_mem hb' r
    have he : Γ r=Γ x := by
      change G x=G (oddsPeriodRem b x)
      rw [oddsPeriodRem_of_mem hb' hx]
    have h := hΓ.dist_le_mul x 0
    rw [Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hx.1] at h
    rw [he]
    exact h.trans (by norm_num; linarith [hx.2,hb.2])
  · intro t ht r
    let x := oddsPeriodRem b r
    let y := oddsPeriodRem b (x+t)
    let n := (⌊(x+t)/b⌋ : ℤ).toNat
    have hx := oddsPeriodRem_mem hb' r
    have hy := oddsPeriodRem_mem hb' (x+t)
    have hn : (n:ℝ)=(⌊(x+t)/b⌋:ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.2 (div_nonneg (add_nonneg hx.1 ht.1) hb'.le))
    have hxy : x+t=y+(n:ℝ)*b := by simp [y,oddsPeriodRem,hn]
    have hxt : x+t≤2*B := by linarith [hx.2,ht.2,hb.2]
    have hnb : (n:ℝ)*b≤2*B := by linarith [hy.1]
    have hnB : (n:ℝ)≤2*B/b₀ := by
      apply (le_div_iff₀ hb₀).2
      exact (mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg n)).trans hnb
    have hr₁ : abs (γ (x+t)-γ x)≤Real.exp (2*B)*H t :=
      (hstep x t ⟨hx.1,by linarith [hx.2,hb.2]⟩ ht).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith [hx.2,hb.2])) (hH t ht))
    have hr₂ (j : ℕ) (hj : j≤n) : abs (γ (y+(j:ℝ)*b)-γ y)≤(j:ℝ)*(Real.exp (2*B)*H b) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hj' : j≤n := (Nat.le_succ j).trans hj
        have ih' := ih hj'
        have ha : y+(j:ℝ)*b∈Icc (0:ℝ) (2*B) := by
          refine ⟨by positivity [hy.1],?_⟩
          have hJ : (j:ℝ)≤n := by exact_mod_cast hj'
          have hq := mul_le_mul_of_nonneg_right hJ hb'.le
          linarith
        have H := (hstep (y+(j:ℝ)*b) b ha hbI).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ha.2) (hH b hbI))
        rw [Nat.cast_succ,show y+((j:ℝ)+1)*b=(y+(j:ℝ)*b)+b by ring]
        rw [show γ (y+(j:ℝ)*b+b)-γ y=
          ((γ (y+(j:ℝ)*b+b)-γ (y+(j:ℝ)*b))+(γ (y+(j:ℝ)*b)-γ y)) by ring]
        exact (abs_add_le _ _).trans ((add_le_add H ih').trans_eq (by ring))
    have hr₂' : abs (γ y-γ (x+t))≤(2*B/b₀)*(Real.exp (2*B)*H b) := by
      rw [abs_sub_comm, hxy]
      exact (hr₂ n le_rfl).trans (mul_le_mul_of_nonneg_right hnB
        (mul_nonneg (Real.exp_nonneg _) (hH b hbI)))
    have hr₃ : abs (((x-y)/b)*k)≤H b := by
      rw [abs_mul,abs_div,abs_of_nonneg hb'.le]
      have hxy' : abs (x-y)≤b := abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
      exact (mul_le_mul_of_nonneg_right ((div_le_one₀ hb').2 hxy') (abs_nonneg k)).trans
        (by simpa using hk)
    change abs (G (oddsPeriodRem b (r+t))-G x)≤_
    rw [oddsPeriodRem_reduce_shift hb']
    change abs (G y-G x)≤_
    rw [show G y-G x=(γ y-γ (x+t))+(γ (x+t)-γ x)+((x-y)/b)*k by unfold G; ring]
    apply (abs_add_le _ _).trans
    apply (add_le_add (abs_add_le _ _) le_rfl).trans
    have ht0 := hH t ht
    have hb0 := hH b hbI
    have C0 : 0≤2*B/b₀ := by positivity
    have Ce : 0≤Real.exp (2*B) := Real.exp_nonneg _
    nlinarith [hr₁,hr₂',hr₃,mul_nonneg C0 (mul_nonneg Ce ht0),mul_nonneg Ce hb0]

#print axioms odds_periodic_lift_approximate_shift

theorem odds_log_rescaling_periodic_approximation
    (F H : ℝ→ℝ) {B b₀ b u : ℝ} (hb₀ : 0<b₀) (hb : b∈Icc b₀ B)
    (hu : u∈Icc (0:ℝ) 1)
    (hF : ∀ v∈Icc (0:ℝ) 1,F v∈Icc (0:ℝ) v)
    (hLip : ∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,abs (F x-F y)≤abs (x-y))
    (hH : ∀ t∈Icc (0:ℝ) B,0≤H t)
    (hstep : ∀ v t : ℝ, v∈Icc (0:ℝ) 1 → t∈Icc (0:ℝ) B →
      abs (Real.exp t*F (v*Real.exp (-t))-F v)≤H t) :
    ∃ Γ : ℝ→ℝ,LipschitzWith 4 Γ ∧ Γ 0=F u ∧
      (∀ r∈Icc (0:ℝ) b,abs (Γ r-Real.exp r*F (u*Real.exp (-r)))≤H b) ∧
      (∀ r,abs (Γ r-Γ 0)≤4*B) ∧
      ∀ t∈Icc (0:ℝ) B,∀ r : ℝ,abs (Γ (r+t)-Γ r)≤
        (Real.exp (2*B)*(1+2*B/b₀)+1)*(H t+H b) := by
  let γ (r : ℝ) := Real.exp r*F (u*Real.exp (-r))
  have hγ (r s : ℝ) (hr : 0≤r) (hs : 0≤s) : abs (γ r-γ s)≤2*abs (r-s) :=
    scalar_dilation_uniform_in_exponent F hF hLip hu hr hs
  have hγstep (r t : ℝ) (hr : r∈Icc (0:ℝ) (2*B)) (ht : t∈Icc (0:ℝ) B) :
      abs (γ (r+t)-γ r)≤Real.exp r*H t := by
    let v := u*Real.exp (-r)
    have hv : v∈Icc (0:ℝ) 1 :=
      ⟨mul_nonneg hu.1 (Real.exp_nonneg _),(mul_le_mul_of_nonneg_right hu.2
        (Real.exp_nonneg _)).trans (by rw [one_mul]; exact Real.exp_le_one_iff.2 (neg_nonpos.mpr hr.1))⟩
    have he : γ (r+t)-γ r=Real.exp r*(Real.exp t*F (v*Real.exp (-t))-F v) := by
      unfold γ v
      rw [Real.exp_add,mul_assoc,mul_assoc u,←Real.exp_add,show -(r+t)= -r+ -t by ring,mul_sub]
    rw [he,abs_mul,abs_of_nonneg (Real.exp_nonneg r)]
    exact mul_le_mul_of_nonneg_left (hstep v t hv ht) (Real.exp_nonneg r)
  obtain ⟨Γ,hΓ,hΓ0,happrox,hR,hshift⟩ :=
    odds_periodic_lift_approximate_shift γ H hb₀ hb hH hγ hγstep
  exact ⟨Γ,hΓ,hΓ0.trans (by simp [γ]),happrox,hR,hshift⟩

#print axioms odds_log_rescaling_periodic_approximation

theorem distributedOddsRate_le_empty_word
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B : ℝ} (hB : 0≤B) (z : ℝ≥0∞) :
    distributedOddsRate σ B z≤ENNReal.ofReal B := by
  classical
  let e : OddsTape B := (fun _ => true,fun _ => (false,⟨0,le_rfl,hB⟩))
  have hStop : e∈odStop 0 := ⟨fun n hn=>(Nat.not_lt_zero n hn).elim,rfl⟩
  let p : ProbabilityMeasure (OddsTape B) := ⟨Measure.dirac e,inferInstance⟩
  have hcnt : tapeCounts (p:Measure (OddsTape B))≤(0:ℝ≥0∞) • σ := by
    have hbad (j : ℕ) : e∉odActive j := fun h=>Bool.noConfusion (h 0 (Nat.zero_le _))
    rw [zero_smul]
    apply le_of_eq
    apply Measure.measure_univ_eq_zero.1
    rw [tapeCounts_apply _ MeasurableSet.univ]
    apply ENNReal.tsum_eq_zero.2
    intro j
    change Measure.dirac e (odSize j ⁻¹' univ ∩ odActive j)=0
    rw [preimage_univ,univ_inter,Measure.dirac_apply' _ (isClopen_odActive B j).isOpen.measurableSet]
    simp [hbad j]
  unfold distributedOddsRate
  apply iSup_le
  intro w
  have hE : tapeError w.val (p:Measure (OddsTape B))=ENNReal.ofReal w.val := by
    change (∫⁻ x,ENNReal.ofReal (abs (w.val-odSum x)) ∂Measure.dirac e)=_
    have hme : Measurable (fun x : OddsTape B => ENNReal.ofReal (abs (w.val-odSum x))) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_const.sub (measurable_odSum B)))
    rw [lintegral_dirac' _ hme,odSum_eq hStop]
    simp [odValue,abs_of_nonneg w.property.1]
  have hS : oddsStepScore σ B w.val z≤ENNReal.ofReal w.val := by
    unfold oddsStepScore
    exact sInf_le ⟨p,0,hcnt,by rw [hE,mul_zero,add_zero]⟩
  exact hS.trans (ENNReal.ofReal_le_ofReal w.property.2)

theorem local_odds_scaling_bound_by_translation_rate
    (σ : Measure ℝ) [IsProbabilityMeasure σ] (F H : ℝ→ℝ)
    {B b₀ b u d : ℝ} (hb₀ : 0<b₀) (hb : b∈Icc b₀ B)
    (hσ : σ (Icc (0:ℝ) B)ᶜ=0) (hu : u∈Icc (0:ℝ) 1)
    (hF : ∀ v∈Icc (0:ℝ) 1,F v∈Icc (0:ℝ) v)
    (hLip : ∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,abs (F x-F y)≤abs (x-y))
    (hH : ∀ t∈Icc (0:ℝ) B,0≤H t) (hHi : Integrable H σ)
    (hstep : ∀ v t : ℝ, v∈Icc (0:ℝ) 1 → t∈Icc (0:ℝ) B →
      abs (Real.exp t*F (v*Real.exp (-t))-F v)≤H t)
    (hd : 0<d) (hbudget : (∫ t,H t ∂σ)+H b≤d) :
    let C := (Real.exp (2*B)*(1+2*B/b₀)+1)
    ∀ r∈Icc (0:ℝ) b,abs (Real.exp r*F (u*Real.exp (-r))-F u)≤
      H b+4*(distributedOddsRate σ B (ENNReal.ofReal (C*d))).toReal := by
  obtain ⟨Γ,hΓ,hΓ0,happrox,hR,hshift⟩ :=
    odds_log_rescaling_periodic_approximation F H hb₀ hb hu hF hLip hH hstep
  let C := Real.exp (2*B)*(1+2*B/b₀)+1
  have hB : 0<B := hb₀.trans_le (hb.1.trans hb.2)
  have hC : 0<C := by dsimp [C]; positivity
  let f (x : ℝ) := abs (Γ x-Γ 0)/4
  have f0 : f 0=0 := by simp [f]
  have hf (x : ℝ) : f x∈Icc (0:ℝ) B := ⟨by unfold f; positivity, (div_le_iff₀ (by norm_num)).2
    (by nlinarith [hR x])⟩
  have habs (x y : ℝ) : abs (f x-f y)≤abs (Γ x-Γ y)/4 := by
    have hh := abs_abs_sub_abs_le_abs_sub (Γ x-Γ 0) (Γ y-Γ 0)
    rw [sub_sub_sub_cancel_right] at hh
    unfold f
    rw [←sub_div,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤4)]
    exact div_le_div_of_nonneg_right hh (by norm_num)
  have hfl : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul]
    have h := hΓ.dist_le_mul x y
    rw [Real.dist_eq,Real.dist_eq] at h
    exact (habs x y).trans ((div_le_iff₀ (by norm_num : (0:ℝ)<4)).2 (by
      push_cast at h
      linarith))
  have hmod (t : ℝ) (ht : t∈Icc (0:ℝ) B) :
      oddsTranslationModulus f t≤C*(H t+H b) := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨x,rfl⟩
    have he := habs (x+t) x
    exact he.trans ((div_le_iff₀ (by norm_num : (0:ℝ)<4)).2 (by
      have h := hshift t ht x
      change abs (Γ (x+t)-Γ x)≤C*(H t+H b) at h
      nlinarith [mul_nonneg hC.le (add_nonneg (hH t ht) (hH b ⟨(hb₀.trans_le hb.1).le,hb.2⟩))]))
  have hfint : (∫ t,oddsTranslationModulus f t ∂σ)≤C*d := by
    have hcon : Integrable (fun _ : ℝ=>H b) σ := integrable_const _
    have ha : ∀ᵐ t ∂σ,t∈Icc (0:ℝ) B := by rwa [ae_iff]
    calc
      _ ≤ ∫ t,C*(H t+H b) ∂σ := integral_mono_ae (oddsTranslationModulus_integrable σ hf hfl)
        ((hHi.add hcon).const_mul _) (by filter_upwards [ha] with t ht using hmod t ht)
      _ = C*((∫ t,H t ∂σ)+H b) := by
        rw [integral_const_mul,integral_add hHi hcon,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget hC.le
  have hCd : 0<C*d := mul_pos hC hd
  change ∀ r∈Icc (0:ℝ) b,abs (Real.exp r*F (u*Real.exp (-r))-F u)≤
    H b+4*(distributedOddsRate σ B (ENNReal.ofReal (C*d))).toReal
  intro r hr
  have hs : ENNReal.ofReal (f r)≤distributedOddsRate σ B (ENNReal.ofReal (C*d)) := by
    rw [distributedOddsRate_eq_translation_dual σ hCd hσ]
    exact le_sSup ⟨r,f,⟨hr.1,hr.2.trans hb.2⟩,hfl,f0,hf,hfint,rfl⟩
  have hrR := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (distributedOddsRate_le_empty_word σ hB.le _)) hs
  rw [ENNReal.toReal_ofReal (hf r).1] at hrR
  have hdiff := happrox r hr
  have hh := abs_sub_comm (Γ r) (Real.exp r*F (u*Real.exp (-r)))
  rw [hh] at hdiff
  rw [←hΓ0,show (Real.exp r*F (u*Real.exp (-r))-Γ 0)=
    (Real.exp r*F (u*Real.exp (-r))-Γ r)+(Γ r-Γ 0) by ring]
  exact (abs_add_le _ _).trans (add_le_add hdiff (by unfold f at hrR; linarith))

#print axioms local_odds_scaling_bound_by_translation_rate

end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

theorem finite_half_budget_subset {I : Type*} (w : I→ℝ) (s : Finset I)
    (hW : ∀ i∈s,w i∈Icc (0:ℝ) 1) (hM : 1/2≤∑ i∈s,w i) :
    ∃ b⊆s,(∑ i∈b,w i)∈Icc (1/2:ℝ) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num at hM
  | @insert a S ha ih =>
    have hWa := hW a (Finset.mem_insert_self _ _)
    have hWS : ∀ i∈S,w i∈Icc (0:ℝ) 1 := fun i hi => hW i (Finset.mem_insert_of_mem hi)
    by_cases hS : 1/2≤∑ i∈S,w i
    · obtain ⟨b,hb,hBw⟩ := ih hWS hS
      exact ⟨b,hb.trans (Finset.subset_insert _ _),hBw⟩
    · by_cases hA : 1/2≤w a
      · exact ⟨{a},Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _),by
          simpa only [Finset.sum_singleton] using (show w a∈Icc (1/2:ℝ) 1 from ⟨hA,hWa.2⟩)⟩
      · refine ⟨insert a S,subset_rfl,hM,?_⟩
        rw [Finset.sum_insert ha]
        linarith

theorem finite_bin_payoff_budget {I : Type*} (w y : I→ℝ) (s : Finset I)
    {a : ℝ} (ha : 0≤a) (hw : ∀ i∈s,w i∈Icc (0:ℝ) 1)
    (hcap : ∀ t⊆s,(∑ i∈t,w i)≤1 → (∑ i∈t,y i)≤a) :
    (∑ i∈s,y i)≤a*(1+2*(∑ i∈s,w i)) := by
  classical
  revert hw hcap
  refine Finset.strongInductionOn s ?_
  intro s ih hw hcap
  by_cases hs : (∑ i∈s,w i)≤1
  · exact (hcap s subset_rfl hs).trans (by
      have h0 : 0≤∑ i∈s,w i := Finset.sum_nonneg fun i hi=>(hw i hi).1
      nlinarith [mul_nonneg ha h0])
  · obtain ⟨b,hb,hBw⟩ := finite_half_budget_subset w s hw (by linarith)
    have hB : b.Nonempty := by
      by_contra! hn
      rw [hn,Finset.sum_empty] at hBw
      norm_num at hBw
    have hd : s\b⊂s := Finset.sdiff_ssubset (by exact hb) hB
    have h₁ := hcap b hb hBw.2
    have h₂ := ih (s\b) hd (fun i hi => hw i (Finset.sdiff_subset hi))
      (fun t ht hT => hcap t (ht.trans Finset.sdiff_subset) hT)
    rw [←Finset.sum_sdiff hb,←Finset.sum_sdiff hb (f:=w)]
    have h₃ := mul_nonneg ha (sub_nonneg.2 (show 1≤2*(∑ i∈b,w i) by linarith [hBw.1]))
    nlinarith

#print axioms finite_bin_payoff_budget

theorem finite_rescaling_active_weight
    {I : Type*} (p : I→ℝ) (n : I→ℕ) (s : Finset I) (N : ℕ)
    (hp : ∀ i∈s,0≤p i) :
    (∑ j∈Finset.range N,∑ i∈s.filter (fun i=>j<n i),p i)≤∑ i∈s,(n i:ℝ)*p i := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i hi
  rw [←Finset.sum_filter]
  have hs : (Finset.range N).filter (fun j=>j<n i)⊆Finset.range (n i) := by
    intro j hj
    exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
  apply (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _=>hp i hi)).trans_eq
  simp [nsmul_eq_mul]

theorem finite_geom_payoff_bound {q : ℝ} (h0 : 0≤q) (h1 : q<1) (N : ℕ) :
    (∑ j∈Finset.range N,q^j)≤(1-q)⁻¹ := by
  have H (k : ℕ) : (∑ j∈Finset.range k,q^j)*(1-q)=1-q^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,add_mul,ih,pow_succ]
      ring
  rw [←one_div]
  apply (le_div_iff₀ (sub_pos.mpr h1)).2
  rw [H N]
  exact sub_le_self _ (pow_nonneg h0 _)

theorem finite_odds_rescaling_payoff
    {I : Type*} (p : I→ℝ) (n : I→ℕ) (E : ℕ→I→ℝ) (s : Finset I) (N : ℕ)
    {τ a : ℝ} (hτ : 1<τ) (ha : 0≤a) (hp : ∀ i∈s,0≤p i)
    (hlim : ∀ i∈s,τ^(n i)*p i≤1)
    (hcap : ∀ j : ℕ,∀ t⊆s.filter (fun i=>j<n i),
      (∑ i∈t,τ^(j+1)*p i)≤1 → (∑ i∈t,E j i)≤a) :
    (∑ j∈Finset.range N,(τ⁻¹)^j*(∑ i∈s.filter (fun i=>j<n i),E j i))≤
      a*((1-τ⁻¹)⁻¹+2*τ*(∑ i∈s,(n i:ℝ)*p i)) := by
  classical
  have hτ₀ : 0<τ := by linarith
  have hτ' : 0≤τ⁻¹ := inv_nonneg.2 hτ₀.le
  have hτ1 : τ⁻¹<1 := inv_lt_one_of_one_lt₀ hτ
  let S (j : ℕ) := s.filter (fun i=>j<n i)
  have hlevel (j : ℕ) : (τ⁻¹)^j*(∑ i∈S j,E j i)≤
      a*((τ⁻¹)^j+2*τ*(∑ i∈S j,p i)) := by
    have hW (i : I) (hi : i∈S j) : τ^(j+1)*p i∈Icc (0:ℝ) 1 := by
      obtain ⟨his,hij⟩ := Finset.mem_filter.1 hi
      refine ⟨mul_nonneg (pow_nonneg hτ₀.le _) (hp i his),?_⟩
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hτ.le (Nat.succ_le_of_lt hij))
        (hp i his)).trans (hlim i his)
    have h := finite_bin_payoff_budget (fun i=>τ^(j+1)*p i) (E j) (S j) ha hW (hcap j)
    apply (mul_le_mul_of_nonneg_left h (pow_nonneg hτ' _)).trans_eq
    have hfactor : (τ⁻¹)^j*τ^(j+1)=τ := by
      rw [pow_succ,←mul_assoc,←mul_pow,inv_mul_cancel₀ hτ₀.ne',one_pow,one_mul]
    rw [←Finset.mul_sum]
    calc
      _ = a*((τ⁻¹)^j+2*((τ⁻¹)^j*τ^(j+1))*(∑ i∈S j,p i)) := by ring
      _ = _ := by rw [hfactor]
  calc
    _ ≤ ∑ j∈Finset.range N,a*((τ⁻¹)^j+2*τ*(∑ i∈S j,p i)) :=
      Finset.sum_le_sum fun j _=>hlevel j
    _ = a*((∑ j∈Finset.range N,(τ⁻¹)^j)+2*τ*(∑ j∈Finset.range N,∑ i∈S j,p i)) := by
      rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
      (finite_geom_payoff_bound hτ' hτ1 N) (mul_le_mul_of_nonneg_left
        (finite_rescaling_active_weight p n s N hp) (by positivity))) ha

#print axioms finite_odds_rescaling_payoff

noncomputable def oddsScalingLevel (b p : ℝ) : ℕ :=
  ⌊(-Real.log p)/b⌋₊

theorem oddsScalingLevel_bounds {b p : ℝ} (hb : 0<b) (hp : p∈Ioc (0:ℝ) 1) :
    (oddsScalingLevel b p:ℝ)*b≤-Real.log p ∧
    -Real.log p<((oddsScalingLevel b p:ℝ)+1)*b := by
  have h : 0≤-Real.log p/b := div_nonneg (neg_nonneg.mpr (Real.log_nonpos hp.1.le hp.2)) hb.le
  exact ⟨(le_div_iff₀ hb).1 (Nat.floor_le h),(div_lt_iff₀ hb).1 (Nat.lt_floor_add_one _)⟩

theorem oddsScalingLevel_last_weight {b p : ℝ} (hb : 0<b) (hp : p∈Ioc (0:ℝ) 1) :
    Real.exp b^(oddsScalingLevel b p)*p∈Icc (Real.exp (-b)) 1 := by
  obtain ⟨hlo,hhi⟩ := oddsScalingLevel_bounds hb hp
  rw [show Real.exp b^(oddsScalingLevel b p)*p=
      Real.exp ((oddsScalingLevel b p:ℝ)*b+Real.log p) by
    rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log hp.1]]
  exact ⟨Real.exp_le_exp.2 (by linarith),by rw [Real.exp_le_one_iff]; linarith⟩

theorem oddsScalingLevel_weighted_entropy {I : Type*} (s : Finset I) (p : I→ℝ)
    {b : ℝ} (hb : 0<b) (hp : ∀ i∈s,p i∈Ioc (0:ℝ) 1) :
    (∑ i∈s,(oddsScalingLevel b (p i):ℝ)*p i) ≤ (∑ i∈s, -p i*Real.log (p i))/b := by
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro i hi
  apply (le_div_iff₀ hb).2
  have h := (oddsScalingLevel_bounds hb (hp i hi)).1
  nlinarith [mul_le_mul_of_nonneg_right h (hp i hi).1.le]

theorem abs_sub_le_sum_adjacent_costs (a : ℕ→ℝ) (n : ℕ) :
    abs (a 0-a n)≤∑ j∈Finset.range n,abs (a j-a (j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,
      show a 0-a (n+1)=(a 0-a n)+(a n-a (n+1)) by ring]
    exact (abs_add_le _ _).trans (add_le_add ih le_rfl)

theorem scaled_atom_path_telescope (F : ℝ→ℝ) {p τ : ℝ} (hτ : 0<τ) (n : ℕ) :
    abs (F p-(τ⁻¹)^n*F (τ^n*p))≤
      ∑ j∈Finset.range n,(τ⁻¹)^j*(abs (τ*F (τ^j*p)-F (τ^(j+1)*p))/τ) := by
  let u (j : ℕ) := (τ⁻¹)^j*F (τ^j*p)
  have h := abs_sub_le_sum_adjacent_costs u n
  have e : u 0=F p := by simp [u]
  rw [e] at h
  apply h.trans_eq
  apply Finset.sum_congr rfl
  intro j _
  have he : u j-u (j+1)=(τ⁻¹)^j*((τ*F (τ^j*p)-F (τ^(j+1)*p))/τ) := by
    unfold u
    rw [pow_succ (τ⁻¹)]
    field_simp
  rw [he,abs_mul,abs_div,abs_of_nonneg (by positivity : 0≤ (τ⁻¹)^j),abs_of_nonneg hτ.le]

theorem finite_odds_entropy_rescaling
    {I : Type*} (p : I→ℝ) (F : I→ℝ→ℝ) (s : Finset I) {b a ℓ : ℝ} (hb : 0<b)
    (ha : 0≤a) (_hℓ : 0≤ℓ) (hp : ∀ i∈s,p i∈Ioc (0:ℝ) 1)
    (hS : (∑ i∈s,p i)=1)
    (hfinal : ∀ i∈s,∀ v∈Icc (Real.exp (-b)) 1,abs (F i v-v*F i 1)≤ℓ*v)
    (hcap : ∀ j : ℕ,∀ t⊆s.filter (fun i=>j<oddsScalingLevel b (p i)),
      (∑ i∈t,Real.exp b^(j+1)*p i)≤1 →
      (∑ i∈t,abs (Real.exp b*F i (Real.exp b^j*p i)-F i (Real.exp b^(j+1)*p i))/Real.exp b)≤a) :
    (∑ i∈s,abs (F i (p i)-p i*F i 1)) ≤
      a*((1-(Real.exp b)⁻¹)⁻¹+2*Real.exp b*((∑ i∈s,-p i*Real.log (p i))/b))+ℓ := by
  classical
  let n (i : I) := oddsScalingLevel b (p i)
  let τ := Real.exp b
  have hτ : 1<τ := Real.one_lt_exp_iff.2 hb
  have hτ₀ : 0<τ := Real.exp_pos _
  let E (j : ℕ) (i : I) := abs (τ*F i (τ^j*p i)-F i (τ^(j+1)*p i))/τ
  let N := ∑ i∈s,n i
  have hN (i : I) (hi : i∈s) : n i≤N := Finset.single_le_sum (fun _ _=>zero_le) hi
  have ht (i : I) (hi : i∈s) : abs (F i (p i)-p i*F i 1)≤
      (∑ j∈Finset.range (n i),(τ⁻¹)^j*E j i)+ℓ*p i := by
    have hk : (τ⁻¹)^(n i)*(τ^(n i)*p i)=p i := by
      rw [←mul_assoc,←mul_pow,inv_mul_cancel₀ hτ₀.ne',one_pow,one_mul]
    have h := hfinal i hi _ (oddsScalingLevel_last_weight hb (hp i hi))
    change abs (F i (τ^(n i)*p i)-τ^(n i)*p i*F i 1)≤ℓ*(τ^(n i)*p i) at h
    have h' := mul_le_mul_of_nonneg_left h (pow_nonneg (inv_nonneg.2 hτ₀.le) (n i))
    rw [show (τ⁻¹)^(n i)*(ℓ*(τ^(n i)*p i))=ℓ*p i by rw [mul_left_comm,hk],←abs_of_nonneg
      (show 0≤(τ⁻¹)^(n i) by positivity),←abs_mul] at h'
    have hz : (τ⁻¹)^(n i)*(F i (τ^(n i)*p i)-τ^(n i)*p i*F i 1)=
        (τ⁻¹)^(n i)*F i (τ^(n i)*p i)-p i*F i 1 := by rw [mul_sub,←mul_assoc,hk]
    rw [hz] at h'
    rw [show F i (p i)-p i*F i 1=
      (F i (p i)-(τ⁻¹)^(n i)*F i (τ^(n i)*p i))+
        ((τ⁻¹)^(n i)*F i (τ^(n i)*p i)-p i*F i 1) by ring]
    exact (abs_add_le _ _).trans (add_le_add (scaled_atom_path_telescope (F i) hτ₀ (n i)) h')
  have he : (∑ i∈s,∑ j∈Finset.range (n i), (τ⁻¹)^j*E j i)=
      ∑ j∈Finset.range N,(τ⁻¹)^j*(∑ i∈s.filter (fun i=>j<n i),E j i) := by
    have hfilter (i : I) (hi : i∈s) : (Finset.range N).filter (fun j=>j<n i)=Finset.range (n i) := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_range]
      exact ⟨And.right,fun h=>⟨h.trans_le (hN i hi),h⟩⟩
    simp only [Finset.mul_sum,Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [←hfilter i hi,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all
  have hbound := finite_odds_rescaling_payoff p n E s N hτ ha
    (fun i hi=>(hp i hi).1.le) (fun i hi=>(oddsScalingLevel_last_weight hb (hp i hi)).2) hcap
  calc
    _ ≤ ∑ i∈s,((∑ j∈Finset.range (n i),(τ⁻¹)^j*E j i)+ℓ*p i) :=
      Finset.sum_le_sum ht
    _ ≤ a*((1-τ⁻¹)⁻¹+2*τ*(∑ i∈s,(n i:ℝ)*p i))+ℓ := by
      rw [Finset.sum_add_distrib,he,←Finset.mul_sum,hS,mul_one]
      exact add_le_add hbound le_rfl
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (oddsScalingLevel_weighted_entropy s p hb hp)
        (by positivity : 0≤2*τ))) ha) le_rfl

#print axioms finite_odds_entropy_rescaling

end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder


namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open scoped BigOperators
open InvariantsUniversality.MeasureGeometry.OddsSubgroups

theorem odds_last_scale_ae_prior
    (σ : Measure ℝ) [IsProbabilityMeasure σ] (F H : ℝ→ℝ)
    {B b₀ b d : ℝ} (hb₀ : 0<b₀) (hb : b∈Icc b₀ B)
    (hσ : σ (Icc (0:ℝ) B)ᶜ=0)
    (hF : ∀ v∈Icc (0:ℝ) 1,F v∈Icc (0:ℝ) v)
    (hLip : ∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,abs (F x-F y)≤abs (x-y))
    (hH : ∀ t,0≤H t) (hHi : Integrable H σ)
    (hBStep : ∀ v∈Icc (0:ℝ) 1,abs (Real.exp b*F (v*Real.exp (-b))-F v)≤H b)
    (hStep : ∀ᵐ t ∂σ,∀ v∈Icc (0:ℝ) 1,abs (Real.exp t*F (v*Real.exp (-t))-F v)≤H t)
    (hd : 0<d) (hbudget : (∫ t,H t ∂σ)+H b≤d) :
    let C := (Real.exp (2*B)*(1+2*B/b₀)+1)
    ∀ v∈Icc (Real.exp (-b)) 1,abs (F v-v*F 1)≤
      (H b+4*(distributedOddsRate σ B (ENNReal.ofReal (C*d))).toReal)*v := by
  classical
  let A : Set ℝ := {t | ∀ v∈Icc (0:ℝ) 1,abs (Real.exp t*F (v*Real.exp (-t))-F v)≤H t}
  let K (t : ℝ) := if t∈A then H t else 1
  have hK : K=ᵐ[σ]H := by
    filter_upwards [hStep] with t ht
    have hx : t∈A := ht
    simp [K,hx]
  have hKb : K b=H b := by
    have hb' : b∈A := hBStep
    simp [K,hb']
  have hK0 (t : ℝ) : 0≤K t := by
    unfold K
    split
    · exact hH t
    · exact zero_le_one
  have hKstep (v t : ℝ) (hv : v∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) B) :
      abs (Real.exp t*F (v*Real.exp (-t))-F v)≤K t := by
    by_cases htA : t∈A
    · simpa [K,htA] using htA v hv
    have hMul : Real.exp t*(v*Real.exp (-t))=v := by
      rw [mul_left_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
    have htE : Real.exp (-t)≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)
    have hv' : v*Real.exp (-t)∈Icc (0:ℝ) 1 :=
      ⟨mul_nonneg hv.1 (Real.exp_nonneg _), (mul_le_mul_of_nonneg_left htE hv.1).trans (by simpa using hv.2)⟩
    have hFV := hF v hv
    have hFV' := hF _ hv'
    have hNonneg : 0≤Real.exp t*F (v*Real.exp (-t)) := mul_nonneg (Real.exp_nonneg _) hFV'.1
    have hLe := (mul_le_mul_of_nonneg_left hFV'.2 (Real.exp_nonneg _)).trans_eq hMul
    simp only [K,ite_eq_right htA]
    exact abs_le.mpr ⟨by linarith [hFV.2,hFV.1,hv.2],by linarith [hFV.2,hFV.1,hv.2]⟩
  have hKBud : (∫ t,K t ∂σ)+K b≤d := by
    rw [integral_congr_ae hK,hKb]
    exact hbudget
  dsimp only
  intro v hv
  let r := -Real.log v
  have hv0 : 0<v := (Real.exp_pos _).trans_le hv.1
  have hrr : r∈Icc (0:ℝ) b := by
    refine ⟨neg_nonneg.mpr (Real.log_nonpos hv0.le hv.2),?_⟩
    have hh := Real.log_le_log (Real.exp_pos _) hv.1
    rw [Real.log_exp] at hh
    dsimp [r]
    linarith
  have hExp : Real.exp (-r)=v := by rw [show -r=Real.log v by simp [r],Real.exp_log hv0]
  have hh := local_odds_scaling_bound_by_translation_rate σ F K hb₀ hb hσ
    (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩) hF hLip (fun t _=>hK0 t) (hHi.congr hK.symm)
    hKstep hd hKBud r hrr
  rw [one_mul,hExp,hKb] at hh
  have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_nonneg (-r))
  have hEq : (Real.exp r*F v-F 1)*Real.exp (-r)=F v-v*F 1 := by
    have he : Real.exp r*Real.exp (-r)=1 := by
      rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
    calc
      _ = (Real.exp r*Real.exp (-r))*F v-Real.exp (-r)*F 1 := by ring
      _ = _ := by rw [he,hExp,one_mul]
  have hLe : abs (Real.exp r*F v-F 1)*Real.exp (-r)=abs (F v-v*F 1) := by
    rw [←abs_of_nonneg (Real.exp_nonneg (-r)),←abs_mul,hEq]
  rw [hLe,hExp] at hh'
  exact hh'

theorem finite_odds_entropy_le_log_count {I : Type*} (s : Finset I) (p : I→ℝ)
    (hP : ∀ i∈s,0<p i) (hSum : ∑ i∈s,p i=1) :
    (∑ i∈s,-p i*Real.log (p i))≤Real.log (s.card:ℝ) := by
  classical
  have hS : s.Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty] at hSum
    exact zero_ne_one hSum
  let k : ℝ := s.card
  have hk : 0<k := by
    change 0<(s.card:ℝ)
    exact_mod_cast Finset.card_pos.mpr hS
  have hl (i : I) (hi : i∈s) :
      -p i*Real.log (p i)-p i*Real.log k≤k⁻¹-p i := by
    have hip := hP i hi
    have hkp : 0<k*p i := mul_pos hk hip
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hkp)
    rw [Real.log_inv,Real.log_mul hk.ne' hip.ne'] at h
    have h' := mul_le_mul_of_nonneg_left h hip.le
    have he : p i*((k*p i)⁻¹-1)=k⁻¹-p i := by
      field_simp
    rw [he] at h'
    linarith
  have h := Finset.sum_le_sum hl
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,hSum,Finset.sum_const,
    nsmul_eq_mul,one_mul] at h
  change _≤k*k⁻¹-1 at h
  rw [mul_inv_cancel₀ hk.ne',sub_self,sub_nonpos] at h
  exact h

#print axioms odds_last_scale_ae_prior
#print axioms finite_odds_entropy_le_log_count
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder


namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open scoped BigOperators
open InvariantsUniversality.MeasureGeometry.OddsSubgroups

/-- The local logarithmic-rank rate, with the one common resource term
charged only to terminal rescalings. -/
theorem odds_finite_scalar_log_rank_bound
    {I : Type*} [Fintype I] (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (Q : I→ℝ→ℝ) (H : ℝ→ℝ) (v : I→ℝ)
    {B b₀ b d : ℝ} (hb₀ : 0<b₀) (hb : b∈Icc b₀ B)
    (hσ : σ (Icc (0:ℝ) B)ᶜ=0) (hv : ∀ k,0≤v k) (hS : ∑ k,v k=1)
    (hQ : ∀ k,∀ x∈Icc (0:ℝ) 1,Q k x∈Icc (0:ℝ) x)
    (hL : ∀ k,∀ x∈Icc (0:ℝ) 1,∀ y∈Icc (0:ℝ) 1,abs (Q k x-Q k y)≤abs (x-y))
    (hH : ∀ t,0≤H t) (hHi : Integrable H σ)
    (hBStep : ∀ J : Finset I,∀ w : I→ℝ,(∀ k∈J,0≤w k)→(∑ k∈J,w k)≤1→
      (∑ k∈J,abs (Real.exp b*Q k (w k*Real.exp (-b))-Q k (w k)))≤H b)
    (hStep : ∀ᵐ t ∂σ,∀ J : Finset I,∀ w : I→ℝ,(∀ k∈J,0≤w k)→(∑ k∈J,w k)≤1→
      (∑ k∈J,abs (Real.exp t*Q k (w k*Real.exp (-t))-Q k (w k)))≤H t)
    (hd : 0<d) (hBudget : (∫ t,H t ∂σ)+H b≤d) :
    let C := (Real.exp (2*B)*(1+2*B/b₀)+1)
    (∑ k,abs (Q k (v k)-v k*Q k 1))≤
      H b*((1-(Real.exp b)⁻¹)⁻¹+2*Real.exp b*(Real.log (Fintype.card I:ℝ)/b)+1)+
        4*(distributedOddsRate σ B (ENNReal.ofReal (C*d))).toReal := by
  classical
  dsimp only
  let S := Finset.univ.filter (fun k=>0<v k)
  let C := (Real.exp (2*B)*(1+2*B/b₀)+1)
  let L := H b+4*(distributedOddsRate σ B (ENNReal.ofReal (C*d))).toReal
  have hB0 : 0<b := hb₀.trans_le hb.1
  have hE : 0<Real.exp b := Real.exp_pos _
  have hE1 : 1≤Real.exp b := Real.one_le_exp_iff.mpr hB0.le
  have hSL : ∑ k∈S,v k=1 := by
    rw [Finset.sum_filter]
    have he (k : I) : (if 0<v k then v k else 0)=v k := by
      split
      · rfl
      · rename_i h
        exact (le_antisymm (le_of_not_gt h) (hv k)).symm
    simpa only [he] using hS
  have hV (k : I) (hk : k∈S) : v k∈Ioc (0:ℝ) 1 := by
    refine ⟨(Finset.mem_filter.mp hk).2,?_⟩
    exact (Finset.single_le_sum (f:=v) (fun j _=>hv j) (Finset.mem_univ k)).trans_eq hS
  have hB₁ (k : I) (w : ℝ) (hw : w∈Icc (0:ℝ) 1) :
      abs (Real.exp b*Q k (w*Real.exp (-b))-Q k w)≤H b := by
    have h := hBStep ({k}:Finset I) (fun _=>w) (fun _ _=>hw.1)
    simpa using h (by simpa using hw.2)
  have hT₁ (k : I) : ∀ᵐ t ∂σ,∀ w∈Icc (0:ℝ) 1,
      abs (Real.exp t*Q k (w*Real.exp (-t))-Q k w)≤H t := by
    filter_upwards [hStep] with t ht w hw
    have h := ht ({k}:Finset I) (fun _=>w) (fun _ _=>hw.1)
    simpa using h (by simpa using hw.2)
  have hf (k : I) (_hk : k∈S) : ∀ w∈Icc (Real.exp (-b)) 1,
      abs (Q k w-w*Q k 1)≤L*w :=
    odds_last_scale_ae_prior σ (Q k) H hb₀ hb hσ (hQ k) (hL k) hH hHi
      (hB₁ k) (hT₁ k) hd hBudget
  have hCap (j : ℕ) (J : Finset I) (hJS : J⊆S.filter (fun k=>j<oddsScalingLevel b (v k)))
      (hJ : (∑ k∈J,Real.exp b^(j+1)*v k)≤1) :
      (∑ k∈J,abs (Real.exp b*Q k (Real.exp b^j*v k)-Q k (Real.exp b^(j+1)*v k))/Real.exp b)≤H b := by
    have h := hBStep J (fun k=>Real.exp b^(j+1)*v k)
      (fun k _=>mul_nonneg (pow_nonneg hE.le _) (hv k)) hJ
    have hEq (k : I) : Real.exp b^(j+1)*v k*Real.exp (-b)=Real.exp b^j*v k := by
      rw [pow_succ,mul_right_comm _ _ (v k),mul_assoc,←Real.exp_add,add_neg_cancel,
        Real.exp_zero,mul_one]
    simp only [hEq] at h
    rw [←Finset.sum_div]
    have hMul : H b≤H b*Real.exp b := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hE1 (hH b)
    exact (div_le_iff₀ hE).mpr (h.trans hMul)
  have hFinal := finite_odds_entropy_rescaling v Q S hB0 (hH b)
    (add_nonneg (hH b) (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)) hV hSL hf hCap
  have hLeft : (∑ k∈S,abs (Q k (v k)-v k*Q k 1))=∑ k,abs (Q k (v k)-v k*Q k 1) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    split
    · rfl
    · rename_i hn
      have h0 : v k=0 := le_antisymm (le_of_not_gt hn) (hv k)
      have hz : Q k 0=0 := le_antisymm (hQ k 0 ⟨le_rfl,zero_le_one⟩).2
        (hQ k 0 ⟨le_rfl,zero_le_one⟩).1
      simp [h0,hz]
  have hc (k : I) (hk : k∈S) : 0<v k := (hV k hk).1
  have hLog := finite_odds_entropy_le_log_count S v hc hSL
  have hSpos : 0<(S.card:ℝ) := by
    have hs : S.Nonempty := by
      by_contra hs
      rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.sum_empty] at hSL
      exact zero_ne_one hSL
    exact_mod_cast Finset.card_pos.mpr hs
  have hCard : (S.card:ℝ)≤(Fintype.card I:ℝ) := by exact_mod_cast Finset.card_le_univ S
  have hLg := hLog.trans (Real.log_le_log hSpos hCard)
  rw [hLeft] at hFinal
  have hmono := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLg hB0.le)
      (mul_nonneg (by norm_num : (0:ℝ)≤2) hE.le)) (hH b)
  dsimp [L,C] at hFinal
  linarith

#print axioms odds_finite_scalar_log_rank_bound
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder





namespace InvariantsUniversality.MeasureGeometry.OddsSubgroups

theorem distributedOddsRate_multiply_le (σ : Measure ℝ) (B : ℝ)
    {c d z : ℝ≥0∞} (hc : 1≤c) (hcT : c≠∞) (hd : d≤c*z) :
    distributedOddsRate σ B d≤c*distributedOddsRate σ B z := by
  unfold distributedOddsRate
  rw [ENNReal.mul_iSup]
  apply iSup_mono
  intro w
  unfold oddsStepScore
  simp only [sInf_eq_iInf']
  rw [ENNReal.mul_iInf_of_ne (zero_lt_one.trans_le hc).ne' hcT]
  apply le_iInf
  rintro ⟨r,p,m,hm,rfl⟩
  apply iInf_le_of_le ⟨_,⟨p,m,hm,rfl⟩⟩
  rw [mul_add,←mul_assoc]
  have hh := mul_le_mul_left hc (tapeError w.val (p:Measure (OddsTape B)))
  rw [one_mul] at hh
  exact add_le_add hh (mul_le_mul_left hd m)

def UniformExactOddsPaths (σ : Measure ℝ) (B : ℝ) : Prop :=
  ∃ M : ℝ≥0∞, M≠∞ ∧ ∀ w∈Icc (0:ℝ) B,∃ P : ProbabilityMeasure (FiniteOddsPath B),
    (∀ A : Set ℝ,MeasurableSet A→∑' j,(P:Measure (FiniteOddsPath B)) (odListEvent j A)≤(M • σ) A) ∧
    (∀ᵐ r ∂(P:Measure (FiniteOddsPath B)),odListValue r=w)

theorem distributedOddsRate_linear_iff_exact_finite_paths (σ : Measure ℝ)
    [IsProbabilityMeasure σ] {B : ℝ} (hB : 0≤B) :
    HasLinearDistributedOddsRate σ B ↔ UniformExactOddsPaths σ B := by
  constructor
  · intro h
    obtain ⟨M,hM,hApp⟩ := linear_odds_rate_has_bounded_approximate_paths σ h
    refine ⟨M,hM,?_⟩
    have : IsFiniteMeasure (M • σ) := ⟨by
      rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
      exact lt_top_iff_ne_top.mpr hM⟩
    intro w hw
    obtain ⟨P,hP,hExact⟩ := exact_tape_of_approx (M • σ) (hApp w hw)
    have hc : tapeCounts (P:Measure (OddsTape B)) univ≠∞ := by
      apply ne_top_of_le_ne_top _ (hP univ)
      rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
      exact hM
    let Q := P.map odDecode
    have hQ := (odDecode_preserves_physical_budget_and_error (w:=w) (P:Measure (OddsTape B)) hc).1
    refine ⟨Q,(fun A hA=>(hQ A hA).symm.trans_le (hP A)),?_⟩
    have hstop : ∀ᵐ r ∂(P:Measure (OddsTape B)), ∀ n,r∈odStop n → odValue n r=w := by
      apply ae_all_iff.2
      intro n
      rw [ae_iff]
      push Not
      exact hExact n
    have hm : MeasurableSet {r : FiniteOddsPath B | odListValue r=w} :=
      odListValue_measurable (measurableSet_singleton w)
    rw [ProbabilityMeasure.toMeasure_map,ae_map_iff (measurable_odDecode B).aemeasurable hm]
    filter_upwards [any_finite_count_budget_stops hc,hstop] with r hFin h
    obtain ⟨n,hn⟩ := hFin
    rw [odDecode_at_stop hn,odListValue_at_prefix,h n hn]
  · rintro ⟨M,hM,h⟩
    refine ⟨M,hM,1,zero_lt_one,?_⟩
    intro z _ _
    unfold distributedOddsRate
    apply iSup_le
    intro w
    obtain ⟨P,hCnt,hP⟩ := h w.val w.property
    let Q := P.map (odEncode hB)
    have he := odEncode_preserves_physical_budget_and_error (w:=w.val) hB (P:Measure (FiniteOddsPath B))
    have hQc : tapeCounts (Q:Measure (OddsTape B))≤M • σ :=
      Measure.le_iff.2 fun A hA=>(he.1 A hA).trans_le (hCnt A hA)
    have hQe : tapeError w.val (Q:Measure (OddsTape B))=0 := by
      change tapeError w.val ((P:Measure (FiniteOddsPath B)).map (odEncode hB))=0
      rw [he.2,←lintegral_zero (μ:=(P:Measure (FiniteOddsPath B)))]
      apply lintegral_congr_ae
      filter_upwards [hP] with r hr
      simp [hr]
    apply sInf_le
    exact ⟨Q,M,hQc,by rw [hQe,zero_add,mul_comm]⟩

#print axioms distributedOddsRate_multiply_le
#print axioms distributedOddsRate_linear_iff_exact_finite_paths

theorem distributedOddsRate_linear_exact_supported_finite_words (σ : Measure ℝ)
    [IsProbabilityMeasure σ] {B : ℝ} (hB : 0≤B) :
    HasLinearDistributedOddsRate σ B ↔
    ∃ M : ℝ≥0∞, M≠∞ ∧ ∀ w∈Icc (0:ℝ) B,∃ P : ProbabilityMeasure (FiniteOddsPath B),
      (∀ A : Set ℝ,MeasurableSet A→
        ∑' j,(P:Measure (FiniteOddsPath B)) (odListEvent j A)≤(M • σ) A) ∧
      (∀ᵐ r ∂(P:Measure (FiniteOddsPath B)),odListValue r=w ∧
        ∀ i : Fin r.1,(r.2 i).2.val∈oddsLawSupport σ) := by
  rw [distributedOddsRate_linear_iff_exact_finite_paths σ hB]
  constructor
  · rintro ⟨M,hM,h⟩
    refine ⟨M,hM,?_⟩
    intro w hw
    obtain ⟨P,hCnt,hVal⟩ := h w hw
    exact ⟨P,hCnt,hVal.and (literal_finite_path_supported_ae σ hCnt)⟩
  · rintro ⟨M,hM,h⟩
    refine ⟨M,hM,?_⟩
    intro w hw
    obtain ⟨P,hCnt,hVal⟩ := h w hw
    exact ⟨P,hCnt,hVal.mono fun _ h=>h.1⟩

#print axioms distributedOddsRate_linear_exact_supported_finite_words

end InvariantsUniversality.MeasureGeometry.OddsSubgroups

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsUniversality.MeasureGeometry.OddsSubgroups

noncomputable def oddsLogRankAllocation {B : Type*} [MeasurableSpace B]
    (μ : Measure B) (V : Set B) (L : B→ℝ) (ε : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ d : B→ℝ,Measurable d ∧ (∀ b,d b∈Icc (0:ℝ) 1) ∧
    (∫ b in V,d b ∂μ)≤ε ∧ x=∫ b in V,min 1 (L b*d b) ∂μ}

theorem odds_logRank_allocation_scaling_bound {B : Type*} [MeasurableSpace B]
    (μ : Measure B) [IsFiniteMeasure μ] (V : Set B) (L d : B→ℝ)
    (hL : Measurable L) (hL0 : ∀ x,0≤L x) (hd : Measurable d) (hd01 : ∀ x,d x∈Icc (0:ℝ) 1)
    {ε C : ℝ} (hC : 1≤C) (hBudget : (∫ x in V,d x ∂μ)≤C*ε) :
    (∫ x in V,min 1 (L x*d x) ∂μ)≤C*oddsLogRankAllocation μ V L ε := by
  have hC0 : 0<C := zero_lt_one.trans_le hC
  let e := fun x=>d x/C
  have he : Measurable e := hd.div_const _
  have he01 (x : B) : e x∈Icc (0:ℝ) 1 := ⟨div_nonneg (hd01 x).1 hC0.le,
    (div_le_one hC0).mpr ((hd01 x).2.trans hC)⟩
  have hEm : (∫ x in V,e x ∂μ)≤ε := by
    rw [show (fun x=>e x)=(fun x=>C⁻¹*d x) from funext (fun x=>by simp [e,div_eq_mul_inv,mul_comm]),
      integral_const_mul]
    have hh := mul_le_mul_of_nonneg_left hBudget (inv_nonneg.mpr hC0.le)
    simpa only [←mul_assoc,inv_mul_cancel₀ hC0.ne',one_mul] using hh
  have hi (d' : B→ℝ) (hm : Measurable d') (h01 : ∀ x,d' x∈Icc (0:ℝ) 1) :
      Integrable (fun x=>min 1 (L x*d' x)) (μ.restrict V) :=
    Integrable.of_bound (measurable_const.min (hL.mul hm)).aestronglyMeasurable 1
      (ae_of_all _ fun x=>by
        rw [Real.norm_of_nonneg (le_min zero_le_one (mul_nonneg (hL0 x) (h01 x).1))]
        exact min_le_left _ _)
  have hBound : BddAbove {x : ℝ | ∃ d : B→ℝ,Measurable d ∧ (∀ b,d b∈Icc (0:ℝ) 1) ∧
    (∫ b in V,d b ∂μ)≤ε ∧ x=∫ b in V,min 1 (L b*d b) ∂μ} := by
    refine ⟨μ.real V,?_⟩
    rintro y ⟨l,hm,h01,_,rfl⟩
    have h := integral_mono (hi l hm h01) (integrable_const (1:ℝ)) (fun _=>min_le_left _ _)
    simpa only [integral_const,smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply_univ] using h
  have hs : (∫ x in V,min 1 (L x*e x) ∂μ)≤oddsLogRankAllocation μ V L ε :=
    le_csSup hBound ⟨e,he,he01,hEm,rfl⟩
  have hM (x : B) : min 1 (L x*d x)≤C*min 1 (L x*e x) := by
    rw [mul_min_of_nonneg _ _ hC0.le,mul_one]
    have hh : C*(L x*e x)=L x*d x := by dsimp [e]; field_simp
    rw [hh]
    exact min_le_min_right _ hC
  have h := integral_mono (hi d hd hd01) ((hi e he he01).const_mul C) hM
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hs hC0.le)

theorem distributedOddsRate_fixed_price_bound (σ : Measure ℝ) (B : ℝ)
    {d z : ℝ} (hd : 0≤d) (hz : 0<z) (hFin : distributedOddsRate σ B (ENNReal.ofReal z)≠∞) :
    (distributedOddsRate σ B (ENNReal.ofReal d)).toReal≤
      (1+d/z)*(distributedOddsRate σ B (ENNReal.ofReal z)).toReal := by
  let C := 1+d/z
  have hC : 1≤C := by dsimp [C]; linarith [div_nonneg hd hz.le]
  have hC0 : 0≤C := zero_le_one.trans hC
  have hE : ENNReal.ofReal d≤ENNReal.ofReal C * ENNReal.ofReal z := by
    rw [←ENNReal.ofReal_mul hC0]
    apply ENNReal.ofReal_le_ofReal
    have hh : C*z=z+d := by dsimp [C]; field_simp
    rw [hh]
    linarith
  have hC1 : (1:ℝ≥0∞)≤ENNReal.ofReal C := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hC
  have h := distributedOddsRate_multiply_le σ B hC1 ENNReal.ofReal_ne_top hE
  have hT : ENNReal.ofReal C*distributedOddsRate σ B (ENNReal.ofReal z)≠∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hFin
  have h' := ENNReal.toReal_mono hT h
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC0] at h'

theorem odds_rate_integrated_fixed_budget_envelope {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (V : Set X) (D : X→ℝ) (hD : IntegrableOn D V μ)
    (σ : Measure ℝ) (B : ℝ) {ε C : ℝ} (hε : 0<ε) (hV : 0<μ.real V)
    (hBudget : (∫ x in V,D x ∂μ)≤C*ε) :
    let z := ε/(μ.real V)
    let r := (distributedOddsRate σ B (ENNReal.ofReal z)).toReal
    (∫ x in V,(1+D x/z)*r ∂μ)≤(1+C)*(μ.real V)*r := by
  dsimp only
  let z := ε/(μ.real V)
  let r := (distributedOddsRate σ B (ENNReal.ofReal z)).toReal
  have hz : 0<z := div_pos hε hV
  have hDi : IntegrableOn (fun x=>D x/z) V μ := hD.div_const _
  change (∫ x in V,(1+D x/z)*r ∂μ)≤(1+C)*(μ.real V)*r
  have hE : C*ε/z=C*(μ.real V) := by dsimp [z]; field_simp
  rw [integral_mul_const,integral_add ((integrable_const (1:ℝ)).integrableOn) hDi,
    integral_const,smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply_univ,integral_div]
  have hF := (div_le_div_of_nonneg_right hBudget hz.le).trans_eq hE
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  change μ.real V+(∫ x in V,D x ∂μ)/z≤(1+C)*(μ.real V)
  linarith

#print axioms odds_logRank_allocation_scaling_bound
#print axioms distributedOddsRate_fixed_price_bound
#print axioms odds_rate_integrated_fixed_budget_envelope
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open scoped BigOperators
open InvariantsUniversality.MeasureGeometry.OddsSubgroups

theorem odds_conditional_rank_envelope_from_caps
    {X I : Type*} [MeasurableSpace X] [Fintype I] (μ : Measure X) [IsFiniteMeasure μ]
    (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (Q : I→X×ℝ→ℝ) (g : X×ℝ→ℝ) (hg : Measurable g) (hg01 : ∀ x,g x∈Icc (0:ℝ) 1)
    {B b₀ b ε z : ℝ} (hb₀ : 0<b₀) (hb : b∈Icc b₀ B) (hσ : σ (Icc (0:ℝ) B)ᶜ=0)
    (hε : 0<ε) (hz : 0<z)
    (hQ : ∀ᵐ x ∂μ,∀ k v,v∈Icc (0:ℝ) 1→Q k (x,v)∈Icc (0:ℝ) v)
    (hL : ∀ k x,LipschitzWith 1 (fun t=>Q k (x,t)))
    (hFixed : ∀ᵐ x ∂μ,∀ J : Finset I,∀ v : I→ℝ,(∀ k∈J,0≤v k)→(∑ k∈J,v k)≤1→
      (∑ k∈J,abs ((Real.exp b)*Q k (x,v k*Real.exp (-b))-Q k (x,v k)))
        ≤4*((1+Real.exp b)*g (x,b)))
    (hJoint : ∀ᵐ x ∂μ,∀ᵐ t ∂σ,0≤t→∀ J : Finset I,∀ v : I→ℝ,
      (∀ k∈J,0≤v k)→(∑ k∈J,v k)≤1→
      (∑ k∈J,abs ((Real.exp t)*Q k (x,v k*Real.exp (-t))-Q k (x,v k)))
        ≤4*((1+Real.exp t)*g (x,t))) :
    let M := 4*(1+Real.exp B)
    let C := (Real.exp (2*B)*(1+2*B/b₀)+1)
    let d := fun x=>M*(g (x,b)+∫ t,g (x,t) ∂σ)+ε
    ∀ᵐ x ∂μ,∀ v : I→ℝ,(∀ k,0≤v k)→(∑ k,v k)=1→
    (∑ k,abs (Q k (x,v k)-v k*Q k (x,1)))≤
      M*g (x,b)*((1-(Real.exp b)⁻¹)⁻¹+2*Real.exp b*(Real.log (Fintype.card I:ℝ)/b)+1)+
        4*((1+C*d x/z)*(distributedOddsRate σ B (ENNReal.ofReal z)).toReal) := by
  dsimp only
  filter_upwards [hQ,hFixed,hJoint] with x hx hxB hxT
  intro v hv hV
  let M : ℝ := 4*(1+Real.exp B)
  let H := fun t=>M*g (x,t)
  let C := (Real.exp (2*B)*(1+2*B/b₀)+1)
  let d := M*(g (x,b)+∫ t,g (x,t) ∂σ)+ε
  have hM : 0≤M := by dsimp [M]; positivity
  have hB : 0≤B := hb₀.le.trans (hb.1.trans hb.2)
  have hC : 0<C := by dsimp [C]; positivity
  have hG : Integrable (fun t=>g (x,t)) σ :=
    Integrable.of_bound (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (ae_of_all _ fun t=>by rw [Real.norm_of_nonneg (hg01 (x,t)).1]; exact (hg01 (x,t)).2)
  have hInt : Integrable H σ := hG.const_mul M
  have h0 (t : ℝ) : 0≤H t := mul_nonneg hM (hg01 _).1
  have hd : 0<d := by
    have hI : 0≤∫ t,g (x,t) ∂σ := integral_nonneg (fun t=>(hg01 (x,t)).1)
    exact add_pos_of_nonneg_of_pos (mul_nonneg hM (add_nonneg (hg01 _).1 hI)) hε
  have hD : (∫ t,H t ∂σ)+H b≤d := by
    unfold H d
    rw [integral_const_mul,mul_add]
    linarith
  have hT : ∀ᵐ t ∂σ,t∈Icc (0:ℝ) B := by rwa [ae_iff]
  have hBounds (t : ℝ) (ht : t≤B) : 4*((1+Real.exp t)*g (x,t))≤H t := by
    dsimp [H,M]
    have hle : (1+Real.exp t)*g (x,t)≤(1+Real.exp B)*g (x,t) :=
      mul_le_mul_of_nonneg_right (add_le_add_right (Real.exp_le_exp.mpr ht) 1) (hg01 (x,t)).1
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (by norm_num)
  have hT' : ∀ᵐ t ∂σ,∀ J : Finset I,∀ w : I→ℝ,(∀ k∈J,0≤w k)→(∑ k∈J,w k)≤1→
      (∑ k∈J,abs ((Real.exp t)*Q k (x,w k*Real.exp (-t))-Q k (x,w k)))≤H t := by
    filter_upwards [hT,hxT] with t ht hgt J w hw hw'
    exact (hgt ht.1 J w hw hw').trans (hBounds t ht.2)
  have hLip (k : I) (v w : ℝ) : abs (Q k (x,v)-Q k (x,w))≤abs (v-w) := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (hL k x).dist_le_mul v w
  have h := odds_finite_scalar_log_rank_bound σ (fun k t=>Q k (x,t)) H v hb₀ hb hσ hv hV
    hx (fun k v _ w _=>hLip k v w) h0 hInt
    (fun J w hw hw'=>(hxB J w hw hw').trans (hBounds b hb.2)) hT' hd hD
  have hTop : distributedOddsRate σ B (ENNReal.ofReal z)≠∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (distributedOddsRate_le_empty_word σ hB (ENNReal.ofReal z))
  have hPrice := distributedOddsRate_fixed_price_bound σ B (d:=C*d) (mul_nonneg hC.le hd.le) hz hTop
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hPrice (by norm_num)))

#print axioms odds_conditional_rank_envelope_from_caps
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder


namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open scoped BigOperators
open InvariantsUniversality.MeasureGeometry.OddsSubgroups

noncomputable def oddsFinitePatchEnvelope {X : Type*} [MeasurableSpace X]
    (σ : Measure ℝ) (B b₀ b ε z : ℝ) (k : ℕ) (g : X×ℝ→ℝ) (x : X) : ℝ :=
  let M := 4*(1+Real.exp B)
  let C := Real.exp (2*B)*(1+2*B/b₀)+1
  let d := M*(g (x,b)+∫ t,g (x,t) ∂σ)+ε
  min 1 (M*g (x,b)*((1-(Real.exp b)⁻¹)⁻¹+2*Real.exp b*(Real.log (k:ℝ)/b)+1)+
    4*((1+C*d/z)*(distributedOddsRate σ B (ENNReal.ofReal z)).toReal))

section ExactFiniteOddsPatch
variable {X B Ω Y I : Type*} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Ω]
variable [Fintype I]
variable {P : Y→Measure X} {T : Y→Measure Ω}
variable [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
variable {p : X→B} {m : Measure B} [IsFiniteMeasure m]

theorem odds_actual_finite_patch_tv_bound
    (hp : Measurable p) (hP : ∀ i,(P i).map p=m) (hFull : GeneratedCompleteLiftFamily P p m)
    (D : PositiveBandArrow T P) (hRow : ∀ i,D.map (T i)=P i) (J : PositiveBandArrow P T)
    (E : Measure X→Measure Ω) (hE : OddsPhysicalSublawArithmetic (InMeasureSolidHull P p m) E)
    (hERow : ∀ i,E (P i)=T i)
    (hRec : ∀ ξ (hξ : InMeasureSolidHull P p m ξ),@D.map (E ξ) (hE.finite ξ hξ)=ξ)
    (hJRec : ∀ ξ [IsFiniteMeasure ξ] (hξ : CountablyGeneratedAC P ξ),
        @D.map (J.map ξ) (J.finite ξ hξ)=ξ)
    (hMassD : ∀ ξ [IsFiniteMeasure ξ],CountablyGeneratedAC T ξ→D.map ξ univ=ξ univ)
    (hMem : ∀ ξ,InMeasureSolidHull P p m ξ→CountablyGeneratedAC T (E ξ))
    (base : Y) {V : Set B} (hV : MeasurableSet V)
    (r : I→Measure X) (hr : ∀ i,PartialAvailableRow P p m V (r i))
    (C : I→Set X) (hC : ∀ i,MeasurableSet (C i)) (hrC : ∀ i,r i (C i)ᶜ=0)
    (jR : ∀ k,@J.map (r k) (measure_solidHull_finite hp ((hr k).2.le.trans Measure.restrict_le_self))=E (r k))
    (hDis : Pairwise (Disjoint on C)) (i₀ i₁ : I) (hne : i₀≠i₁)
    (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (g : B×ℝ→ℝ) (hg : Measurable g) (hg01 : ∀ z,g z∈Icc (0:ℝ) 1)
    (hGain : ∀ i j t W,MeasurableSet W →
      (physicalOddsFamilyGain (p:=p) D t i j).real W≤(∫ x in W,g (x,t) ∂m))
    {L b₀ b ε z : ℝ} (hb₀ : 0<b₀) (hb : b∈Icc b₀ L) (hσ : σ (Icc (0:ℝ) L)ᶜ=0)
    (hε : 0<ε) (hz : 0<z)
    (v : B→I→ℝ) (hv : ∀ k,Measurable (fun x=>v x k)) (hv0 : ∀ x k,0≤v x k) (hvS : ∀ x,∑ k,v x k=1)
    (U : Measure X) [IsFiniteMeasure U] (hU : InMeasureSolidHull P p m U)
    (hUV : U.map p=m.restrict V)
    (hU' : U=∑ k,oddsPhysicalRowWeight p (r k) (fun x=>v x k)) :
    letI := hE.finite U hU
    letI := J.finite U hU.1
    ((E U).toSignedMeasure-(J.map U).toSignedMeasure).totalVariation.real univ/2≤
      ∫ x in V,oddsFinitePatchEnvelope σ L b₀ b ε z (Fintype.card I) g x ∂m := by
  classical
  letI := hE.finite U hU
  letI := J.finite U hU.1
  have hMass : E U univ=J.map U univ := by
    rw [hE.mass U hU,←hMassD _ (J.mem U hU.1),hJRec U hU.1]
  apply odds_half_totalVariation_of_all_events _ _ hMass
  intro A hA
  obtain ⟨F,hFm,hF01,hFL,hFB,hRead,hFixed,hJoint⟩ := odds_finite_physical_profiles_with_caps
    hp hP hFull D hRow E hE hERow hRec hMem base hV r hr C hC hrC hDis i₀ i₁ hne A hA σ g hg hg01 hGain
  have hv01 (x : B) (k : I) : v x k∈Icc (0:ℝ) 1 :=
    ⟨hv0 x k,(Finset.single_le_sum (fun j _=>hv0 x j) (Finset.mem_univ k)).trans_eq (hvS x)⟩
  have hPhase := odds_conditional_rank_envelope_from_caps m σ F g hg hg01 hb₀ hb hσ hε hz hFB hFL
    (hFixed b (hb₀.le.trans hb.1)) hJoint
  have hFormula := odds_physical_finite_section_event_difference hp D J E hE hMassD hRec hJRec hMem
    hV r hr C hC hrC hDis A hA jR F hFm hF01 hRead v hv hv01 U hU hUV hU'
  rw [hFormula]
  let f (x : B) := ∑ k,(F k (x,v x k)-v x k*F k (x,1))
  let q := oddsFinitePatchEnvelope σ L b₀ b ε z (Fintype.card I) g
  have hLoc : ∀ᵐ x ∂m,abs (f x)≤q x := by
    filter_upwards [hPhase,hFB] with x hCap hRow'
    have hQ (k : I) : abs (F k (x,v x k)-v x k*F k (x,1))≤v x k := by
      have hu := hRow' k (v x k) (hv01 x k)
      have he := hRow' k 1 ⟨zero_le_one,le_rfl⟩
      have he0 : 0≤v x k*F k (x,1) := mul_nonneg (hv0 x k) he.1
      have he1 : v x k*F k (x,1)≤v x k := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left he.2 (hv0 x k)
      exact abs_le.mpr ⟨by linarith [hu.1,hu.2],by linarith [hu.1,hu.2]⟩
    have hSum : (∑ k,abs (F k (x,v x k)-v x k*F k (x,1)))≤1 :=
      (Finset.sum_le_sum fun k _=>hQ k).trans_eq (hvS x)
    exact le_min ((Finset.abs_sum_le_sum_abs _ _).trans hSum)
      ((Finset.abs_sum_le_sum_abs _ _).trans (hCap (v x) (hv0 x) (hvS x)))
  have hfM : Measurable f := by
    apply Finset.measurable_sum
    intro k hk
    exact ((hFm k).comp (measurable_id.prodMk (hv k))).sub
      ((hv k).mul ((hFm k).comp (measurable_id.prodMk measurable_const)))
  have hqM : Measurable q := by
    have hgb : Measurable (fun x=>g (x,b)) := hg.comp (measurable_id.prodMk measurable_const)
    have hgI : Measurable (fun x=>∫ t,g (x,t) ∂σ) := hg.stronglyMeasurable.integral_prod_right'.measurable
    unfold q oddsFinitePatchEnvelope
    exact measurable_const.min (((measurable_const.mul hgb).mul measurable_const).add
      (measurable_const.mul ((measurable_const.add ((measurable_const.mul
        ((measurable_const.mul (hgb.add hgI)).add measurable_const)).div_const _)).mul measurable_const)))
  have hqI : Integrable q (m.restrict V) := by
    apply Integrable.of_bound hqM.aestronglyMeasurable 1
    filter_upwards [ae_restrict_le hLoc] with x hx
    have h0 : 0≤q x := (abs_nonneg _).trans hx
    rw [Real.norm_of_nonneg h0]
    exact min_le_left _ _
  have hfI : Integrable f (m.restrict V) := by
    apply Integrable.of_bound hfM.aestronglyMeasurable 1
    filter_upwards [ae_restrict_le hLoc] with x hx
    exact (Real.norm_eq_abs _).symm ▸ hx.trans (min_le_left _ _)
  change abs (∫ x in V,f x ∂m)≤∫ x in V,q x ∂m
  exact abs_integral_le_integral_abs.trans (integral_mono_ae hfI.abs hqI (ae_restrict_le hLoc))

#print axioms odds_actual_finite_patch_tv_bound
end ExactFiniteOddsPatch
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder


namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open scoped BigOperators
open InvariantsAndUniversality.MeasureGeometry

section IntrinsicRankOdds
universe us ub uo uy
variable {S : Type us} {B : Type ub} {Ω : Type uo} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ y,IsFiniteMeasure (P y)] [∀ y,IsFiniteMeasure (T y)] [Nonempty Y]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]

theorem odds_intrinsic_finite_patch_tv
    (hp : Measurable p) (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (D : PositiveBandArrow T P) (hRow : ∀ i,D.map (T i)=P i) (J : PositiveBandArrow P T)
    (E : Measure S→Measure Ω) (hE : OddsPhysicalSublawArithmetic (InMeasureSolidHull P p μ) E)
    (hERow : ∀ i,E (P i)=T i)
    (hRec : ∀ ξ (hξ : InMeasureSolidHull P p μ ξ),@D.map (E ξ) (hE.finite ξ hξ)=ξ)
    (hJRec : ∀ ξ [IsFiniteMeasure ξ] (hξ : CountablyGeneratedAC P ξ),
      @D.map (J.map ξ) (J.finite ξ hξ)=ξ)
    (hDmass : ∀ ξ [IsFiniteMeasure ξ],CountablyGeneratedAC T ξ→D.map ξ univ=ξ univ)
    (hMem : ∀ ξ,InMeasureSolidHull P p μ ξ→CountablyGeneratedAC T (E ξ))
    {R : ℕ→Set B} (hR : ∀ n,MeasurableSet (R n)) (hAnti : Antitone R)
    (q : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (hAgree : ∀ j W,MeasurableSet W →
      letI := q.row_finite hp j
      J.map ((q.row j).restrict (p ⁻¹' W))=E ((q.row j).restrict (p ⁻¹' W)))
    (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (g : B×ℝ→ℝ) (hg : Measurable g) (hg01 : ∀ x,g x∈Icc (0:ℝ) 1)
    (hGain : ∀ i j t W,MeasurableSet W →
      (physicalOddsFamilyGain (p:=p) D t i j).real W≤(∫ x in W,g (x,t) ∂μ))
    {L b₀ b ε δ : ℝ} (hb₀ : 0<b₀) (hb : b∈Icc b₀ L) (hσ : σ (Icc (0:ℝ) L)ᶜ=0)
    (hε : 0<ε) (hδ : 0<δ) (y : Y) (n : ℕ) (hn : 2≤n) :
    let V := R n \ R (n+1)
    let u := (P y).restrict (p ⁻¹' V)
    let hu : InMeasureSolidHull P p μ u :=
      (show InMeasureSolidHull P p μ (P y) from ⟨CountablyGeneratedAC.generator P y,(hP y).le⟩).downward hp
        Measure.restrict_le_self
    letI := hE.finite u hu
    letI := J.finite u hu.1
    ((E u).toSignedMeasure-(J.map u).toSignedMeasure).totalVariation.real univ/2≤
      ∫ x in V,oddsFinitePatchEnvelope σ L b₀ b ε δ n g x ∂μ := by
  classical
  let V := R n \ R (n+1)
  have hV : MeasurableSet V := (hR n).diff (hR (n+1))
  let ρ (j : Fin n) := (q.row j.val).restrict (p ⁻¹' V)
  let C (j : Fin n) := q.carrier j.val
  have (j : ℕ) : IsFiniteMeasure (q.row j) := q.row_finite hp j
  have (j : Fin n) : IsFiniteMeasure (ρ j) := inferInstanceAs (IsFiniteMeasure ((q.row j.val).restrict (p ⁻¹' V)))
  have hρ (j : Fin n) : SupportedBaseRow P p μ V (C j) (ρ j) := by
    let L := ⋃ n,R n \ R (n+1)
    have hS : SupportedBaseRow P p μ (L∩R (j.val+1)) (C j) (q.row j.val) :=
      ⟨⟨q.generated _,q.marginal _⟩,q.supported _⟩
    exact hS.localize hp hV (fun _ hx=>⟨mem_iUnion.mpr ⟨n,hx⟩,hAnti (show j.val+1≤n from j.isLt) hx.1⟩)
  obtain ⟨v,hvM,hv,he⟩ := q.fairRankPatch_coefficients hp hP hR hAnti n (by omega) y
  have hρAgree (k : Fin n) :
      @J.map (ρ k) (measure_solidHull_finite hp ((hρ k).1.2.le.trans Measure.restrict_le_self))=E (ρ k) :=
    hAgree k.val V hV
  let u := (P y).restrict (p ⁻¹' V)
  have hu : InMeasureSolidHull P p μ u :=
    (show InMeasureSolidHull P p μ (P y) from ⟨CountablyGeneratedAC.generator P y,(hP y).le⟩).downward hp
      Measure.restrict_le_self
  have hUV : u.map p=μ.restrict V := by
    rw [show u=(P y).restrict (p ⁻¹' V) from rfl,←Measure.restrict_map hp hV,hP]
  have hUV' : u=∑ k,oddsPhysicalRowWeight p (ρ k) (fun x=>v x k) := by
    have hEq : u=fairVaryingRowLaw ρ p v := he
    rw [hEq]
    unfold fairVaryingRowLaw oddsPhysicalRowWeight
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    funext s
    have h01 : v (p s) k≤1 :=
      (Finset.single_le_sum (fun j _=>(hv (p s)).1 j) (Finset.mem_univ k)).trans_eq (hv (p s)).2
    simp [oddsRowClamp,min_eq_left h01,max_eq_left ((hv (p s)).1 k)]
  simpa only [Fintype.card_fin] using odds_actual_finite_patch_tv_bound hp hP hFull D hRow J E hE hERow
    hRec hJRec hDmass hMem y hV ρ (fun k=>(hρ k).1) C (fun k=>q.measurableCarrier k.val)
    (fun k=>(hρ k).2) hρAgree (q.disjoint.comp_of_injective Fin.val_injective)
    (⟨0,by omega⟩ : Fin n) (⟨1,by omega⟩ : Fin n)
    (fun he=>by have h := congrArg Fin.val he; simp at h) σ g hg hg01 hGain hb₀ hb hσ hε hδ
    v (measurable_pi_iff.mp hvM) (fun x=>(hv x).1) (fun x=>(hv x).2) u hu hUV hUV'

#print axioms odds_intrinsic_finite_patch_tv
end IntrinsicRankOdds
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

public section
open Set Filter MeasureTheory Function
open scoped ENNReal
namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsUniversality.MeasureGeometry.OddsSubgroups

theorem odds_countable_rank_budget_assembly {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {U V : Set X} (Q : ℕ→Set X) (hQ : ∀ n,MeasurableSet (Q n))
    (hQD : Pairwise (Disjoint on Q)) (hV : V=⋃ n,Q n)
    (hWhole : ν univ=ν V+ν U) (hDom : ν≤(2:ℝ≥0∞) • μ)
    (g : X→ℝ) (hg : IntegrableOn g V μ)
    (hLoc : ∀ n,(ν (Q n)).toReal/2≤∫ x in Q n,g x ∂μ) :
    (ν univ).toReal/2≤(μ U).toReal+∫ x in V,g x ∂μ := by
  have hσV : (ν V).toReal≤2*(∫ x in V,g x ∂μ) := by
    have hsumV : (∑' n,ν (Q n))=ν V := by rw [hV,measure_iUnion hQD hQ]
    have hnu : Summable (fun n=>(ν (Q n)).toReal) := ENNReal.summable_toReal
      (by rw [hsumV]; exact measure_ne_top _ _)
    have hg' : HasSum (fun n=>∫ x in Q n,2*g x ∂μ) (∫ x in V,2*g x ∂μ) := by
      rw [hV] at hg ⊢
      exact hasSum_integral_iUnion hQ hQD (hg.const_mul 2)
    have h n : (ν (Q n)).toReal≤∫ x in Q n,2*g x ∂μ := by
      rw [integral_const_mul]
      linarith [hLoc n]
    have h := hnu.tsum_le_tsum h hg'.summable
    rw [←ENNReal.tsum_toReal_eq (fun n=>measure_ne_top _ _),hsumV,hg'.tsum_eq,integral_const_mul] at h
    exact h
  have hNU : (ν U).toReal≤2*(μ U).toReal := by
    have h := hDom U
    rw [Measure.smul_apply,smul_eq_mul] at h
    simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)) h
  rw [hWhole,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  linarith

noncomputable def oddsGlobalRankEnvelope {X : Type*} [MeasurableSpace X]
    (σ : Measure ℝ) (B b₀ b ε z : ℝ) (L : X→ℝ) (g : X×ℝ→ℝ) (x : X) : ℝ :=
  let M := 4*(1+Real.exp B)
  let C := Real.exp (2*B)*(1+2*B/b₀)+1
  let d := M*(g (x,b)+∫ t,g (x,t) ∂σ)+ε
  min 1 (M*g (x,b)*((1-(Real.exp b)⁻¹)⁻¹+2*Real.exp b*(Real.log 2*L x/b)+1)+
    4*((1+C*d/z)*(distributedOddsRate σ B (ENNReal.ofReal z)).toReal))

theorem oddsGlobalRankEnvelope_measurable {X : Type*} [MeasurableSpace X]
    (σ : Measure ℝ) [IsFiniteMeasure σ]
    (B b₀ b ε z : ℝ) (L : X→ℝ) (hL : Measurable L) (g : X×ℝ→ℝ) (hg : Measurable g) :
    Measurable (oddsGlobalRankEnvelope σ B b₀ b ε z L g) := by
  have hG : Measurable (fun x=>g (x,b)) := hg.comp (measurable_id.prodMk measurable_const)
  have hI : Measurable (fun x=>∫ t,g (x,t) ∂σ) := hg.stronglyMeasurable.integral_prod_right'.measurable
  unfold oddsGlobalRankEnvelope
  exact measurable_const.min (((measurable_const.mul hG).mul
    ((measurable_const.add (measurable_const.mul ((measurable_const.mul hL).div_const _))).add measurable_const)).add
      (measurable_const.mul ((measurable_const.add ((measurable_const.mul
        ((measurable_const.mul (hG.add hI)).add measurable_const)).div_const _)).mul measurable_const)))

theorem oddsGlobalRankEnvelope_bounds {X : Type*} [MeasurableSpace X]
    (σ : Measure ℝ) {B b₀ b ε z : ℝ} (h0 : 0<b₀) (hb : b∈Icc b₀ B)
    (hε : 0≤ε) (hz : 0<z) (L : X→ℝ) (hL : ∀ x,0≤L x)
    (g : X×ℝ→ℝ) (hg : ∀ x,0≤g x) (x : X) :
    oddsGlobalRankEnvelope σ B b₀ b ε z L g x∈Icc (0:ℝ) 1 := by
  have hb' : 0<b := h0.trans_le hb.1
  have hA : 0≤1-(Real.exp b)⁻¹ :=
    sub_nonneg.mpr ((inv_le_one₀ (Real.exp_pos _)).2 (Real.one_le_exp_iff.mpr hb'.le))
  have hlog : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have hG : 0≤∫ t,g (x,t) ∂σ := integral_nonneg fun t=>hg _
  have hR : 0≤(distributedOddsRate σ B (ENNReal.ofReal z)).toReal := ENNReal.toReal_nonneg
  have hB : 0≤B := (h0.trans_le hb.1).le.trans hb.2
  have hC : 0≤Real.exp (2*B)*(1+2*B/b₀)+1 := by positivity
  have hD : 0≤4*(1+Real.exp B)*(g (x,b)+∫ t,g (x,t) ∂σ)+ε := by exact add_nonneg (mul_nonneg (by positivity) (add_nonneg (hg _) hG)) hε
  have hM : 0≤(1-(Real.exp b)⁻¹)⁻¹+2*Real.exp b*(Real.log 2*L x/b)+1 :=
    add_nonneg (add_nonneg (inv_nonneg.mpr hA)
      (mul_nonneg (by positivity) (div_nonneg (mul_nonneg hlog (hL x)) hb'.le))) zero_le_one
  unfold oddsGlobalRankEnvelope
  refine ⟨le_min zero_le_one ?_,min_le_left _ _⟩
  exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) (hg _)) hM)
    (mul_nonneg (by norm_num) (mul_nonneg (add_nonneg zero_le_one (div_nonneg (mul_nonneg hC hD) hz.le)) hR))

#print axioms odds_countable_rank_budget_assembly
#print axioms oddsGlobalRankEnvelope_measurable
#print axioms oddsGlobalRankEnvelope_bounds
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder


namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry
open InvariantsUniversality.MeasureGeometry.OddsSubgroups
open scoped BigOperators

section ExactGlobalOddsIntrinsic
universe us ub uo uy
variable {S : Type us} {B : Type ub} {Ω : Type uo} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace B] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ y,IsFiniteMeasure (P y)] [∀ y,IsFiniteMeasure (T y)] [Nonempty Y]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
set_option maxHeartbeats 1100000

theorem odds_intrinsic_global_distributed_envelope
    (hp : Measurable p) (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (D : PositiveBandArrow T P) (hRow : ∀ i,D.map (T i)=P i) (J : PositiveBandArrow P T)
    (E : Measure S→Measure Ω) (hE : OddsPhysicalSublawArithmetic (InMeasureSolidHull P p μ) E)
    (hERow : ∀ i,E (P i)=T i)
    (hRec : ∀ ξ (hξ : InMeasureSolidHull P p μ ξ),@D.map (E ξ) (hE.finite ξ hξ)=ξ)
    (hJRec : ∀ ξ [IsFiniteMeasure ξ] (hξ : CountablyGeneratedAC P ξ),
      @D.map (J.map ξ) (J.finite ξ hξ)=ξ)
    (hDmass : ∀ ξ [IsFiniteMeasure ξ],CountablyGeneratedAC T ξ→D.map ξ univ=ξ univ)
    (hMem : ∀ ξ,InMeasureSolidHull P p μ ξ→CountablyGeneratedAC T (E ξ))
    {A : PartialRowRepresentation P T p} (hA : CompleteSourceBandCorrespondence.{us,uo,ub,uy,uy,uy} A D)
    (hECut : ∀ u (hu : InMeasureSolidHull P p μ u) (W : Set B),MeasurableSet W →
      letI := hE.finite u hu
      E (u.restrict (p ⁻¹' W))=finiteBandPart
        (partialRowBandImage A (sourceEventFamily P (p ⁻¹' W))) (E u))
    {R : ℕ→Set B} (hR : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (hAnti : Antitone R)
    (q : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (hAgree : ∀ j W,MeasurableSet W →
      letI := q.row_finite hp j
      J.map ((q.row j).restrict (p ⁻¹' W))=E ((q.row j).restrict (p ⁻¹' W)))
    (σ : Measure ℝ) [IsProbabilityMeasure σ] (g : B×ℝ→ℝ)
    (hg : Measurable g) (hg01 : ∀ x,g x∈Icc (0:ℝ) 1)
    (hGain : ∀ i j t W,MeasurableSet W →
      (physicalOddsFamilyGain (p:=p) D t i j).real W≤∫ x in W,g (x,t) ∂μ)
    {L b₀ b ε δ : ℝ} (hb₀ : 0<b₀) (hb : b∈Icc b₀ L) (hσ : σ (Icc (0:ℝ) L)ᶜ=0)
    (hε : 0<ε) (hδ : 0<δ) (y : Y) :
    let hu : InMeasureSolidHull P p μ (P y) := ⟨CountablyGeneratedAC.generator P y,(hP y).le⟩
    letI := hE.finite (P y) hu
    letI := J.finite (P y) hu.1
    ((E (P y)).toSignedMeasure-(J.map (P y)).toSignedMeasure).totalVariation.real univ/2≤
      (μ (⋂ n,R n)).toReal+
        ∫ x in fairFiniteRankPart R,oddsGlobalRankEnvelope σ L b₀ b ε δ (fairFiniteRankLogTwo R) g x ∂μ := by
  let u := P y
  have hu : InMeasureSolidHull P p μ u := ⟨CountablyGeneratedAC.generator P y,(hP y).le⟩
  letI : IsFiniteMeasure (E u) := hE.finite _ hu
  letI : IsFiniteMeasure (J.map u) := J.finite _ hu.1
  let a := fairEncodedSignedLaw T E u (hE.finite _ hu) (hMem _ hu)
  let d : signedGeneratedBand T :=
    ⟨(J.map u).toSignedMeasure,signed_toSignedMeasure_mem T _ (J.mem _ hu.1)⟩
  let z0 := a-d
  let ν := fairDecodedVariation D p z0
  letI : IsFiniteMeasure ν := fairDecodedVariation_finite D p z0
  have hDom : ν≤(2 : ℝ≥0∞) • μ := by
    have h := fairDecodedVariation_difference_le D hp (E u) (J.map u) (hMem _ hu) (J.mem _ hu.1)
    change ν ≤ (D.map (E u)).map p+(D.map (J.map u)).map p at h
    rw [hRec _ hu,hJRec _ hu.1,hP,←two_smul ℝ≥0∞] at h
    exact h
  have hLocal (W : Set B) (hW : MeasurableSet W) :=
    fairGlobalSignedDifference_local_actual hp D J hA hDmass hJRec E hE.finite hMem hECut u hu hW
  have hBase (n : ℕ) : MeasurableSet (R n) := (hR n).1
  have hForced : ν (R 1 \ R 2)=0 := by
    let X := R 1 \ R 2
    have hX : MeasurableSet X := (hR 1).1.diff (hR 2).1
    let w := u.restrict (p ⁻¹' X)
    have hw := hu.downward hp (Measure.restrict_le_self (s:=p ⁻¹' X))
    letI : IsFiniteMeasure (E w) := hE.finite _ hw
    letI : IsFiniteMeasure (J.map w) := J.finite _ hw.1
    have he : w=(q.row 0).restrict (p ⁻¹' X) := q.fairRankOne_row hp hP hBase hAnti y
    have := q.row_finite hp 0
    have hEf : E w=J.map w :=
      (congrArg E he).trans ((hAgree 0 X hX).symm.trans (J.fair_map_congr he.symm))
    have hf := finite_signed_conversion_congr hEf
    have hl : ν X=((E w).toSignedMeasure-(J.map w).toSignedMeasure).totalVariation univ := hLocal X hX
    rw [hf,sub_self,SignedMeasure.totalVariation_zero] at hl
    exact hl
  let U := ⋂ n,R n
  let V := fairFiniteRankPart R
  let X := fairFiniteRankStratum R
  let w := oddsGlobalRankEnvelope σ L b₀ b ε δ (fairFiniteRankLogTwo R) g
  have hX (n : ℕ) : MeasurableSet (X n) := (hBase _).diff (hBase _)
  have hXD : Pairwise (Disjoint on X) := fairFiniteRankStratum_disjoint hAnti
  have hU : MeasurableSet U := MeasurableSet.iInter hBase
  have hVU : Disjoint V U := by
    refine Set.disjoint_left.mpr fun x hx hy=>?_
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    exact hn.2 (mem_iInter.mp hy (n+3))
  have hR1 := fairRankOne_conull hp hP (hR 1)
  have hν1 : ν (R 1)ᶜ=0 :=
    le_antisymm ((hDom _).trans_eq (by rw [Measure.smul_apply,hR1,smul_zero])) bot_le
  have hWhole : ν univ=ν V+ν U := by
    rw [←measure_add_measure_compl (hBase 1),hν1,add_zero,←measure_inter_add_sdiff (R 1) (hBase 2),
      inter_eq_right.mpr (hAnti (by decide : 1≤2)),hForced,add_zero,
      ←fairFiniteRankPart_join_infinite hAnti,measure_union hVU hU]
  have hw : IntegrableOn w V μ :=
    (threshold_real_bounded_integrable μ
      (oddsGlobalRankEnvelope_measurable σ L b₀ b ε δ _ (fairFiniteRankLogTwo_measurable hBase) g hg)
      (oddsGlobalRankEnvelope_bounds σ hb₀ hb hε.le hδ _ fairFiniteRankLogTwo_nonneg g (fun x=>(hg01 x).1))).integrableOn
  have hRanks (n : ℕ) : (ν (X n)).toReal/2≤∫ x in X n,w x ∂μ := by
    have h := odds_intrinsic_finite_patch_tv hp hP hFull D hRow J E hE hERow hRec hJRec hDmass hMem
      hBase hAnti q hAgree σ g hg hg01 hGain hb₀ hb hσ hε hδ y (n+2) (by omega)
    have hEq : (∫ x in X n,oddsFinitePatchEnvelope σ L b₀ b ε δ (n+2) g x ∂μ)=
        ∫ x in X n,w x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (hX n)] with x hx
      have hL : Real.log 2*fairFiniteRankLogTwo R x=Real.log ((n+2:ℕ):ℝ) := by
        rw [fairFiniteRankLogTwo_spec hAnti hx]
        have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
        field_simp
      unfold w oddsGlobalRankEnvelope oddsFinitePatchEnvelope
      rw [hL]
    have he := hLocal (X n) (hX n)
    rw [he,←hEq]
    exact h
  have hh := odds_countable_rank_budget_assembly μ ν X hX hXD (rfl : V=⋃ n,X n) hWhole hDom w hw hRanks
  have hEq : ν univ=z0.val.totalVariation univ := by
    change ((D.map z0.val.totalVariation).map p) univ=_
    rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ,
      hDmass _ ((signedGeneratedBand_mem_iff T z0.val).mp z0.property)]
  rw [hEq] at hh
  exact hh

#print axioms odds_intrinsic_global_distributed_envelope
end ExactGlobalOddsIntrinsic
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

