
module
public import PrintedOddsAdditiveSubgroups
import all PrintedOddsAdditiveSubgroups
public import PrintedOneFairCoinExact
import all PrintedOneFairCoinExact
public import FairBinaryGlobalSectionUpper
import all FairBinaryGlobalSectionUpper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public import ActualDistributedUpperCore
import all ActualDistributedUpperCore
public section
open Set Filter MeasureTheory
open scoped ENNReal NNReal
namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

theorem odds_squared_gain_le_eight_integral
    (G : ℝ→ℝ) (hL : LipschitzWith 2 G) (hG : ∀ t∈Icc (0:ℝ) 1,G t∈Icc (0:ℝ) 1)
    {a : ℝ} (ha : a∈Icc (0:ℝ) 1) :
    G a ^ 2≤8*(∫ t in (0:ℝ)..1,G t) := by
  let d := G a/4
  have hd0 : 0≤d := div_nonneg (hG a ha).1 (by norm_num)
  have hd1 : d≤1/4 := div_le_div_of_nonneg_right (hG a ha).2 (by norm_num)
  obtain ⟨l,r,hl,hr,hLen,hDist⟩ :
      ∃ l r : ℝ,0≤l ∧ r≤1 ∧ r-l=d ∧ ∀ t∈Ioc l r,abs (t-a)≤d := by
    by_cases h : a≤1/2
    · refine ⟨a,a+d,ha.1,by linarith,by ring,?_⟩
      intro t ht
      exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
    · refine ⟨a-d,a,by linarith,ha.2,by ring,?_⟩
      intro t ht
      exact abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hSub : Ioc l r⊆Ioc (0:ℝ) 1 := fun t ht=>⟨hl.trans_lt ht.1,ht.2.trans hr⟩
  have hIcc : Ioc (0:ℝ) 1⊆Icc (0:ℝ) 1 := fun _ ht=>⟨ht.1.le,ht.2⟩
  have hLow (t : ℝ) (ht : t∈Ioc l r) : G a/2≤G t := by
    have hs := hL.dist_le_mul t a
    simp only [Real.dist_eq,NNReal.coe_ofNat] at hs
    have he := (abs_le.mp (hs.trans (mul_le_mul_of_nonneg_left (hDist t ht) (by norm_num)))).1
    dsimp [d] at he
    linarith
  have hAE : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1),G t∈Icc (0:ℝ) 1 := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
    exact hG t (hIcc ht)
  have hInt : IntegrableOn G (Ioc (0:ℝ) 1) volume :=
    Integrable.of_bound hL.continuous.measurable.aestronglyMeasurable 1
      (by filter_upwards [hAE] with t ht; rw [Real.norm_of_nonneg ht.1]; exact ht.2)
  have hI : IntegrableOn G (Ioc l r) volume := hInt.mono_set hSub
  have hC : IntegrableOn (fun _ : ℝ=>G a/2) (Ioc l r) volume := integrable_const _
  have h := setIntegral_mono_on hC hI measurableSet_Ioc hLow
  rw [integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,
    ENNReal.toReal_ofReal (hLen ▸ hd0),hLen] at h
  have hMono := setIntegral_mono_set hInt (hAE.mono fun _ ht=>ht.1) (ae_of_all _ hSub)
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hh := h.trans hMono
  dsimp [d] at hh
  linarith

theorem odds_uniform_from_integrated_square_test (G : ℝ→ℝ)
    (hL : LipschitzWith 2 G) (hG : ∀ t∈Icc (0:ℝ) 1,G t∈Icc (0:ℝ) 1)
    {d : ℝ} (hd : 0≤d) (h : (∫ t in (0:ℝ)..1,G t)≤d^2/8) :
    ∀ a∈Icc (0:ℝ) 1,G a≤d := by
  intro a ha
  have hcap := odds_squared_gain_le_eight_integral G hL hG ha
  by_contra! hbad
  have hUpper : G a^2≤d^2 := by linarith
  nlinarith [(mul_pos (sub_pos.mpr hbad) (add_pos_of_pos_of_nonneg (hd.trans_lt hbad) hd))]

#print axioms odds_squared_gain_le_eight_integral
#print axioms odds_uniform_from_integrated_square_test
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry

def oddsPriorClamp (t : ℝ) : ℝ := min (max t 0) 1

theorem oddsPriorClamp_bounds (t : ℝ) : oddsPriorClamp t∈Icc (0:ℝ) 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

theorem oddsPriorClamp_eq {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : oddsPriorClamp t=t := by
  simp [oddsPriorClamp,max_eq_left ht.1,min_eq_left ht.2]

theorem oddsPriorClamp_lip : LipschitzWith 1 oddsPriorClamp :=
  (LipschitzWith.id.max_const (0:ℝ)).min_const 1

theorem odds_clamped_weighted_meet_delta {X : Type*} [MeasurableSpace X]
    (a b : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b] (s t : ℝ) :
    abs (fairPriorWeightedMeet a b (oddsPriorClamp s)-fairPriorWeightedMeet a b (oddsPriorClamp t))
      ≤abs (s-t)*(a+b).real univ := by
  let p := fairBinaryPosterior a b
  let F (r : ℝ) (x : X) := min (oddsPriorClamp r*p x) ((1-oddsPriorClamp r)*(1-p x))
  have hP (x : X) : p x∈Icc (0:ℝ) 1 := fairBinaryPosterior_bounds a b x
  have hFm (r : ℝ) : Measurable (F r) :=
    (measurable_const.mul (fairBinaryPosterior_measurable a b)).min
      (measurable_const.mul (measurable_const.sub (fairBinaryPosterior_measurable a b)))
  have hFi (r : ℝ) : Integrable (F r) (a+b) := by
    apply Integrable.of_bound (hFm r).aestronglyMeasurable 1
    apply ae_of_all
    intro x
    have he := oddsPriorClamp_bounds r
    have h0 : 0≤F r x := le_min (mul_nonneg he.1 (hP x).1)
      (mul_nonneg (sub_nonneg.mpr he.2) (sub_nonneg.mpr (hP x).2))
    change ‖F r x‖≤1
    rw [Real.norm_of_nonneg h0]
    exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left (hP x).2 he.1).trans (by simpa using he.2))
  have hLip (x : X) : LipschitzWith 1 (fun r=>F r x) := by
    have hl0 : LipschitzWith 1 (fun r=>oddsPriorClamp r*p x) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simp only [Real.dist_eq,NNReal.coe_one,one_mul,←sub_mul,abs_mul,abs_of_nonneg (hP x).1]
      have h := oddsPriorClamp_lip.dist_le_mul s t
      rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] at h
      calc
        _ ≤ abs (oddsPriorClamp s-oddsPriorClamp t)*1 :=
          mul_le_mul_of_nonneg_left (hP x).2 (abs_nonneg _)
        _ ≤ _ := by rwa [mul_one]
    have hl1 : LipschitzWith 1 (fun r=>(1-oddsPriorClamp r)*(1-p x)) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      have he : ((1-oddsPriorClamp s)*(1-p x)-(1-oddsPriorClamp t)*(1-p x))=
          (oddsPriorClamp t-oddsPriorClamp s)*(1-p x) := by ring
      simp only [Real.dist_eq,NNReal.coe_one,one_mul,he,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hP x).2)]
      have h := oddsPriorClamp_lip.dist_le_mul t s
      rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,abs_sub_comm t s] at h
      exact (mul_le_mul_of_nonneg_left (by linarith [(hP x).1] : 1-p x≤1) (abs_nonneg _)).trans (by simpa)
    simpa only [max_self] using hl0.min hl1
  have hId (r : ℝ) : fairPriorWeightedMeet a b (oddsPriorClamp r)=∫ x,F r x ∂(a+b) :=
    fairPriorWeightedMeet_integral a b _ (oddsPriorClamp_bounds _)
  rw [hId,hId,←integral_sub (hFi s) (hFi t)]
  refine abs_integral_le_integral_abs.trans ?_
  have h := integral_mono ((hFi s).sub (hFi t)).abs (integrable_const (abs (s-t) : ℝ)) (fun x=>?_ )
  · rw [integral_const,smul_eq_mul,mul_comm] at h
    exact h
  · change abs (F s x-F t x)≤abs (s-t)
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using (hLip x).dist_le_mul s t

theorem odds_fairWeightedMeet_mass_bound {X : Type*} [MeasurableSpace X]
    (a b : Measure X) [IsFiniteMeasure a] [IsFiniteMeasure b] {s : ℝ} (hs : s∈Icc (0:ℝ) 1) :
    fairPriorWeightedMeet a b s∈Icc (0:ℝ) (a.real univ) := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  let z := ENNReal.ofReal s • a
  have hz : z≤a := by
    intro W
    rw [show z=ENNReal.ofReal s • a from rfl,Measure.smul_apply,smul_eq_mul]
    simpa only [one_mul] using mul_le_mul_left
      (show ENNReal.ofReal s≤1 by rw [←ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hs.2) (a W)
  exact ENNReal.toReal_mono (measure_ne_top _ _) ((inf_le_left.trans hz) univ)

theorem odds_weighted_prior_from_local_Brier
    {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    (a b : Measure X) (c d : Measure Ω)
    [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] [IsFiniteMeasure d]
    {r ε : ℝ} (hr : 0<r) (hε : 0≤ε)
    (ha : a.real univ=r) (hb : b.real univ=r) (hc : c.real univ=r) (hd : d.real univ=r)
    (hMono : ∀ t∈Icc (0:ℝ) 1,fairPriorWeightedMeet c d t≤fairPriorWeightedMeet a b t)
    (hBrier : fairBinaryRisk a b-fairBinaryRisk c d≤r*ε^2/16) :
    ∀ t∈Icc (0:ℝ) 1,fairPriorWeightedMeet a b t-fairPriorWeightedMeet c d t≤r*ε := by
  let G (t : ℝ) := (fairPriorWeightedMeet a b (oddsPriorClamp t)-
    fairPriorWeightedMeet c d (oddsPriorClamp t))/(2*r)
  have hR : 0<2*r := by positivity
  have hL : LipschitzWith 2 G := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_ofNat]
    have hA := odds_clamped_weighted_meet_delta a b s t
    have hB := odds_clamped_weighted_meet_delta c d s t
    rw [measureReal_add_apply,ha,hb] at hA
    rw [measureReal_add_apply,hc,hd] at hB
    unfold G
    rw [←sub_div,abs_div,abs_of_pos hR]
    apply (div_le_iff₀ hR).mpr
    let w := fun x=>fairPriorWeightedMeet a b (oddsPriorClamp x)
    let v := fun x=>fairPriorWeightedMeet c d (oddsPriorClamp x)
    change abs ((w s-v s)-(w t-v t))≤_
    rw [show (w s-v s)-(w t-v t)=(w s-w t)-(v s-v t) by ring]
    have h₁ := abs_sub_le (w s-w t) 0 (v s-v t)
    rw [sub_zero,zero_sub,abs_neg] at h₁
    change |w s-w t|≤abs (s-t)*(r+r) at hA
    change |v s-v t|≤abs (s-t)*(r+r) at hB
    exact h₁.trans (by nlinarith)
  have hG (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : G t∈Icc (0:ℝ) 1 := by
    unfold G
    rw [oddsPriorClamp_eq ht]
    refine ⟨div_nonneg (sub_nonneg.mpr (hMono _ ht)) hR.le, (div_le_one hR).mpr ?_⟩
    have h := (odds_fairWeightedMeet_mass_bound a b ht).2
    rw [ha] at h
    linarith [(odds_fairWeightedMeet_mass_bound c d ht).1]
  have hInt : (∫ t in (0:ℝ)..1,G t)≤(ε/2)^2/8 := by
    have h : (∫ t in (0:ℝ)..1,G t)= (fairBinaryRisk a b-fairBinaryRisk c d)/(2*r) := by
      have h' : (∫ t in (0:ℝ)..1,G t)=
          ∫ t in (0:ℝ)..1,(fairPriorWeightedMeet a b t-fairPriorWeightedMeet c d t)/(2*r) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le zero_le_one] at ht
        simp only [G,oddsPriorClamp_eq ht]
      rw [h',intervalIntegral.integral_div,intervalIntegral.integral_sub,
        ←fairPriorWeightedMeet_fairRisk,←fairPriorWeightedMeet_fairRisk]
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact fairPriorWeightedMeet_integrable _ _
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact fairPriorWeightedMeet_integrable _ _
    rw [h]
    apply (div_le_iff₀ hR).mpr
    linarith [show ((ε/2)^2/8)*(2*r)=r*ε^2/16 by ring]
  intro t ht
  have h := odds_uniform_from_integrated_square_test G hL hG (div_nonneg hε (by norm_num)) hInt t ht
  unfold G at h
  rw [oddsPriorClamp_eq ht] at h
  have hh := (div_le_iff₀ hR).mp h
  linarith [show ε/2*(2*r)=r*ε by ring]

#print axioms odds_weighted_prior_from_local_Brier
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

section PhysicalWeightedIntegral
variable {S J : Type*} [MeasurableSpace S] [Fintype J] [MeasurableSpace J]
  [MeasurableSingletonClass J]

theorem odds_fairTaggedLaw_nnreal_smul (u : J→Measure S) (a : ℝ≥0) :
    a • fairTaggedLaw u=fairTaggedLaw (fun j=>a •u j) := by
  unfold fairTaggedLaw
  rw [Measure.sum_fintype,Measure.sum_fintype,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _hj
  exact (Measure.map_smul _ (fairTagInsert_measurable j).aemeasurable).symm

theorem odds_fairTaggedLaw_weighted_meet (u v : J→Measure S) (a b : ℝ≥0) :
    (((a • fairTaggedLaw u)⊓(b • fairTaggedLaw v)) univ)=
      ∑ j,((a • u j)⊓(b • v j)) univ := by
  rw [odds_fairTaggedLaw_nnreal_smul,odds_fairTaggedLaw_nnreal_smul,fairTagLaw_meet]
  simp only [fairTaggedLaw,Measure.sum_apply _ MeasurableSet.univ,
    Measure.map_apply (fairTagInsert_measurable _) MeasurableSet.univ,preimage_univ,tsum_fintype]

theorem odds_weighted_carrier_defect_measure
    (H : FairPhysicalTags S J) (κ a b : Measure S)
    [IsFiniteMeasure κ] [IsFiniteMeasure a] [IsFiniteMeasure b]
    (α β : ℝ≥0) (E : S→ℝ≥0∞) (hE : Measurable E)
    (hPoint : ∀ᵐ x ∂κ,(min ((α:ℝ≥0∞)*a.rnDeriv κ x) ((β:ℝ≥0∞)*b.rnDeriv κ x))≤
      (∑ j,min ((α:ℝ≥0∞)*fairCarrierDensity H κ a j x)
        ((β:ℝ≥0∞)*fairCarrierDensity H κ b j x))+E x) :
    (((α • a)⊓(β • b)) univ)≤
      (((α • fairCarrierEncoder H κ a)⊓(β • fairCarrierEncoder H κ b)) univ)+∫⁻ x,E x ∂κ := by
  obtain ⟨C,hC,hκ,ha,hb⟩ := fairCarrier_common_cut κ a b
  let D (j : J) (x : S) := min ((α:ℝ≥0∞)*fairCarrierDensity H κ a j x)
    ((β:ℝ≥0∞)*fairCarrierDensity H κ b j x)
  let F (x : S) := min ((α:ℝ≥0∞)*a.rnDeriv κ x) ((β:ℝ≥0∞)*b.rnDeriv κ x)
  have hD (j : J) : Measurable (D j) :=
    (measurable_const.mul (fairCarrierDensity_measurable H κ a j)).min
      (measurable_const.mul (fairCarrierDensity_measurable H κ b j))
  have hCut (u v : Measure S) [IsFiniteMeasure u] [IsFiniteMeasure v] :
      (α • u⊓β • v)=(α • u.restrict C⊓β • v.restrict C)+(α • u.restrict Cᶜ⊓β • v.restrict Cᶜ) := by
    rw [←Measure.restrict_smul,←Measure.restrict_smul,←Measure.restrict_smul,←Measure.restrict_smul,
      ←finite_measure_restrict_meet _ _ hC,←finite_measure_restrict_meet _ _ hC.compl,
      Measure.restrict_add_restrict_compl hC]
  have hAC (f g : S→ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
      [IsFiniteMeasure (κ.withDensity f)] [IsFiniteMeasure (κ.withDensity g)] :
      (α • κ.withDensity f⊓β • κ.withDensity g)=
        κ.withDensity (fun x=>min ((α:ℝ≥0∞)*f x) ((β:ℝ≥0∞)*g x)) := by
    rw [show (α • κ.withDensity f)=κ.withDensity ((α:ℝ≥0∞) • f) from
      (withDensity_smul _ hf).symm,show (β • κ.withDensity g)=κ.withDensity ((β:ℝ≥0∞) • g) from
      (withDensity_smul _ hg).symm]
    letI : IsFiniteMeasure (κ.withDensity ((α:ℝ≥0∞) • f)) := by
      rw [withDensity_smul _ hf]
      exact (κ.withDensity f).smul_finite ENNReal.coe_ne_top
    exact finite_measure_density_meet _ (measurable_const.mul hf) (measurable_const.mul hg)
  let W := α • a.restrict Cᶜ⊓β • b.restrict Cᶜ
  have hOld : (α • a⊓β • b)=κ.withDensity F+W := by
    rw [hCut a b,fairCarrier_cut_rn κ a hC hκ ha,fairCarrier_cut_rn κ b hC hκ hb]
    letI : IsFiniteMeasure (κ.withDensity (a.rnDeriv κ)) :=
      isFiniteMeasure_of_le _ (Measure.withDensity_rnDeriv_le a κ)
    letI : IsFiniteMeasure (κ.withDensity (b.rnDeriv κ)) :=
      isFiniteMeasure_of_le _ (Measure.withDensity_rnDeriv_le b κ)
    rw [hAC _ _ (Measure.measurable_rnDeriv a κ) (Measure.measurable_rnDeriv b κ)]
  have hNew (j : J) : (α • fairCarrierTag H κ a j⊓β • fairCarrierTag H κ b j)=
      κ.withDensity (D j)+H.singular j • W := by
    rw [hCut (fairCarrierTag H κ a j) (fairCarrierTag H κ b j),
      fairCarrierTag_cut_ac H κ a j hC hκ ha,fairCarrierTag_cut_ac H κ b j hC hκ hb,
      fairCarrierTag_cut_singular H κ a j hC hκ ha,
      fairCarrierTag_cut_singular H κ b j hC hκ hb]
    letI : IsFiniteMeasure (κ.withDensity (fairCarrierDensity H κ a j)) :=
      isFiniteMeasure_of_le a ((withDensity_mono (ae_of_all _ fun x=>H.weight_le j x _)).trans
        (Measure.withDensity_rnDeriv_le a κ))
    letI : IsFiniteMeasure (κ.withDensity (fairCarrierDensity H κ b j)) :=
      isFiniteMeasure_of_le b ((withDensity_mono (ae_of_all _ fun x=>H.weight_le j x _)).trans
        (Measure.withDensity_rnDeriv_le b κ))
    rw [hAC _ _ (fairCarrierDensity_measurable H κ a j) (fairCarrierDensity_measurable H κ b j)]
    congr 1
    unfold W
    rw [smul_smul α,smul_smul β,mul_comm α,mul_comm β,←smul_smul,←smul_smul,←smul_measure_nnreal_inf]
  have hAdv : (∫⁻ x,F x ∂κ)≤(∑ j, ∫⁻ x,D j x ∂κ)+∫⁻ x,E x ∂κ := by
    have h := lintegral_mono_ae hPoint
    change (∫⁻ x,F x ∂κ)≤∫⁻ x,(∑ j,D j x)+E x ∂κ at h
    rw [lintegral_add_right _ hE,lintegral_finsetSum _ (fun j _=>hD j)] at h
    exact h
  rw [hOld,fairCarrierEncoder,fairCarrierEncoder,odds_fairTaggedLaw_weighted_meet]
  simp_rw [hNew,Measure.add_apply,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  rw [Finset.sum_add_distrib]
  have hW : (∑ j,((H.singular j) • W) univ)=W univ := by
    change (∑ j,(H.singular j:ℝ≥0∞)*W univ)=W univ
    rw [←Finset.sum_mul,←ENNReal.ofNNReal_finsetSum,H.singular_sum,ENNReal.coe_one,one_mul]
  rw [hW]
  exact (add_le_add hAdv (le_refl (W univ))).trans_eq (by ac_rfl)

#print axioms odds_weighted_carrier_defect_measure
end PhysicalWeightedIntegral
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

theorem odds_log_profile_density_shift {S : Type*} [MeasurableSpace S]
    (H : FairPhysicalTags S Bool) (q : Bool→S→ℝ→ℝ) (c : S→ℝ)
    (hW : H.weight=fairPhysicalLogWeight q c) (hq0 : ∀ j x r,0≤q j x r)
    (x : S) (t : ℝ) (u v : ℝ≥0∞) (hu : u≠∞) (hv : v≠∞)
    (L : ℝ) (hL : 0≤L) (hShift : ∀ j r,abs (q j x (r+t)-q j x r)≤L)
    (α β : ℝ≥0) (hα : (α:ℝ)=(β:ℝ)*Real.exp t) :
    min ((α:ℝ≥0∞)*u) ((β:ℝ≥0∞)*v)≤
      (∑ j,min ((α:ℝ≥0∞)*H.weight j x u) ((β:ℝ≥0∞)*H.weight j x v))+
        ENNReal.ofReal (2*(α:ℝ)*L)*u := by
  have hfinite (a : ℝ≥0∞) (ha : a≠∞) (j : Bool) : H.weight j x a≠∞ :=
    ne_top_of_le_ne_top ha (H.weight_le j x a)
  apply (ENNReal.toReal_le_toReal
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hu) (min_le_left _ _))
    (ENNReal.add_ne_top.mpr ⟨ENNReal.sum_ne_top.mpr (fun j _=>
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfinite u hu j)) (min_le_left _ _)),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu⟩)).mp
  let A := u.toReal
  let B := v.toReal
  let a := (α:ℝ)
  let b := (β:ℝ)
  let g (j : Bool) (r : ℝ) := r*q j x (c x+Real.log r)
  have hn (j : Bool) {r : ℝ} (hr : 0≤r) : 0≤g j r := mul_nonneg hr (hq0 j x _)
  have he (j : Bool) {r : ℝ} (hr : 0≤r) :
      H.weight j x (ENNReal.ofReal r)=ENNReal.ofReal (g j r) := by
    rw [hW,fairPhysicalLogWeight_ofReal _ _ _ _ hr]
  have hT (j : Bool) (w : ℝ≥0∞) (hw : w≠∞) : (H.weight j x w).toReal=g j w.toReal := by
    calc
      _ = (H.weight j x (ENNReal.ofReal w.toReal)).toReal := by rw [ENNReal.ofReal_toReal hw]
      _ = _ := by rw [he j ENNReal.toReal_nonneg,ENNReal.toReal_ofReal (hn j ENNReal.toReal_nonneg)]
  have hm (j : Bool) (d e : ℝ≥0∞) (hd : d≠∞) (he' : e≠∞) :
      (min ((α:ℝ≥0∞)*H.weight j x d) ((β:ℝ≥0∞)*H.weight j x e)).toReal=
        min (a*g j d.toReal) (b*g j e.toReal) := by
    rw [ENNReal.toReal_min (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfinite d hd j))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfinite e he' j))]
    simp only [ENNReal.toReal_mul,ENNReal.coe_toReal,hT j d hd,hT j e he',a,b]
  rw [ENNReal.toReal_add (ENNReal.sum_ne_top.mpr (fun j _=>
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfinite u hu j)) (min_le_left _ _)))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu),
    ENNReal.toReal_sum (fun j _=>ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfinite u hu j)) (min_le_left _ _))]
  simp_rw [hm _ u v hu hv]
  rw [ENNReal.toReal_min (ENNReal.mul_ne_top ENNReal.coe_ne_top hu)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hv),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (by positivity : 0≤2*(α:ℝ)*L)]
  change min (a*A) (b*B)≤(∑ j,min (a*g j A) (b*g j B))+2*a*L*A
  have hB : 0≤B := ENNReal.toReal_nonneg
  have hA : 0≤A := ENNReal.toReal_nonneg
  let k := Real.exp t
  have hk : 0<k := Real.exp_pos _
  have hScale : a=b*k := hα
  have hNorm (j : Bool) : abs (a*g j A-b*g j (k*A))≤a*A*L := by
    rcases hA.eq_or_lt with ha|ha
    · have h0 : A=0 := ha.symm
      simp [h0,g]
    have hEq : c x+Real.log (k*A)=(c x+Real.log A)+t := by
      rw [Real.log_mul hk.ne' ha.ne']
      dsimp [k]
      rw [Real.log_exp]
      ring
    unfold g
    rw [hEq]
    rw [show a*(A*q j x (c x+Real.log A))-b*(k*A*q j x (c x+Real.log A+t))=
      -(a*A*(q j x (c x+Real.log A+t)-q j x (c x+Real.log A))) by rw [hScale]; ring,
      abs_neg,abs_mul,abs_of_nonneg (mul_nonneg α.coe_nonneg hA)]
    exact mul_le_mul_of_nonneg_left (hShift j _) (mul_nonneg α.coe_nonneg hA)
  have hMono (j : Bool) {r s : ℝ} (hr : 0≤r) (hs : r≤s) : g j r≤g j s := by
    have h := H.mono j x (ENNReal.ofReal_le_ofReal hs)
    rw [he j hr,he j (hr.trans hs)] at h
    exact (ENNReal.ofReal_le_ofReal_iff (hn j (hr.trans hs))).mp h
  have hSum (r : ℝ) (hr : 0≤r) : (∑ j,g j r)=r := by
    have h := congrArg ENNReal.toReal (H.sum_eq x (ENNReal.ofReal r))
    simp only [he _ hr] at h
    rw [ENNReal.toReal_sum (fun j _=>ENNReal.ofReal_ne_top),ENNReal.toReal_ofReal hr] at h
    simpa only [ENNReal.toReal_ofReal (hn _ hr)] using h
  have hMin (j : Bool) : min (b*g j (k*A)) (b*g j B)=b*g j (min (k*A) B) := by
    rcases le_total (k*A) B with h|h
    · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left (hMono j (mul_nonneg hk.le hA) h) β.coe_nonneg)]
    · rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left (hMono j hB h) β.coe_nonneg)]
  have hLower (j : Bool) :
      b*g j (min (k*A) B)≤min (a*g j A) (b*g j B)+a*A*L := by
    have hh := (abs_le.mp (hNorm j)).1
    rw [←hMin]
    have hE : 0≤a*A*L := mul_nonneg (mul_nonneg α.coe_nonneg hA) hL
    by_cases hz : a*g j A≤b*g j B
    · rw [min_eq_left hz]
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right (le_of_not_ge hz)]
      exact (min_le_right _ _).trans (le_add_of_nonneg_right hE)
  have Hs := Finset.sum_le_sum (fun j (_ : j∈(Finset.univ:Finset Bool))=>hLower j)
  rw [←Finset.mul_sum,hSum _ (le_min (mul_nonneg hk.le hA) hB),Finset.sum_add_distrib] at Hs
  have hI : b*min (k*A) B=min (a*A) (b*B) := by
    rw [hScale]
    rcases le_total (k*A) B with h|h
    · rw [min_eq_left h,min_eq_left (by nlinarith [mul_le_mul_of_nonneg_left h β.coe_nonneg])]
      ring
    · rw [min_eq_right h,min_eq_right (by nlinarith [mul_le_mul_of_nonneg_left h β.coe_nonneg])]
  rw [hI] at Hs
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat] at Hs
  exact Hs.trans_eq (by ring)

#print axioms odds_log_profile_density_shift
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

theorem odds_actual_log_profile_weighted_gain {S : Type*} [MeasurableSpace S]
    [MeasurableSpace Bool] [MeasurableSingletonClass Bool]
    (H : FairPhysicalTags S Bool) (q : Bool→S→ℝ→ℝ) (c : S→ℝ)
    (hW : H.weight=fairPhysicalLogWeight q c) (hq0 : ∀ j x r,0≤q j x r)
    (κ a b : Measure S) [IsFiniteMeasure κ] [IsFiniteMeasure a] [IsFiniteMeasure b]
    (t : ℝ) (L : S→ℝ) (hL : Measurable L) (hL0 : ∀ x,0≤L x) (hLi : Integrable L a)
    (hShift : ∀ᵐ x ∂κ,∀ j r,abs (q j x (r+t)-q j x r)≤L x) :
    let α := Real.exp t/(1+Real.exp t)
    fairPriorWeightedMeet a b α-
      fairPriorWeightedMeet (fairCarrierEncoder H κ a) (fairCarrierEncoder H κ b) α≤
        2*α*(∫ x,L x ∂a) := by
  let α := Real.exp t/(1+Real.exp t)
  have ha : α∈Icc (0:ℝ) 1 := ⟨by dsimp [α]; positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  let v := α.toNNReal
  let w := (1-α).toNNReal
  have hv : (v:ℝ)=α := Real.coe_toNNReal _ ha.1
  have hw : (w:ℝ)=1-α := Real.coe_toNNReal _ (sub_nonneg.mpr ha.2)
  have he : (v:ℝ)=(w:ℝ)*Real.exp t := by
    rw [hv,hw]
    dsimp [α]
    field_simp
    ring
  let F (x : S) := ENNReal.ofReal (2*α*L x)
  let E (x : S) := F x*a.rnDeriv κ x
  have hF : Measurable F := (measurable_const.mul hL).ennreal_ofReal
  have hE : Measurable E := hF.mul (Measure.measurable_rnDeriv _ _)
  have hPoint : ∀ᵐ x ∂κ,min ((v:ℝ≥0∞)*a.rnDeriv κ x) ((w:ℝ≥0∞)*b.rnDeriv κ x)≤
      (∑ j,min ((v:ℝ≥0∞)*fairCarrierDensity H κ a j x)
        ((w:ℝ≥0∞)*fairCarrierDensity H κ b j x))+E x := by
    filter_upwards [Measure.rnDeriv_lt_top a κ,Measure.rnDeriv_lt_top b κ,hShift] with x hx hy h
    have H' := odds_log_profile_density_shift H q c hW hq0 x t _ _ hx.ne hy.ne
      (L x) (hL0 x) h v w he
    simpa only [hv,fairCarrierDensity,E,F] using H'
  have hAdv := odds_weighted_carrier_defect_measure H κ a b v w E hE hPoint
  have hInt : (∫⁻ x,E x ∂κ)≤∫⁻ x,F x ∂a := by
    calc
      _ = ∫⁻ x,F x ∂κ.withDensity (a.rnDeriv κ) := by
        rw [lintegral_withDensity_eq_lintegral_mul κ (Measure.measurable_rnDeriv _ _) hF]
        apply lintegral_congr
        intro x
        exact mul_comm _ _
      _ ≤ _ := lintegral_mono' (Measure.withDensity_rnDeriv_le _ _) le_rfl
  have hFtop : (∫⁻ x,F x ∂a)≠∞ :=
    (lintegral_ofReal_ne_top_iff_integrable (hLi.const_mul (2*α)).aestronglyMeasurable
      (ae_of_all _ fun x=>by exact mul_nonneg (by positivity) (hL0 x))).2 (hLi.const_mul _)
  have hFt : (∫⁻ x,F x ∂a).toReal=2*α*(∫ x,L x ∂a) := by
    rw [←integral_const_mul]
    exact (integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x=>mul_nonneg (by positivity) (hL0 x))
      (hLi.const_mul (2*α)).aestronglyMeasurable).symm
  have hNew : (v • fairCarrierEncoder H κ a⊓w • fairCarrierEncoder H κ b) univ≠∞ := by
    letI : IsFiniteMeasure (fairCarrierEncoder H κ a) := fairTaggedLaw_finite _
    apply ne_top_of_le_ne_top (measure_ne_top (v • fairCarrierEncoder H κ a) univ)
    exact (inf_le_left : (v • fairCarrierEncoder H κ a⊓w • fairCarrierEncoder H κ b)≤v • fairCarrierEncoder H κ a) univ
  have H' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hNew,hFtop⟩)
    (hAdv.trans (add_le_add le_rfl hInt))
  rw [ENNReal.toReal_add hNew hFtop,hFt] at H'
  simp only [fairPriorWeightedMeet]
  change ((v • a⊓w • b) univ).toReal-
    ((v • fairCarrierEncoder H κ a⊓w • fairCarrierEncoder H κ b) univ).toReal≤_
  exact sub_le_iff_le_add.mpr (H'.trans_eq (add_comm _ _))

#print axioms odds_actual_log_profile_weighted_gain
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry InvariantsUniversality.MeasureGeometry.OddsSubgroups
open Function
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable [MeasurableSpace Bool] [MeasurableSingletonClass Bool]

noncomputable def oddsDistributedTags {B : ℝ} (hB : 0≤B) (f : ℝ→ℝ)
    (hf : ∀ x,f x∈Icc (0:ℝ) B) (hLip : LipschitzWith 1 f) : FairPhysicalTags S Bool :=
  FairPhysicalTags.ofLogProfile (fun j _ r=>oddsTagProfile B f j r) (fun _=>0)
    (by
      intro j
      have hm : Measurable (fun z : S×ℝ=>f (-z.2)) := hLip.continuous.measurable.comp measurable_snd.neg
      cases j
      · exact measurable_const.sub (measurable_const.mul hm)
      · exact measurable_const.add (measurable_const.mul hm)) measurable_const _ _ (oddsTagAmplitude_pos hB).le le_rfl
    (fun j _ r=>oddsTagProfile_floor hB hf j r)
    (fun j _ t u=>oddsTagProfile_Lip hB hLip j t u)
    (fun _ t=>by norm_num [oddsTagProfile])
    (fun j=>if j then 1 else 0) (by simp)

theorem odds_tag_amplitude_le_half {B : ℝ} (hB : 0≤B) : oddsTagAmplitude B≤1/2 := by
  have h : 0<4*(1+B) := by positivity
  unfold oddsTagAmplitude
  apply (div_le_iff₀ h).mpr
  linarith

theorem odds_distributed_tags_gain_restricted {p : S→X} (hp : Measurable p)
    (μ : Measure X) [IsFiniteMeasure μ] (V : Set X) (hV : MeasurableSet V)
    {B : ℝ} (hB : 0≤B) (f : ℝ→ℝ) (hf : ∀ x,f x∈Icc (0:ℝ) B)
    (hLip : LipschitzWith 1 f) (κ a b : Measure S)
    [IsFiniteMeasure κ] [IsFiniteMeasure a] [IsFiniteMeasure b]
    (hκ : κ (p ⁻¹' V)ᶜ=0) (ha : a.map p=μ)
    (t k : ℝ) (hk : 0≤k) (hShift : ∀ r,abs (f (r+t)-f r)≤k) :
    let H := oddsDistributedTags (S:=S) hB f hf hLip
    let α := Real.exp t/(1+Real.exp t)
    fairPriorWeightedMeet a b α-
      fairPriorWeightedMeet (fairCarrierEncoder H κ a) (fairCarrierEncoder H κ b) α≤μ.real V*k := by
  let H := oddsDistributedTags (S:=S) hB f hf hLip
  let α := Real.exp t/(1+Real.exp t)
  have hα : 0≤α := by dsimp [α]; positivity
  have hα' : α≤1 := (div_le_one (by positivity)).mpr (by linarith)
  let c := oddsTagAmplitude B
  let L := (p ⁻¹' V).indicator (fun _=>c*k)
  have hL0 (x : S) : 0≤L x := indicator_nonneg (fun _ _=>mul_nonneg (oddsTagAmplitude_pos hB).le hk) x
  have hLi : Integrable L a := (integrable_const _).indicator (hp hV)
  have hShift' : ∀ᵐ x ∂κ,∀ (j : Bool) r,
      abs (oddsTagProfile B f j (r+t)-oddsTagProfile B f j r)≤L x := by
    filter_upwards [ae_iff.mpr hκ] with x hx j r
    have hx' : x∈p ⁻¹' V := by simpa only [mem_compl_iff,not_not] using hx
    have h := hShift (-(r+t))
    rw [show -(r+t)+t= -r by ring,abs_sub_comm] at h
    rw [show L x=c*k from indicator_of_mem hx' _]
    suffices h' : abs (oddsTagProfile B f j (r+t)-oddsTagProfile B f j r)=
        c*abs (f (-(r+t))-f (-r)) by
      exact h'.trans_le (mul_le_mul_of_nonneg_left h (oddsTagAmplitude_pos hB).le)
    cases j <;> simp only [oddsTagProfile,Bool.false_eq_true,ite_false,ite_true]
    · change abs ((1/2-c*f (-(r+t)))-(1/2-c*f (-r)))=_
      rw [show (1/2-c*f (-(r+t)))-(1/2-c*f (-r))= -(c*(f (-(r+t))-f (-r))) by ring,
        abs_neg,abs_mul,abs_of_nonneg (oddsTagAmplitude_pos hB).le]
    · change abs ((1/2+c*f (-(r+t)))-(1/2+c*f (-r)))=_
      rw [show (1/2+c*f (-(r+t)))-(1/2+c*f (-r))=c*(f (-(r+t))-f (-r)) by ring,
        abs_mul,abs_of_nonneg (oddsTagAmplitude_pos hB).le]
  have h := odds_actual_log_profile_weighted_gain H (fun j _ r=>oddsTagProfile B f j r)
    (fun _=>0) rfl (fun j _ r=>(oddsTagAmplitude_pos hB).le.trans (oddsTagProfile_floor hB hf j r))
    κ a b t L (measurable_const.indicator (hp hV)) hL0 hLi hShift'
  have hInt : (∫ x,L x ∂a)=μ.real V*(c*k) := by
    rw [integral_indicator (hp hV),integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ,
      ←Measure.map_apply hp hV,ha]
    rfl
  rw [hInt] at h
  change _≤μ.real V*k
  refine h.trans ?_
  have hm : 2*α*c≤1 := by
    have h₁ := mul_le_mul_of_nonneg_right hα' (oddsTagAmplitude_pos hB).le
    have h₂ := odds_tag_amplitude_le_half hB
    dsimp [c] at *
    nlinarith
  calc
    2*α*(μ.real V*(c*k))=(2*α*c)*(μ.real V*k) := by ring
    _≤_ := mul_le_of_le_one_left (mul_nonneg ENNReal.toReal_nonneg hk) hm

theorem odds_finite_rank_tags_gain_linear {p : S→X} (hp : Measurable p)
    (μ : Measure X) [IsFiniteMeasure μ] (ν : X→ℝ) (hν : Measurable ν)
    (hν01 : ∀ x,ν x∈Icc (0:ℝ) 1)
    (κ a b : Measure S) [IsFiniteMeasure κ] [IsFiniteMeasure a] [IsFiniteMeasure b]
    (ha : a.map p=μ) (t : ℝ) :
    let H := fairFiniteRankTags hp ν hν hν01
    let α := Real.exp t/(1+Real.exp t)
    fairPriorWeightedMeet a b α-
      fairPriorWeightedMeet (fairCarrierEncoder H κ a) (fairCarrierEncoder H κ b) α≤
        (|t|/4)*(∫ x,ν x ∂μ) := by
  let H := fairFiniteRankTags hp ν hν hν01
  let α := Real.exp t/(1+Real.exp t)
  have hα : 0≤α := by dsimp [α]; positivity
  have hα' : α≤1 := (div_le_one (by positivity)).mpr (by linarith)
  let L (x : S) := ν (p x)/8*|t|
  have hL : Measurable L := ((hν.comp hp).div_const _).mul_const _
  have hL0 (x : S) : 0≤L x := mul_nonneg (div_nonneg (hν01 _).1 (by norm_num)) (abs_nonneg _)
  have hLi : Integrable L a := by
    have h : Integrable (ν ∘ p) a := Integrable.of_bound (hν.comp hp).aestronglyMeasurable 1
      (ae_of_all _ fun x=>by
        change ‖ν (p x)‖≤1
        rw [Real.norm_of_nonneg (hν01 _).1]
        exact (hν01 _).2)
    exact (h.div_const 8).mul_const _
  have h := odds_actual_log_profile_weighted_gain H (fairFiniteRankLogProfile ν p)
    (fun _=>0) rfl (fun j x r=>(by norm_num : 0≤(3:ℝ)/8).trans (fairTwoTagProfile_floor (ν (p x)) r j))
    κ a b t L hL hL0 hLi (ae_of_all _ fun x j r=>by
      have h := fairFiniteRankLogProfile_slope (p:=p) hν01 j x (r+t) r
      rwa [add_sub_cancel_left] at h)
  have hInt : (∫ x,L x ∂a)=((∫ x,ν x ∂μ)/8)*|t| := by
    unfold L
    rw [integral_mul_const,integral_div,←integral_map hp.aemeasurable hν.aestronglyMeasurable,ha]
  rw [hInt] at h
  change _≤_
  refine h.trans ?_
  have hN : 0≤(|t|/4)*(∫ x,ν x ∂μ) :=
    mul_nonneg (div_nonneg (abs_nonneg _) (by norm_num)) (integral_nonneg fun x=>(hν01 x).1)
  calc
    2*α*(((∫ x,ν x ∂μ)/8)*|t|)=α*((|t|/4)*(∫ x,ν x ∂μ)) := by ring
    _≤_ := mul_le_of_le_one_left hN hα'

#print axioms odds_distributed_tags_gain_restricted
#print axioms odds_finite_rank_tags_gain_linear
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

namespace InvariantsAndUniversality.MeasureGeometry
open InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder InvariantsAndUniversality.StatisticalExperiments Function
open scoped BigOperators Topology
noncomputable section
section FairOddsFiniteHeadActual
universe us ub uy
variable {S : Type us} {B : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace B]
variable {P : Y→Measure S} [∀ y,IsFiniteMeasure (P y)] [Nonempty Y]
variable {p : S→B} {μ : Measure B} [IsProbabilityMeasure μ]
variable [MeasurableSpace Bool] [MeasurableSingletonClass Bool]
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000

theorem fairOdds_finite_head_actual (hp : Measurable p) (hP : ∀ y,(P y).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    (M : ℕ) (X : Fin M→Set B) (hX : ∀ m,MeasurableSet (X m))
    (hXd : Pairwise (Disjoint on X))
    (C : (m : Fin M)→Fin (m.val+2)→Set S)
    (γ : (m : Fin M)→Fin (m.val+2)→Measure S)
    (hC : ∀ m j,MeasurableSet (C m j)) (hSub : ∀ m j,C m j⊆p ⁻¹' X m)
    (hDisj : ∀ m,Pairwise (Disjoint on C m))
    (hR : ∀ m j,SupportedBaseRow P p μ (X m) (C m j) (γ m j))
    (ν : B→ℝ) (hν : Measurable ν) (hD : ∀ x,ν x∈Icc (0:ℝ) 1) :
    ∃ T : Measure S→Measure (Bool×S),
      (∀ y,IsProbabilityMeasure (T (P y))) ∧
      (∀ y,(T (P y)).map (p ∘ Prod.snd)=μ) ∧
      (∀ y {C : Set B},MeasurableSet C →
        T ((P y).restrict (p ⁻¹' C))=(T (P y)).restrict ((p ∘ Prod.snd) ⁻¹' C)) ∧
      (∀ y z,overlapDistance (T (P y)) (T (P z))=overlapDistance (P y) (P z)) ∧
      (∀ y z t,let α := Real.exp t/(1+Real.exp t)
        fairPriorWeightedMeet (P y) (P z) α-fairPriorWeightedMeet (T (P y)) (T (P z)) α≤(|t|/4)*(∫ x,ν x ∂μ)) ∧
      ∀ A : Measure S→Measure (Bool×S),FairSliceAffineTo P A→
        ∃ y,(∑ m : Fin M,∫ x in X m,min 1 (ν x*Real.log ((m.val+2:ℕ):ℝ)) ∂μ)/16 ≤
          overlapDistance (T (P y)) (A (P y)) := by
  classical
  let I := (m : Fin M) × Fin (m.val+2)
  let C' : I→Set S := fun j=>C j.1 j.2
  let γ' : I→Measure S := fun j=>γ j.1 j.2
  let X' : I→Set B := fun j=>X j.1
  let m' : Fin M→ℕ := fun m=>m.val+2
  let U := ⋃ m,X m
  have hU : MeasurableSet U := MeasurableSet.iUnion hX
  have hSub' (i : I) : C' i⊆p ⁻¹' U := fun _ hx=>mem_iUnion.mpr ⟨i.1,hSub i.1 i.2 hx⟩
  have hD' : Pairwise (Disjoint on C') := by
    intro i j hij
    by_cases h : i.1=j.1
    · rcases i with ⟨m,i⟩
      rcases j with ⟨n,j⟩
      change m=n at h
      subst n
      have hne : i≠j := fun he=>hij (by rw [he])
      exact hDisj m hne
    · exact disjoint_left.mpr (fun _ hx hy=>disjoint_left.mp (hXd h)
        (hSub i.1 i.2 hx) (hSub j.1 j.2 hy))
  letI (i : I) : IsFiniteMeasure (γ' i) := (hR i.1 i.2).finite hp
  let κ := Measure.sum γ'
  letI : IsFiniteMeasure κ := by dsimp [κ]; rw [Measure.sum_fintype]; infer_instance
  have hκ (i : I) : κ.restrict (C' i)=γ' i := by
    change (Measure.sum γ').restrict (C' i)=γ' i
    rw [Measure.restrict_sum _ (hC i.1 i.2)]
    ext W hW
    rw [Measure.sum_apply _ hW,tsum_eq_single i]
    · congr 1
      exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hR i.1 i.2).2)
    · intro j h
      have hN : γ' j (C' i)=0 := measure_mono_null
        (fun _ hx hy=>disjoint_left.mp (hD' (Ne.symm h)) hx hy) (hR j.1 j.2).2
      rw [Measure.restrict_eq_zero.mpr hN]
      rfl
  let H := fairFiniteRankTags hp ν hν hD
  let T := fairCarrierEncoder H κ
  have hRec (v : Measure S) [IsFiniteMeasure v] : (T v).map Prod.snd=v :=
    fairCarrierEncoder_recover H κ v
  have hPres (v : Measure S) [IsFiniteMeasure v] (hv : v.map p=μ) : IsProbabilityMeasure (T v) := by
    refine ⟨?_⟩
    have hA := congrArg (fun a : Measure S=>a univ) (hRec v)
    have hB := congrArg (fun a : Measure B=>a univ) hv
    have hC := hA.trans (by
      simpa only [Measure.map_apply hp MeasurableSet.univ,preimage_univ,measure_univ] using hB)
    simpa only [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ] using hC
  refine ⟨T,fun y=>hPres (P y) (hP y),?_,?_,?_,?_,?_⟩
  · intro y
    rw [←Measure.map_map hp measurable_snd,hRec,hP]
  · intro y W hW
    exact fairCarrierEncoder_restrict H κ (P y) (hp hW)
  · intro y z
    exact fairCarrierEncoder_isometry H κ (P y) (P z)
  · intro y z t
    exact odds_finite_rank_tags_gain_linear hp μ ν hν hD κ (P y) (P z) (hP y) t
  · intro A hA
    obtain ⟨r,hRp,hRG,hRe⟩ := fairFiniteHead_realize hp hP X hX hXd
      (Classical.choice ‹Nonempty Y›) C γ hC hSub hDisj hR
    letI (i : ℕ) : IsFiniteMeasure (r i) := measure_solidHull_finite hp (hRp i).le
    let N := (M+1).factorial
    let F := Finset.range N
    have hN : 0<N := Nat.factorial_pos _
    have hF : F.Nonempty := Finset.card_pos.mp (by simpa [F] using hN)
    have hv (i : ℕ) : ∃ y,P y=r i := hFull _ (hRG i) (hRp i)
    have hn (m : Fin M) : m' m∣N := Nat.dvd_factorial (by dsimp [m']; omega)
      (by have hm:=m.isLt; dsimp [m']; omega)
    let a := fairUniformMixture r F
    have ha : a.map p=μ := fairUniformMixture_map hp r hRp F hF
    have haY : ∃ y,P y=a := by
      have hh : CountablyGeneratedAC P a := by
        unfold a fairUniformMixture
        apply CountablyGeneratedAC.smul
        exact CountablyGeneratedAC.finset_add F r (fun i _=>hRG i)
      exact hFull _ hh ha
    let W : Set (Bool×S) := fairTagSlab true ∩ (p ∘ Prod.snd) ⁻¹' U
    have hW : MeasurableSet W := (fairTagSlab_measurable true).inter ((hp.comp measurable_snd) hU)
    let K := fun (m : Fin M) x=>min 1 (ν x*Real.log (m' m : ℝ))
    have hK (m : Fin M) : Measurable (K m) := measurable_const.min (hν.mul measurable_const)
    have hKB (m : Fin M) (x : B) : K m x∈Icc (0:ℝ) 1 :=
      ⟨le_min zero_le_one (mul_nonneg (hD x).1 (Real.log_nonneg (by
        have h : 1≤m' m := by dsimp [m']; omega
        exact_mod_cast h))),min_le_left _ _⟩
    have hUμ : μ U=∑ m,μ (X m) := (measure_iUnion hXd hX).trans (tsum_fintype _)
    have hMpos (m : Fin M) : (0:ℝ)<m' m := by dsimp [m']; positivity
    have hMone (m : Fin M) : (1:ℝ)≤m' m := by
      have h : 1≤m' m := by dsimp [m']; omega
      exact_mod_cast h
    have hReport (v : Measure S) [IsFiniteMeasure v] (hv : v.map p=μ)
        (t : I→ℝ) (ht : ∀ i,t i∈Icc (0:ℝ) 1)
        (hvC : ∀ i,v.restrict (C' i)=ENNReal.ofReal (t i) • γ' i)
        (hUV : μ U=∑ i,ENNReal.ofReal (t i)*μ (X' i))
        (s : I→B→ℝ) (hs : ∀ i,Measurable (s i)) (hsB : ∀ i x,s i x∈Icc (0:ℝ) 1)
        (hEq : ∀ i x,x∈C' i→fairFiniteRankLogProfile ν p true x (Real.log (t i))=s i (p x)) :
        (T v W).toReal=∑ i,∫ x in X' i,t i*s i x ∂μ := by
      apply fairLogTag_finiteSheet_readout p hp μ U hU X' C' (fun i=>hC i.1 i.2) hD' hSub' γ'
        (fun i=>(hR i.1 i.2).2) (fun i=>(hR i.1 i.2).1.2)
        (fairFiniteRankLogProfile ν p) (fun _=>0) H rfl κ v hv (fun _=>1) t (fun _=>zero_lt_one) ht _
        hvC _ hUV s hs hsB true hEq
      · intro i
        simpa using hκ i
      · simp
    let tMean := fun i : I=>1/(m' i.1:ℝ)
    have htMean (i : I) : tMean i∈Icc (0:ℝ) 1 :=
      ⟨div_nonneg zero_le_one (hMpos i.1).le,(div_le_one (hMpos i.1)).mpr (hMone i.1)⟩
    have hMeanCut (i : I) : a.restrict (C' i)=ENNReal.ofReal (tMean i) • γ' i :=
      fairFiniteHead_mean_cut N (m' i.1) i.2.val (hn i.1) i.2.isLt hN r (γ' i)
        (hC i.1 i.2) (fun n=>hRe n i.1 i.2)
    have hMeanCover : μ U=∑ i : I,ENNReal.ofReal (tMean i)*μ (X' i) := by
      rw [Fintype.sum_sigma,hUμ]
      apply Finset.sum_congr rfl
      intro m _
      change μ (X m)=∑ j : Fin (m' m),ENNReal.ofReal (1/(m' m:ℝ))*μ (X m)
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc,one_div,
        ENNReal.ofReal_inv_of_pos (hMpos m),ENNReal.ofReal_natCast,
        ENNReal.mul_inv_cancel (by exact_mod_cast (hMpos m).ne') (by finiteness),one_mul]
    let sMean := fun (i : I) x=>1/2+K i.1 x/8
    have hsMean (i : I) : Measurable (sMean i) := measurable_const.add ((hK i.1).div_const _)
    have hsMeanB (i : I) (x : B) : sMean i x∈Icc (0:ℝ) 1 := by
      have hx := hKB i.1 x
      dsimp [sMean]
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hEqMean (i : I) (x : S) (_ : x∈C' i) :
        fairFiniteRankLogProfile ν p true x (Real.log (tMean i))=sMean i (p x) := by
      simpa only [fairFiniteRankLogProfile,tMean,sMean,K,one_div] using
        fairTwoTagProfile_average (hD (p x)).1 (show 0<m' i.1 by dsimp [m']; omega)
    have hMean := hReport a ha tMean htMean hMeanCut hMeanCover sMean hsMean hsMeanB hEqMean
    have hMean' : (T a W).toReal = (∑ m,(μ (X m)).toReal/2)+
        (∑ m,∫ x in X m,K m x ∂μ)/8 := by
      rw [hMean,Fintype.sum_sigma,Finset.sum_div,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      change (∑ j : Fin (m' m),∫ x in X m,(1/(m' m:ℝ))*(1/2+K m x/8) ∂μ) =
        (μ (X m)).toReal/2+(∫ x in X m,K m x ∂μ)/8
      have hKInt := threshold_real_bounded_integrable (μ.restrict (X m)) (hK m) (hKB m)
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,integral_const_mul,←mul_assoc,mul_one_div_cancel
        (hMpos m).ne',one_mul,integral_add (integrable_const _) (hKInt.div_const _),integral_div,
        integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ]
      ring_nf
      rw [integral_mul_const]
    have hVertex (n : ℕ) : (T (r n) W).toReal=∑ m,(μ (X m)).toReal/2 := by
      let t := fun i : I=>if n%m' i.1=i.2.val then (1:ℝ) else 0
      have ht (i : I) : t i∈Icc (0:ℝ) 1 := by dsimp [t]; split_ifs <;> norm_num
      have htc (i : I) : (r n).restrict (C' i)=ENNReal.ofReal (t i) • γ' i := by
        rw [hRe]
        unfold t m' γ'
        split_ifs <;> simp
      have hone (m : Fin M) (D : ℝ≥0∞) : (∑ j : Fin (m' m),
          (if n%m' m=j.val then D else 0))=D := by
        let j : Fin (m' m) := ⟨n%m' m,Nat.mod_lt _ (by dsimp [m']; omega)⟩
        rw [Finset.sum_eq_single j]
        · simp [j]
        · intro i _ hi
          have hh : n%m' m≠i.val := by intro h; exact hi (Fin.ext h.symm)
          simp [hh]
        · simp
      have hcover : μ U=∑ i : I,ENNReal.ofReal (t i)*μ (X' i) := by
        rw [Fintype.sum_sigma,hUμ]
        apply Finset.sum_congr rfl
        intro m _
        have he (j : Fin (m' m)) :
            ENNReal.ofReal (t ⟨m,j⟩)*μ (X m) = if n%m' m=j.val then μ (X m) else 0 := by
          unfold t
          split_ifs <;> simp
        change μ (X m)=∑ j : Fin (m' m),ENNReal.ofReal (t ⟨m,j⟩)*μ (X m)
        simp_rw [he]
        exact (hone m _).symm
      have hResult := hReport (r n) (hRp n) t ht htc hcover (fun _ _=>1/2)
        (fun _=>measurable_const) (fun _ _=>by norm_num)
        (fun i x _=>by
          unfold fairFiniteRankLogProfile t
          split_ifs <;> simp [Real.log_zero,Real.log_one,fairTwoTagProfile,fairTagClip])
      rw [hResult,Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro m _
      let j : Fin (m' m) := ⟨n%m' m,Nat.mod_lt _ (by dsimp [m']; omega)⟩
      rw [Finset.sum_eq_single j]
      · change (∫ x in X m,t ⟨m,j⟩*(1/2) ∂μ)=(μ (X m)).toReal/2
        have hh : t ⟨m,j⟩=1 := by simp [j,t]
        rw [hh,one_mul,integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ]
        ring
      · intro i _ hi
        change (∫ _ in X m,t ⟨m,i⟩*(1/2) ∂μ)=0
        have hh : t ⟨m,i⟩=0 := by
          unfold t
          exact ite_eq_right (fun h=>hi (Fin.ext h.symm))
        simp [hh]
      · simp
    letI (i : ℕ) : IsProbabilityMeasure (T (r i)) := hPres _ (hRp i)
    letI : IsProbabilityMeasure (T a) := hPres _ ha
    letI (i : ℕ) : IsProbabilityMeasure (A (r i)) := by
      obtain ⟨y,hy⟩ := hv i
      rw [←hy]
      exact hA.1 y
    letI : IsProbabilityMeasure (A a) := by
      obtain ⟨y,hy⟩ := haY
      rw [←hy]
      exact hA.1 y
    have hGap := fairFiniteMenu_eventGap r F hF T A W hW (hA.2 r F hF hv)
      (∑ m,(μ (X m)).toReal/2) ((∑ m,∫ x in X m,K m x ∂μ)/8)
      hMean' (fun i _=>hVertex i)
    rcases hGap with hbar|⟨i,hi,hvtx⟩
    · obtain ⟨y,hy⟩ := haY
      refine ⟨y,?_⟩
      rw [hy]
      have hh : (∑ m,∫ x in X m,K m x ∂μ)/16 = ((∑ m,∫ x in X m,K m x ∂μ)/8)/2 := by ring
      rw [hh]
      exact hbar
    · obtain ⟨y,hy⟩ := hv i
      refine ⟨y,?_⟩
      rw [hy]
      have hh : (∑ m,∫ x in X m,K m x ∂μ)/16 = ((∑ m,∫ x in X m,K m x ∂μ)/8)/2 := by ring
      rw [hh]
      exact hvtx

#print axioms fairOdds_finite_head_actual

#print axioms fairOdds_finite_head_actual
end FairOddsFiniteHeadActual
end
end InvariantsAndUniversality.MeasureGeometry

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry
open Function InvariantsAndUniversality.StatisticalExperiments
universe us ux uy uo
variable {S : Type us} {X : Type ux} {Y : Type uy} {Ω : Type uo}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Ω]
variable {P : Y→Measure S} {p : S→X} {μ : Measure X} {T : Y→Measure Ω}
variable [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)]
set_option linter.unusedSectionVars false

noncomputable def oddsDistributedPhysicalGain (P : Y→Measure S) (T : Y→Measure Ω) (t : ℝ) : ℝ :=
  ⨆ i : Y×Y, fairPriorWeightedMeet (P i.1) (P i.2) (oddsPriorClamp (Real.exp t/(1+Real.exp t)))-
    fairPriorWeightedMeet (T i.1) (T i.2) (oddsPriorClamp (Real.exp t/(1+Real.exp t)))

def OddsDistributedEligible (P : Y→Measure S) (p : S→X) (μ : Measure X)
    (mark : Option (Ω→X)) (T : Y→Measure Ω) (R : ℕ→Set X)
    (σ : Measure ℝ) (ε : ℝ) : Prop :=
  (∀ i,IsProbabilityMeasure (T i)) ∧
  (∀ i j,overlapDistance (T i) (T j)=overlapDistance (P i) (P j)) ∧
  (∫ t,oddsDistributedPhysicalGain P T t ∂σ)≤ε ∧
  match mark with
  | none => μ (R 2)ᶜ=0 ∧ ∀ i,T i univ=P i univ
  | some q => Measurable q ∧ (∀ i,(T i).map q=μ) ∧ MarkedBasePasting P T p q

def oddsDistributedScoreSet (hp : Measurable p) (P : Y→Measure S) [∀ i,IsFiniteMeasure (P i)]
    (μ : Measure X) (R : ℕ→Set X) (strict : Bool) (σ : Measure ℝ) (ε : ℝ) : Set ℝ :=
  {a | 0≤a ∧ a≤1 ∧ ∃ (O : Type us) (m : MeasurableSpace O),
    letI := m
    ∃ (mark : Option (O→X)) (T : Y→Measure O) (hT : ∀ i,IsProbabilityMeasure (T i)),
      letI (i : Y) := hT i
      OddsDistributedEligible P p μ mark T R σ ε ∧
      ∀ A,FairCoinComparison hp P strict mark T A → a≤⨆ i,overlapDistance (T i) (A (P i))}

noncomputable def oddsDistributedModulus (hp : Measurable p) (P : Y→Measure S)
    [∀ i,IsFiniteMeasure (P i)] (μ : Measure X) (R : ℕ→Set X) (strict : Bool)
    (σ : Measure ℝ) (ε : ℝ) : ℝ :=
  sSup (insert 0 (oddsDistributedScoreSet hp P μ R strict σ ε))

theorem oddsDistributedScore_bdd (hp : Measurable p) (P : Y→Measure S) [∀ i,IsFiniteMeasure (P i)]
    (μ : Measure X) (R : ℕ→Set X) (strict : Bool) (σ : Measure ℝ) (ε : ℝ) :
    BddAbove (insert 0 (oddsDistributedScoreSet hp P μ R strict σ ε)) := by
  refine ⟨1,?_⟩
  intro a ha
  rcases Set.mem_insert_iff.mp ha with h|h
  · simp [h]
  · exact h.2.1

theorem oddsPriorClamp_exp_eq (t : ℝ) :
    oddsPriorClamp (Real.exp t/(1+Real.exp t))=Real.exp t/(1+Real.exp t) :=
  oddsPriorClamp_eq ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem oddsDistributedPhysicalGain_unif_lip [Nonempty Y]
    (hP : ∀ i,(P i).real univ=1) (hT : ∀ i,(T i).real univ=1) :
    LipschitzWith 4 (fun a : ℝ=> ⨆ ij : Y×Y,
      fairPriorWeightedMeet (P ij.1) (P ij.2) (oddsPriorClamp a)-
      fairPriorWeightedMeet (T ij.1) (T ij.2) (oddsPriorClamp a)) := by
  let F (i : Y×Y) (a : ℝ) :=
    fairPriorWeightedMeet (P i.1) (P i.2) (oddsPriorClamp a)-
    fairPriorWeightedMeet (T i.1) (T i.2) (oddsPriorClamp a)
  have hF (i : Y×Y) (a : ℝ) : F i a∈Icc (-1:ℝ) 1 := by
    have h₁ := odds_fairWeightedMeet_mass_bound (P i.1) (P i.2) (oddsPriorClamp_bounds a)
    have h₂ := odds_fairWeightedMeet_mass_bound (T i.1) (T i.2) (oddsPriorClamp_bounds a)
    rw [hP] at h₁
    rw [hT] at h₂
    exact ⟨by dsimp [F]; linarith [h₁.1,h₂.2],by dsimp [F]; linarith [h₁.2,h₂.1]⟩
  have hFL (i : Y×Y) (a b : ℝ) : abs (F i a-F i b)≤4*abs (a-b) := by
    have h₁ := odds_clamped_weighted_meet_delta (P i.1) (P i.2) a b
    have h₂ := odds_clamped_weighted_meet_delta (T i.1) (T i.2) a b
    rw [measureReal_add_apply,hP,hP] at h₁
    rw [measureReal_add_apply,hT,hT] at h₂
    have H (u v w z : ℝ) : abs ((u-v)-(w-z))≤abs (u-w)+abs (v-z) := by
      rw [show (u-v)-(w-z)=(u-w)-(v-z) by ring]
      have h := abs_sub_le (u-w) 0 (v-z)
      rw [sub_zero,zero_sub,abs_neg] at h
      exact h
    exact (H _ _ _ _).trans (by linarith)
  have hB (t : ℝ) : BddAbove (range fun i=>F i t) := ⟨1,fun _ ⟨i,hi⟩=>hi ▸ (hF i t).2⟩
  have hSides (a b : ℝ) : (⨆ i,F i a)≤(⨆ i,F i b)+4*abs (a-b) := by
    apply ciSup_le
    intro i
    have h := (abs_le.mp (hFL i a b)).2
    linarith [le_ciSup (hB b) i]
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_ofNat]
  have h := hSides b a
  rw [abs_sub_comm b a] at h
  exact abs_le.mpr ⟨by linarith,by linarith [hSides a b]⟩

theorem oddsDistributedPhysicalGain_integrable [Nonempty Y]
    (σ : Measure ℝ) [IsFiniteMeasure σ] (hP : ∀ i,(P i).real univ=1)
    (hT : ∀ i,(T i).real univ=1) :
    Integrable (oddsDistributedPhysicalGain P T) σ := by
  let g (t : ℝ) := Real.exp t/(1+Real.exp t)
  have hm : Measurable g := Real.measurable_exp.div (measurable_const.add Real.measurable_exp)
  have hMeas : Measurable (oddsDistributedPhysicalGain P T) :=
    (oddsDistributedPhysicalGain_unif_lip (P:=P) (T:=T) hP hT).continuous.measurable.comp hm
  apply Integrable.of_bound hMeas.aestronglyMeasurable 1
  apply ae_of_all
  intro t
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  let F (i : Y×Y) :=
    fairPriorWeightedMeet (P i.1) (P i.2) (oddsPriorClamp (g t))-
      fairPriorWeightedMeet (T i.1) (T i.2) (oddsPriorClamp (g t))
  have hF (i : Y×Y) : F i∈Icc (-1:ℝ) 1 := by
    have h₁ := odds_fairWeightedMeet_mass_bound (P i.1) (P i.2) (oddsPriorClamp_bounds (g t))
    have h₂ := odds_fairWeightedMeet_mass_bound (T i.1) (T i.2) (oddsPriorClamp_bounds (g t))
    rw [hP] at h₁
    rw [hT] at h₂
    exact ⟨by dsimp [F]; linarith [h₁.1,h₂.2],by dsimp [F]; linarith [h₁.2,h₂.1]⟩
  have hB : BddAbove (range F) := ⟨1,fun _ ⟨i,hi⟩=>hi ▸ (hF i).2⟩
  change -(1:ℝ)≤(⨆ i,F i) ∧ (⨆ i,F i)≤1
  exact ⟨(hF (Classical.choice (inferInstance : Nonempty (Y×Y)))).1.trans (le_ciSup hB _),
    ciSup_le fun i=>(hF i).2⟩

theorem oddsDistributed_of_uniform_prior [Nonempty Y] (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (hP : ∀ i,(P i).real univ=1) (hT : ∀ i,(T i).real univ=1)
    {ε : ℝ} (h : ∀ i j t,t∈Icc (0:ℝ) 1→
      fairPriorWeightedMeet (P i) (P j) t-fairPriorWeightedMeet (T i) (T j) t≤ε) :
    (∫ t,oddsDistributedPhysicalGain P T t ∂σ)≤ε := by
  have hA : ∀ t,oddsDistributedPhysicalGain P T t≤ε := fun t=>ciSup_le fun ij=>
    h ij.1 ij.2 _ (oddsPriorClamp_bounds _)
  have hh := integral_mono (oddsDistributedPhysicalGain_integrable σ hP hT)
    (integrable_const ε) hA
  simpa using hh

#print axioms oddsDistributedPhysicalGain_integrable
#print axioms oddsDistributed_of_uniform_prior
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
universe us ux uy uo
variable {S : Type us} {X : Type ux} {Y : Type uy} {Ω : Type us}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Ω]
variable {P : Y→Measure S} {p : S→X} {μ : Measure X} {T : Y→Measure Ω}
variable [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)] [Nonempty Y]

theorem odds_positiveDecoder_weighted_mono (D : PositiveBandArrow T P)
    (hMon : ∀ (u : Measure Ω) [IsFiniteMeasure u],CountablyGeneratedAC T u→D.map u univ=u univ)
    (hD : ∀ i,D.map (T i)=P i) (i j : Y) (t : ℝ) :
    fairPriorWeightedMeet (T i) (T j) t≤fairPriorWeightedMeet (P i) (P j) t := by
  have h := fairPriorWeightedMeet_positiveArrow_mono (a:=T i) (b:=T j) D hMon
    (CountablyGeneratedAC.generator T i) (CountablyGeneratedAC.generator T j) t
  simpa only [hD] using h

theorem odds_admissible_of_fair_small (hp : Measurable p) [IsProbabilityMeasure μ]
    (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set X} (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (mark : Option (Ω→X)) (σ : Measure ℝ) [IsProbabilityMeasure σ]
    {ε : ℝ} (hε : 0≤ε)
    (hE : FairCoinAdmissible (P:=P) (p:=p) (μ:=μ) mark T R (ε^2/16)) :
    OddsDistributedEligible P p μ mark T R σ ε := by
  obtain ⟨hProb,hIso,hGain,hExtra⟩ := hE
  have hMon : ∀ i j t,fairPriorWeightedMeet (T i) (T j) t≤fairPriorWeightedMeet (P i) (P j) t := by
    cases mark with
    | none =>
      obtain ⟨h₂,hM⟩ := hExtra
      obtain ⟨D,_,_,hD,_,_,_,_,_,_⟩ :=
        metricDecodingUnmarked.{us,us,ux,uy,uy,uy} P T hp μ hP hFull hLevel h₂ hM hIso
      exact odds_positiveDecoder_weighted_mono D hD.imageMass hD.recover
    | some q =>
      obtain ⟨hq,hM,hPaste⟩ := hExtra
      obtain ⟨D,_,_,_,hD,_,_,_,_,_,_,_,_⟩ :=
        metricDecodingMarked.{us,us,ux,uy,uy,uy} P T hp hq μ hP hM hFull hPaste hIso
      have hDM (ν : Measure Ω) [IsFiniteMeasure ν] (hν : CountablyGeneratedAC T ν) :
          D.toArrow.map ν univ=ν univ := by
        exact hD.mass hp hq ν hν
      exact odds_positiveDecoder_weighted_mono D.toArrow hDM hD.row
  have hOne (i : Y) : (P i).real univ=1 := by
    have h := congrArg (fun η : Measure X=>η univ) (hP i)
    simp only [Measure.map_apply hp MeasurableSet.univ,preimage_univ,measure_univ] at h
    simp [measureReal_def,h]
  have hTO (i : Y) : (T i).real univ=1 := by letI := hProb i; simp [measureReal_def]
  refine ⟨hProb,hIso,?_,hExtra⟩
  apply oddsDistributed_of_uniform_prior σ hOne hTO
  intro i j t ht
  have h := odds_weighted_prior_from_local_Brier (P i) (P j) (T i) (T j)
    zero_lt_one hε (hOne i) (hOne j) (hTO i) (hTO j) (fun t _=>hMon i j t) (by simpa using hGain i j)
  simpa using h t ht

theorem odds_distributed_dominates_small_brier (hp : Measurable p) [IsProbabilityMeasure μ]
    (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set X} (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (strict : Bool) (σ : Measure ℝ) [IsProbabilityMeasure σ] {ε : ℝ} (hε : 0≤ε) :
    fairCoinSquareModulus hp P μ R strict (ε^2/16)≤oddsDistributedModulus hp P μ R strict σ ε := by
  unfold fairCoinSquareModulus oddsDistributedModulus
  apply csSup_le_csSup (oddsDistributedScore_bdd hp P μ R strict σ ε) ⟨0,mem_insert _ _⟩
  intro a h
  rcases Set.mem_insert_iff.mp h with rfl|h
  · exact mem_insert _ _
  obtain ⟨h₀,h₁,O,m,mark,T₀,hT,hAd,hE⟩ := h
  letI := m
  letI (i : Y) := hT i
  exact mem_insert_of_mem _ ⟨h₀,h₁,O,m,mark,T₀,hT,
    odds_admissible_of_fair_small hp hP hFull hLevel mark σ hε hAd,hE⟩

theorem odds_distributed_infinite_rank_lower (hp : Measurable p) [IsProbabilityMeasure μ]
    (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set X} (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (strict : Bool) (σ : Measure ℝ) [IsProbabilityMeasure σ] {ε : ℝ} (hε : 0<ε) :
    (μ (⋂ n,R n)).toReal≤oddsDistributedModulus hp P μ R strict σ ε :=
  (fairCoinSquareModulus_infinite_lower hp hP hFull hLevel strict (by positivity : 0<ε^2/16)).trans
    (odds_distributed_dominates_small_brier hp hP hFull hLevel strict σ hε.le)

#print axioms odds_distributed_infinite_rank_lower
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments
open Function
open scoped BigOperators
universe us ux uy
variable {S : Type us} {X : Type ux} {Y : Type uy} {O : Type us}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace O]
variable {P : Y→Measure S} {p : S→X} {μ : Measure X} {R : ℕ→Set X}
variable [∀ i,IsFiniteMeasure (P i)] [Nonempty Y]
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

theorem oddsDistributedModulus_nonneg (hp : Measurable p) (strict : Bool) (σ : Measure ℝ) (ε : ℝ) :
    0≤oddsDistributedModulus hp P μ R strict σ ε :=
  le_csSup (oddsDistributedScore_bdd hp P μ R strict σ ε) (mem_insert _ _)

theorem oddsDistributedScore_of_marked_actual (hp : Measurable p) [IsProbabilityMeasure μ]
    {q : O→X} (hq : Measurable q) (R : ℕ→Set X) (strict : Bool) (σ : Measure ℝ) (ε a : ℝ)
    (T : Measure S→Measure O)
    (hProb : ∀ i,IsProbabilityMeasure (T (P i)))
    (hM : ∀ i,(T (P i)).map q=μ)
    (hCuts : ∀ i {C : Set X},MeasurableSet C→
      T ((P i).restrict (p ⁻¹' C))=(T (P i)).restrict (q ⁻¹' C))
    (hIso : ∀ i j,overlapDistance (T (P i)) (T (P j))=overlapDistance (P i) (P j))
    (hGain : letI (i : Y) := hProb i
      (∫ t,oddsDistributedPhysicalGain P (T ∘ P) t ∂σ)≤ε)
    (hErr : letI (i : Y) := hProb i
      ∀ A : Measure S→Measure O,FairProbabilityAffine P A→
        a≤⨆ i,overlapDistance (T (P i)) (A (P i))) :
    a≤oddsDistributedModulus hp P μ R strict σ ε := by
  by_cases hs : 0≤a
  · let j : Y := Classical.choice ‹Nonempty Y›
    letI (i : Y) := hProb i
    have hh := hErr (fun _=>T (P j)) (fairConstantProbabilityAffine (P:=P) (T (P j)))
    have hOne : a≤1 := hh.trans (ciSup_le (fun i=>
      (overlapDistance_le_mass _ _).trans_eq (by rw [measure_univ,ENNReal.toReal_one])))
    refine le_csSup (oddsDistributedScore_bdd hp P μ R strict σ ε) (mem_insert_of_mem _ ?_)
    refine ⟨hs,hOne,O,inferInstance,some q,T ∘ P,hProb,?_,?_⟩
    · exact ⟨hProb,hIso,hGain,hq,hM,fairCoinMarked_pasting_from_cuts hp hq T hCuts⟩
    · exact fun A hA=>hErr A hA.1
  · exact (le_of_not_ge hs).trans (oddsDistributedModulus_nonneg hp strict σ ε)

theorem oddsDistributed_ae_pairwise_budget (hp : Measurable p) [IsProbabilityMeasure μ]
    (hP : ∀ i,(P i).map p=μ)
    (T : Y→Measure O) [∀ i,IsProbabilityMeasure (T i)] (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (K : ℝ→ℝ) (hK : Integrable K σ) {ε : ℝ} (hε : (∫ t,K t ∂σ)≤ε)
    (hq : ∀ᵐ t ∂σ,∀ i j,let α := Real.exp t/(1+Real.exp t)
      fairPriorWeightedMeet (P i) (P j) α-fairPriorWeightedMeet (T i) (T j) α≤K t) :
    (∫ t,oddsDistributedPhysicalGain P T t ∂σ)≤ε := by
  have hOne (i : Y) : (P i).real univ=1 := by
    have h := congrArg (fun η : Measure X=>η univ) (hP i)
    simp only [Measure.map_apply hp MeasurableSet.univ,preimage_univ,measure_univ] at h
    simp [measureReal_def,h]
  apply le_trans (integral_mono_ae (oddsDistributedPhysicalGain_integrable σ hOne
    (fun _=>by simp [measureReal_def])) hK ?_) hε
  filter_upwards [hq] with t ht
  unfold oddsDistributedPhysicalGain
  rw [oddsPriorClamp_exp_eq]
  exact ciSup_le fun ij=>ht ij.1 ij.2

#print axioms oddsDistributedScore_of_marked_actual
#print axioms oddsDistributed_ae_pairwise_budget
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments
open Function
open scoped BigOperators
noncomputable section
universe us ub uy
variable {S : Type us} {X : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace X]
variable {P : Y→Measure S} {p : S→X} {μ : Measure X} [IsProbabilityMeasure μ]
variable [∀ i,IsFiniteMeasure (P i)] [Nonempty Y]
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

def oddsDistributedAllocationSet (μ : Measure X) (R : ℕ→Set X) (ε : ℝ) : Set ℝ :=
  {a | ∃ d : X→ℝ,Measurable d ∧ (∀ x,d x∈Icc (0:ℝ) 1) ∧
    (∫ x in fairFiniteRankPart R,d x ∂μ)≤ε ∧
    a=(∫ x in fairFiniteRankPart R,min 1 (fairFiniteRankLogTwo R x*d x) ∂μ)}

theorem odds_distributed_realized_linear_allocation (hp : Measurable p)
    (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set X} (hR : Antitone R) (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B : ℝ} (hB : 0≤B)
    (hσ : σ (Icc (0:ℝ) B)ᶜ=0) (strict : Bool) {ε : ℝ} (hε : 0≤ε)
    (d : X→ℝ) (hd : Measurable d) (hd01 : ∀ x,d x∈Icc (0:ℝ) 1)
    (hBudget : (∫ x in fairFiniteRankPart R,d x ∂μ)≤ε) :
    (Real.log 2)/(16*(1+B))*(∫ x in fairFiniteRankPart R,min 1 (fairFiniteRankLogTwo R x*d x) ∂μ)≤
      oddsDistributedModulus hp P μ R strict σ ε := by
  classical
  letI : MeasurableSpace Bool := ⊤
  letI : MeasurableSingletonClass Bool := ⟨fun _=>trivial⟩
  let V := fairFiniteRankPart R
  let L := fairFiniteRankLogTwo R
  let C₀ := Real.log 2/16
  let A := oddsDistributedModulus hp P μ R strict σ ε
  let k := (1+B)⁻¹
  have hk : 0<k := inv_pos.mpr (by positivity)
  have hk1 : k≤1 := (inv_le_one₀ (show 0<1+B by positivity)).mpr (by linarith)
  have hBk : (B/4)*k≤1 := by
    unfold k
    rw [←div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hV : MeasurableSet V := MeasurableSet.iUnion (fun n=>(hLevel _).1.diff (hLevel _).1)
  have hLm : Measurable L := Measurable.tsum (fun i=>measurable_const.indicator ((hLevel (i+2)).1.diff (hLevel (i+3)).1))
  have hL0 (x : X) : 0≤L x := by
    apply tsum_nonneg; intro n
    apply indicator_nonneg
    intro y hy
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤n+2 by omega)))
      (Real.log_nonneg (by norm_num))
  let ν := V.indicator (fun x=>k*d x)
  have hν : Measurable ν := (measurable_const.mul hd).indicator hV
  have hν01 (x : X) : ν x∈Icc (0:ℝ) 1 := by
    by_cases hx : x∈V
    · rw [show ν x=k*d x from indicator_of_mem hx _]
      exact ⟨mul_nonneg hk.le (hd01 _).1,(mul_le_of_le_one_right hk.le (hd01 _).2).trans hk1⟩
    · rw [show ν x=0 from indicator_of_notMem hx _]
      exact ⟨le_rfl,zero_le_one⟩
  have hνInt : (∫ x,ν x ∂μ)≤k*ε := by
    rw [integral_indicator hV,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hBudget hk.le
  have hComp : k*(∫ x in V,min 1 (L x*d x) ∂μ)≤∫ x in V,min 1 (L x*ν x) ∂μ := by
    rw [←integral_const_mul]
    have hI (f : X→ℝ) (hf : Measurable f) (hf0 : ∀ x,0≤f x) :
        IntegrableOn (fun x=>min 1 (L x*f x)) V μ :=
      threshold_real_bounded_integrable _ (measurable_const.min (hLm.mul hf)) fun x=>
        ⟨le_min zero_le_one (mul_nonneg (hL0 x) (hf0 x)),min_le_left _ _⟩
    apply setIntegral_mono_on ((hI d hd (fun x=>(hd01 x).1)).const_mul k)
      (hI ν hν fun x=>(hν01 x).1) hV
    intro x hx
    change k*min 1 (L x*d x)≤min 1 (L x*ν x)
    rw [show ν x=k*d x from indicator_of_mem hx _]
    refine le_min ?_ ?_
    · exact (mul_le_of_le_one_right hk.le (min_le_left _ _)).trans hk1
    · calc
        _≤k*(L x*d x) := mul_le_mul_of_nonneg_left (min_le_right _ _) hk.le
        _=_ := by ring
  have hCore : ∀ δ>0,C₀*(∫ x in V,min 1 (L x*ν x) ∂μ)-δ≤A := by
    intro δ hδ
    obtain ⟨M,hM⟩ := fairAllocationLower_cutoff (μ:=μ) hR (fun n=>(hLevel n).1) ν hν hν01
      (show 0<16*δ by positivity)
    obtain ⟨C,γ,hC,hSub,hDij,hSupp⟩ := z.fairFiniteRankRows hp (fun n=>(hLevel n).1) hR M
    let Z (m : Fin M) := fairFiniteRankStratum R m.val
    have hZ (m : Fin M) : MeasurableSet (Z m) := (hLevel _).1.diff (hLevel _).1
    have hDis : Pairwise (Disjoint on Z) :=
      (fairFiniteRankStratum_disjoint hR).comp_of_injective Fin.val_injective
    obtain ⟨T,hTm,hTp,hTc,hTi,hTg,hTA⟩ :=
      fairOdds_finite_head_actual hp hP hFull M Z hZ hDis C γ hC hSub hDij hSupp ν hν hν01
    letI (i : Y) : IsProbabilityMeasure ((T ∘ P) i) := hTm i
    have hGain : (∫ t,oddsDistributedPhysicalGain P (T ∘ P) t ∂σ)≤ε := by
      apply oddsDistributed_ae_pairwise_budget hp hP (T ∘ P) σ (fun _=>ε) (integrable_const _)
        (by simp)
      filter_upwards [ae_iff.mpr hσ] with t ht i j
      have ht' : t∈Icc (0:ℝ) B := by simpa only [mem_compl_iff,not_not] using ht
      refine (hTg i j t).trans ?_
      rw [abs_of_nonneg ht'.1]
      calc
        _≤(t/4)*(k*ε) := mul_le_mul_of_nonneg_left hνInt (div_nonneg ht'.1 (by norm_num))
        _≤(B/4)*(k*ε) := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht'.2 (by norm_num))
          (mul_nonneg hk.le hε)
        _=(B/4*k)*ε := by ring
        _≤ε := mul_le_of_le_one_left hε hBk
    apply oddsDistributedScore_of_marked_actual hp (hp.comp measurable_snd) R strict σ ε _
      T hTm hTp hTc hTi hGain
    intro J hJ
    obtain ⟨i,hi⟩ := hTA J hJ.equalAverages
    have hLo : C₀*(∫ x in V,min 1 (L x*ν x) ∂μ)-δ≤overlapDistance (T (P i)) (J (P i)) := by
      dsimp [C₀,V,L]
      linarith
    exact hLo.trans (le_ciSup (fair_outcome_errors_bdd (T ∘ P) hTm J) i)
  have hh : C₀*(∫ x in V,min 1 (L x*ν x) ∂μ)≤A := by
    by_contra! hh
    have hδ : 0<(C₀*(∫ x in V,min 1 (L x*ν x) ∂μ)-A)/2 := by linarith
    linarith [hCore _ hδ]
  have hC : 0≤C₀ := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hComp hC).trans hh)
  dsimp [C₀,k,V,L]
  field_simp [show 1+B≠0 by positivity]

theorem odds_distributed_rank_allocation_lower (hp : Measurable p)
    (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set X} (hR : Antitone R) (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B : ℝ} (hB : 0≤B)
    (hσ : σ (Icc (0:ℝ) B)ᶜ=0) (strict : Bool) {ε : ℝ} (hε : 0≤ε) :
    (Real.log 2)/(16*(1+B))*sSup (oddsDistributedAllocationSet μ R ε)≤
      oddsDistributedModulus hp P μ R strict σ ε := by
  let c := (Real.log 2)/(16*(1+B))
  have hc : 0<c := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have hNE : (oddsDistributedAllocationSet μ R ε).Nonempty := by
    refine ⟨0,fun _=>0,measurable_const,(fun _=>⟨le_rfl,zero_le_one⟩),?_,?_⟩
    · simpa using hε
    · simp
  change c*sSup (oddsDistributedAllocationSet μ R ε)≤_
  rw [mul_comm]
  apply (le_div_iff₀ hc).mp
  apply csSup_le hNE
  rintro a ⟨d,hd,hD,hI,rfl⟩
  rw [le_div_iff₀ hc,mul_comm]
  exact odds_distributed_realized_linear_allocation hp hP hFull hR hLevel z σ hB hσ strict hε d hd hD hI

#print axioms odds_distributed_rank_allocation_lower
end
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments
open InvariantsUniversality.MeasureGeometry.OddsSubgroups
open Function
open scoped BigOperators
noncomputable section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
universe us ub uy
variable {S : Type us} {X : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace X]
variable {P : Y→Measure S} {p : S→X} {μ : Measure X} [IsProbabilityMeasure μ]
variable [∀ i,IsFiniteMeasure (P i)] [Nonempty Y]

theorem odds_two_rows_on_finite_rank (hp : Measurable p)
    {R : ℕ→Set X} (hR : Antitone R) (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1))) :
    ∃ C : Bool→Set S, ∃ u : Bool→Measure S,
      (∀ j,MeasurableSet (C j)) ∧ (∀ j,C j⊆p ⁻¹' (fairFiniteRankPart R)) ∧
      Disjoint (C true) (C false) ∧
      ∀ j,SupportedBaseRow P p μ (fairFiniteRankPart R) (C j) (u j) := by
  let V := fairFiniteRankPart R
  let w (b : Bool) : ℕ := if b then 0 else 1
  let C (b : Bool) := z.carrier (w b)∩p ⁻¹' V
  let u (b : Bool) := (z.row (w b)).restrict (p ⁻¹' V)
  have hV : MeasurableSet V := MeasurableSet.iUnion (fun n=>(hLevel _).1.diff (hLevel _).1)
  have hV2 : V⊆R 2 := by
    intro x hx
    obtain ⟨m,hm⟩ := mem_iUnion.mp hx
    exact hR (by omega : 2≤m+2) hm.1
  have hVL : V⊆⋃ n,R n \ R (n+1) := by
    intro x hx
    obtain ⟨m,hm⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨m+2,hm⟩
  refine ⟨C,u,fun b=>(z.measurableCarrier _).inter (hp hV),fun _=>inter_subset_right,
    (z.disjoint (show w true≠w false by decide)).mono inter_subset_left inter_subset_left,?_⟩
  intro b
  have hSub : V⊆(⋃ n,R n \ R (n+1)) ∩ R (w b+1) := by
    refine subset_inter hVL (hV2.trans (hR ?_))
    cases b <;> decide
  refine ⟨⟨(z.generated (w b)).mono Measure.restrict_le_self,?_⟩,?_⟩
  · dsimp [u]
    rw [←Measure.restrict_map hp hV,z.marginal,Measure.restrict_restrict hV,inter_eq_left.mpr hSub]
  · dsimp [u,C]
    rw [Measure.restrict_apply ((z.measurableCarrier _).inter (hp hV)).compl]
    apply measure_mono_null _ (z.supported (w b))
    intro x hx
    exact fun h=>hx.1 ⟨h,hx.2⟩

theorem odds_rank_pair_completion (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    {V : Set X} (hV : MeasurableSet V) (C : Bool→Set S) (u : Bool→Measure S)
    (hC : ∀ j,MeasurableSet (C j)) (hSub : ∀ j,C j⊆p ⁻¹' V)
    (hDisj : Disjoint (C true) (C false)) (hu : ∀ j,SupportedBaseRow P p μ V (C j) (u j)) :
    ∃ i j, (P i).restrict (C true)=u true ∧ (P j).restrict (C true)=0 := by
  classical
  let y₀ : Y := Classical.choice ‹Nonempty Y›
  let b := (P y₀).restrict (p ⁻¹' Vᶜ)
  let r (j : Bool) := u j+b
  have hb : b.map p=μ.restrict Vᶜ := by rw [←Measure.restrict_map hp hV.compl,hP]
  have hr (j : Bool) : (r j).map p=μ := by
    change (u j+b).map p=μ
    rw [Measure.map_add _ _ hp,(hu j).1.2,hb,Measure.restrict_add_restrict_compl hV]
  have hg (j : Bool) : CountablyGeneratedAC P (r j) :=
    (hu j).1.1.add ((CountablyGeneratedAC.generator P y₀).mono Measure.restrict_le_self)
  letI (j : Bool) : IsFiniteMeasure (r j) := measure_solidHull_finite hp (hr j).le
  obtain ⟨i,hi⟩ := hFull (r true) (hg _) (hr _)
  obtain ⟨j,hj⟩ := hFull (r false) (hg _) (hr _)
  have hZ : b.restrict (C true)=0 := by
    change ((P y₀).restrict (p ⁻¹' Vᶜ)).restrict (C true)=0
    rw [Measure.restrict_restrict (hC _)]
    have hd : Disjoint (C true) (p ⁻¹' Vᶜ) :=
      Set.disjoint_left.mpr (fun _ hx h=>h (hSub _ hx))
    rw [hd.inter_eq,Measure.restrict_empty]
  refine ⟨i,j,?_ ,?_⟩
  · rw [hi,show r true=u true+b from rfl,Measure.restrict_add,hZ,add_zero]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hu true).2)
  · rw [hj,show r false=u false+b from rfl,Measure.restrict_add,hZ,add_zero]
    exact Measure.restrict_eq_zero.mpr (measure_mono_null (disjoint_left.mp hDisj) (hu false).2)

theorem odds_affine_two_state_event_lower {O : Type us} [MeasurableSpace O]
    (T : Measure S→Measure O) (hT : ∀ i,IsProbabilityMeasure (T (P i)))
    (J : Measure S→Measure O) (hJ : FairProbabilityAffine P J)
    (i j k : Y) (c : ℝ) (hc : c∈Icc (0:ℝ) 1)
    (hk : P k=c.toNNReal • P i+(1-c).toNNReal • P j)
    (E : Set O) (hE : MeasurableSet E) :
    ((T (P k)).real E-(c*(T (P i)).real E+(1-c)*(T (P j)).real E))/2≤
      ⨆ l,overlapDistance (T (P l)) (J (P l)) := by
  letI (l : Y) := hT l
  letI (l : Y) := hJ.1 l
  let A := ⨆ l,overlapDistance (T (P l)) (J (P l))
  have hA (l : Y) : abs ((T (P l)).real E-(J (P l)).real E)≤A :=
    (overlapDistance_abs_real_event (T (P l)) (J (P l)) hE).trans
      (le_ciSup (fair_outcome_errors_bdd (T ∘ P) hT J) l)
  let r (n : ℕ) := if n=0 then i else j
  let v (n : ℕ) := if n=0 then c.toNNReal else (1-c).toNNReal
  have hV : ∑ n∈({0,1}:Finset ℕ),v n=1 := by
    apply Subtype.ext
    simp [v,Real.coe_toNNReal _ hc.1,Real.coe_toNNReal _ (sub_nonneg.mpr hc.2)]
  have hEq := hJ.2 ({0,1}:Finset ℕ) r v hV
  norm_num [r,v] at hEq
  have hJk : (J (P k)).real E=c*(J (P i)).real E+(1-c)*(J (P j)).real E := by
    rw [hk,hEq,measureReal_add_apply,finite_real_scalar,finite_real_scalar,
      Real.coe_toNNReal _ hc.1,Real.coe_toNNReal _ (sub_nonneg.mpr hc.2)]
  have a₀ := (abs_le.mp (hA i)).1
  have a₁ := (abs_le.mp (hA j)).1
  have a₂ := (abs_le.mp (hA k)).2
  rw [hJk] at a₂
  linarith [mul_le_mul_of_nonneg_left a₀ hc.1,mul_le_mul_of_nonneg_left a₁ (sub_nonneg.mpr hc.2)]

#print axioms odds_two_rows_on_finite_rank
#print axioms odds_rank_pair_completion
#print axioms odds_affine_two_state_event_lower
end
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments
open InvariantsUniversality.MeasureGeometry.OddsSubgroups Function
open scoped BigOperators
noncomputable section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
universe us ub uy
variable {S : Type us} {X : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace X]
variable {P : Y→Measure S} {p : S→X} {μ : Measure X} [IsProbabilityMeasure μ]
variable [∀ i,IsFiniteMeasure (P i)] [Nonempty Y]
variable [MeasurableSpace Bool] [MeasurableSingletonClass Bool]

theorem odds_distributed_tag_event_readout {B : ℝ} (hB : 0≤B) (f : ℝ→ℝ)
    (hf : ∀ x,f x∈Icc (0:ℝ) B) (hL : LipschitzWith 1 f)
    (κ a b : Measure S) [IsFiniteMeasure κ] [IsFiniteMeasure a] [IsFiniteMeasure b]
    (C : Set S) (hC : MeasurableSet C) (hκ : κ.restrict C=b)
    (r : ℝ) (hr : 0≤r) (ha : a.restrict C=ENNReal.ofReal r • b) :
    let H := oddsDistributedTags (S:=S) hB f hf hL
    (fairCarrierEncoder H κ a).real (fairTagSlab true∩Prod.snd ⁻¹' C)=
      r*oddsTagProfile B f true (Real.log r)*b.real univ := by
  let H := oddsDistributedTags (S:=S) hB f hf hL
  let q (j : Bool) (_ : S) := oddsTagProfile B f j
  let E := fairTagSlab (S:=S) true∩Prod.snd ⁻¹' C
  change (fairCarrierEncoder H κ a).real E=_
  rw [measureReal_def,fairCarrierEncoder,show E=fairTagSlab true∩Prod.snd ⁻¹' C from rfl,
    fairTaggedLaw_readout_event _ true hC,←Measure.restrict_apply_univ]
  rcases hr.eq_or_lt with h|h
  · have h0 : a.restrict C=0 := by rw [ha,←h,ENNReal.ofReal_zero,zero_smul]
    rw [←fairCarrierTag_restrict H κ a true hC,h0,fairPhysicalCarrierTag_zero]
    simp [←h]
  · have hq0 : 0≤oddsTagProfile B f true (Real.log r) :=
      (oddsTagAmplitude_pos hB).le.trans (oddsTagProfile_floor hB hf _ _)
    have H' := fairLogTag_calibrated_row_piece q (fun _=>0) H rfl κ a b hC 1 r zero_lt_one h
      (by simpa using hκ) ha (fun _ _=>by simp) true _ hq0 (fun _ _=>rfl)
    rw [H',Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hr hq0)]
    rfl

theorem odds_distributed_translation_witness (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set X} (hR : Antitone R) (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B w ε : ℝ}
    (hw : w∈Icc (0:ℝ) B) (strict : Bool)
    (f : ℝ→ℝ) (hf : ∀ x,f x∈Icc (0:ℝ) B) (hLip : LipschitzWith 1 f) (hf0 : f 0=0)
    (K : ℝ→ℝ) (hK : Integrable K σ) (hK0 : ∀ t,0≤K t)
    (hShift : ∀ r t,abs (f (r+t)-f r)≤K t)
    (hBudget : (μ.real (fairFiniteRankPart R))*(∫ t,K t ∂σ)≤ε) :
    (oddsTagAmplitude B*Real.exp (-B)/2)*(μ.real (fairFiniteRankPart R))*f w≤
      oddsDistributedModulus hp P μ R strict σ ε := by
  classical
  let V := fairFiniteRankPart R
  let s := μ.real V
  have hB : 0≤B := hw.1.trans hw.2
  let H := oddsDistributedTags (S:=S) hB f hf hLip
  obtain ⟨C,u,hC,hSub,hDisj,hU⟩ := odds_two_rows_on_finite_rank hp hR hLevel z
  have hV : MeasurableSet V := MeasurableSet.iUnion (fun n=>(hLevel _).1.diff (hLevel _).1)
  letI (j : Bool) : IsFiniteMeasure (u j) := (hU j).finite hp
  obtain ⟨i,j,hi,hj⟩ := odds_rank_pair_completion hp hP hFull hV C u hC hSub hDisj hU
  let κ := u true+u false
  let T := fairCarrierEncoder H κ
  have hκV : κ (p ⁻¹' V)ᶜ=0 := by
    rw [Measure.add_apply]
    exact add_eq_zero.mpr ⟨measure_mono_null (compl_subset_compl.mpr (hSub true)) (hU true).2,
      measure_mono_null (compl_subset_compl.mpr (hSub false)) (hU false).2⟩
  have hκC : κ.restrict (C true)=u true := by
    have h₀ : (u true).restrict (C true)=u true :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hU true).2)
    have h₁ : (u false).restrict (C true)=0 :=
      Measure.restrict_eq_zero.mpr (measure_mono_null (disjoint_left.mp hDisj) (hU false).2)
    exact (Measure.restrict_add _ _ _).trans (by rw [h₀,h₁,add_zero])
  have hs : (u true).real univ=s := by
    have h := congrArg (fun η : Measure X=>η univ) (hU true).1.2
    rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ] at h
    exact congrArg ENNReal.toReal h
  have hPres (a : Measure S) [IsFiniteMeasure a] (ha : a.map p=μ) : IsProbabilityMeasure (T a) := by
    refine ⟨?_⟩
    have hA := congrArg (fun a : Measure S=>a univ) (fairCarrierEncoder_recover H κ a)
    have hB := congrArg (fun a : Measure X=>a univ) ha
    rw [Measure.map_apply hp MeasurableSet.univ,preimage_univ] at hB
    rw [Measure.map_apply measurable_snd MeasurableSet.univ,preimage_univ] at hA
    exact hA.trans (hB.trans measure_univ)
  letI (l : Y) : IsProbabilityMeasure ((T ∘ P) l) := hPres (P l) (hP l)
  have hRec (l : Y) : (T (P l)).map (p ∘ Prod.snd)=μ := by
    rw [←Measure.map_map hp measurable_snd,fairCarrierEncoder_recover H κ _,hP]
  have hGain : (∫ t,oddsDistributedPhysicalGain P (T ∘ P) t ∂σ)≤ε := by
    apply oddsDistributed_ae_pairwise_budget hp hP (T ∘ P) σ (fun t=>s*K t) (hK.const_mul s)
      (by rw [integral_const_mul];exact hBudget)
    exact ae_of_all _ fun t i j=>
      odds_distributed_tags_gain_restricted hp μ V hV hB f hf hLip κ (P i) (P j)
        hκV (hP i) t (K t) (hK0 t) (fun r=>hShift r t)
  apply oddsDistributedScore_of_marked_actual hp (hp.comp measurable_snd) R strict σ ε _
    T (fun l=>hPres (P l) (hP l)) hRec
    (fun l _ h=>fairCarrierEncoder_restrict H κ (P l) (hp h))
    (fun i j=>fairCarrierEncoder_isometry H κ (P i) (P j)) hGain
  intro J hJ
  let r := Real.exp (-w)
  have hr0 : 0<r := Real.exp_pos _
  have hr1 : r≤1 := Real.exp_le_one_iff.2 (neg_nonpos.mpr hw.1)
  have hr : r∈Icc (0:ℝ) 1 := ⟨hr0.le,hr1⟩
  let m := r.toNNReal • P i+(1-r).toNNReal • P j
  have hMap : m.map p=μ := by
    unfold m
    rw [Measure.map_add _ _ hp,Measure.map_smul _ hp.aemeasurable,
      Measure.map_smul _ hp.aemeasurable,hP,hP,←add_smul]
    have hsum : (r.toNNReal:ℝ≥0)+(1-r).toNNReal=1 := by
      apply Subtype.ext
      simp [Real.coe_toNNReal _ hr0.le,Real.coe_toNNReal _ (sub_nonneg.mpr hr1)]
    rw [hsum,one_smul]
  have hm : CountablyGeneratedAC P m :=
    ((CountablyGeneratedAC.generator P i).smul _).add ((CountablyGeneratedAC.generator P j).smul _)
  letI : IsFiniteMeasure m := measure_solidHull_finite hp hMap.le
  obtain ⟨k,hk⟩ := hFull m hm hMap
  let E := fairTagSlab (S:=S) true∩Prod.snd ⁻¹' (C true)
  have hE : MeasurableSet E := (fairTagSlab_measurable _).inter (measurable_snd (hC true))
  have hRk : (P k).restrict (C true)=ENNReal.ofReal r • u true := by
    rw [hk,show m=r.toNNReal • P i+(1-r).toNNReal • P j from rfl,Measure.restrict_add,
      Measure.restrict_smul,Measure.restrict_smul,hi,hj,smul_zero,add_zero]
    rfl
  have hI : (T (P i)).real E=s/2 := by
    have h := odds_distributed_tag_event_readout hB f hf hLip κ (P i) (u true)
      (C true) (hC true) hκC 1 zero_le_one (by simpa using hi)
    change (T (P i)).real E=1*oddsTagProfile B f true (Real.log 1)*(u true).real univ at h
    rw [hs,Real.log_one,oddsTagProfile,ite_eq_left rfl,neg_zero,hf0] at h
    linarith
  have hJ0 : (T (P j)).real E=0 := by
    have h := odds_distributed_tag_event_readout hB f hf hLip κ (P j) (u true)
      (C true) (hC true) hκC 0 le_rfl (by simpa using hj)
    change (T (P j)).real E=0*oddsTagProfile B f true (Real.log 0)*(u true).real univ at h
    simpa using h
  have hK := odds_distributed_tag_event_readout hB f hf hLip κ (P k) (u true)
    (C true) (hC true) hκC r hr0.le hRk
  change (T (P k)).real E=r*oddsTagProfile B f true (Real.log r)*(u true).real univ at hK
  rw [hs,show Real.log r= -w from Real.log_exp _,oddsTagProfile,ite_eq_left rfl,neg_neg] at hK
  have hA := odds_affine_two_state_event_lower T (fun l=>hPres (P l) (hP l)) J hJ i j k r hr hk E hE
  rw [hI,hJ0,hK] at hA
  have hmul : Real.exp (-B)≤r := Real.exp_le_exp.mpr (neg_le_neg hw.2)
  have hScale : (oddsTagAmplitude B*Real.exp (-B)/2)*(μ.real V)*f w ≤
      (oddsTagAmplitude B*r/2)*s*f w :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmul (oddsTagAmplitude_pos hB).le)
          (by norm_num)) ENNReal.toReal_nonneg) (hf w).1
  exact hScale.trans ((le_of_eq (by ring)).trans hA)

#print axioms odds_distributed_translation_witness
end
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments
open InvariantsUniversality.MeasureGeometry.OddsSubgroups Function
open scoped BigOperators
noncomputable section
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
universe us ub uy
variable {S : Type us} {X : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace X]
variable {P : Y→Measure S} {p : S→X} {μ : Measure X} [IsProbabilityMeasure μ]
variable [∀ i,IsFiniteMeasure (P i)] [Nonempty Y]

noncomputable def distributedFiniteRateTerm (μ : Measure X) (R : ℕ→Set X)
    (σ : Measure ℝ) (B ε : ℝ) : ℝ :=
  let s := μ.real (fairFiniteRankPart R)
  if s=0 then 0 else s*(distributedOddsRate σ B (ENNReal.ofReal (ε/s))).toReal

theorem odds_distributed_rate_lower (hp : Measurable p) (hP : ∀ i,(P i).map p=μ)
    (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set X} (hR : Antitone R) (hLevel : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B ε : ℝ} (hB : 0<B) (hε : 0<ε)
    (hσ : σ (Icc (0:ℝ) B)ᶜ=0) (strict : Bool) :
    oddsTagAmplitude B*Real.exp (-B)/2*distributedFiniteRateTerm μ R σ B ε≤
      oddsDistributedModulus hp P μ R strict σ ε := by
  classical
  letI : MeasurableSpace Bool := ⊤
  letI : MeasurableSingletonClass Bool := ⟨fun _=>trivial⟩
  let s := μ.real (fairFiniteRankPart R)
  let A := oddsDistributedModulus hp P μ R strict σ ε
  let U := oddsTagAmplitude B*Real.exp (-B)/2
  have hU : 0<U := div_pos (mul_pos (oddsTagAmplitude_pos hB.le) (Real.exp_pos _)) (by norm_num)
  have hA : 0≤A := oddsDistributedModulus_nonneg hp strict σ ε
  by_cases hs : s=0
  · change U*(if s=0 then 0 else _)≤A
    rwa [ite_eq_left hs,mul_zero]
  have hs0 : 0<s := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hs)
  let b := ε/s
  have hb : 0<b := div_pos hε hs0
  have hP0 : 0<U*s := mul_pos hU hs0
  have hCut : distributedOddsRate σ B (ENNReal.ofReal b)≤ENNReal.ofReal (A/(U*s)) := by
    rw [distributedOddsRate_eq_translation_dual σ hb hσ]
    apply sSup_le
    rintro _ ⟨w,f,hw,hL,h0,hf,hD,rfl⟩
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ hP0).mpr
    rw [mul_comm]
    have hk := oddsTranslationModulus_spec hf hL
    have hI : Integrable (oddsTranslationModulus f) σ :=
      oddsTranslationModulus_integrable σ hf hL
    have hMass : s*(∫ t,oddsTranslationModulus f t ∂σ)≤ε :=
      (mul_le_mul_of_nonneg_left hD hs0.le).trans_eq (by dsimp [b];field_simp)
    exact odds_distributed_translation_witness hp hP hFull hR hLevel z σ hw strict f hf hL h0
      (oddsTranslationModulus f) hI (fun t=>(hk.2.1 t).1) hk.2.2 hMass
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hCut
  rw [ENNReal.toReal_ofReal (div_nonneg hA hP0.le)] at ht
  have hh := (le_div_iff₀ hP0).mp ht
  change U*(if s=0 then 0 else s*(distributedOddsRate σ B (ENNReal.ofReal b)).toReal)≤A
  rw [ite_eq_right hs]
  convert hh using 1
  ring

#print axioms odds_distributed_rate_lower
end
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

public section
open Set Filter MeasureTheory
open scoped ENNReal
namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

theorem odds_positive_anchor_band (σ : Measure ℝ) {B : ℝ} (h : 0<σ (Ioc (0:ℝ) B)) :
    ∃ b₀ : ℝ,0<b₀ ∧ 0<σ (Icc b₀ B) := by
  have he : Ioc (0:ℝ) B=⋃ n : ℕ,Icc (1/((n:ℝ)+1)) B := by
    ext t
    constructor
    · rintro ⟨ht,hT⟩
      obtain ⟨n,hn⟩ := exists_nat_gt (1/t)
      have hn0 : 0<((n:ℝ)+1) := by positivity
      have hh := (div_lt_iff₀ ht).mp (show 1/t<(n:ℝ)+1 by linarith)
      exact mem_iUnion.mpr ⟨n,⟨(div_le_iff₀ hn0).2 (by linarith [mul_comm t ((n:ℝ)+1)]),hT⟩⟩
    · intro hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact ⟨(by positivity : 0<1/((n:ℝ)+1)).trans_le hn.1,hn.2⟩
  by_contra! he'
  have h0 (n : ℕ) : σ (Icc (1/((n:ℝ)+1)) B)=0 :=
    le_antisymm (he' _ (by positivity)) zero_le
  rw [he,measure_iUnion_null_iff.mpr h0] at h
  exact (lt_irrefl _ h)

theorem odds_choose_one_budgeted_anchor (σ : Measure ℝ) [IsFiniteMeasure σ]
    {b₀ B ε : ℝ} (hε : 0<ε) (hPos : 0<σ (Icc b₀ B))
    (g : ℝ→ℝ) (hg : Integrable g σ) (hG : ∀ x,0≤g x)
    (hBudget : (∫ t,g t ∂σ)≤ε) :
    ∃ b∈Icc b₀ B,g b≤2*ε/(σ.real (Icc b₀ B)) := by
  let V := Icc b₀ B
  have hV : MeasurableSet V := measurableSet_Icc
  have hm : 0<σ.real V := ENNReal.toReal_pos hPos.ne' (measure_ne_top _ _)
  by_contra! h
  have h₁ := setIntegral_mono_on
    (integrable_const (2*ε/(σ.real V))).integrableOn hg.integrableOn hV (fun x hx=>(h x hx).le)
  rw [integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ] at h₁
  have htwo : (σ V).toReal*(2*ε/(σ.real V))=2*ε := by
    change σ.real V*(2*ε/(σ.real V))=2*ε
    field_simp
  rw [htwo] at h₁
  have h₂ := setIntegral_le_integral (s:=V) hg (ae_of_all _ hG)
  linarith

theorem odds_joint_base_anchor_budget
    {B : Type*} [MeasurableSpace B] (μ : Measure B) [IsFiniteMeasure μ]
    (σ : Measure ℝ) [IsProbabilityMeasure σ]
    (e : B×ℝ→ℝ) (he : Measurable e) (he01 : ∀ x,e x∈Icc (0:ℝ) 1)
    (g : ℝ→ℝ) (hg : Integrable g σ) (hEg : ∀ t,(∫ x,e (x,t) ∂μ)≤g t)
    (b ε : ℝ) (hBudget : (∫ t,g t ∂σ)≤ε) :
    let D := fun x=>e (x,b)+∫ t,e (x,t) ∂σ
    Measurable D ∧ Integrable D μ ∧ (∀ x,D x∈Icc (0:ℝ) 2) ∧ (∫ x,D x ∂μ)≤g b+ε := by
  dsimp only
  have hProd : Integrable e (μ.prod σ) :=
    Integrable.of_bound he.aestronglyMeasurable 1 (ae_of_all _ fun x=>by
      rw [Real.norm_of_nonneg (he01 x).1]; exact (he01 x).2)
  have heM := (he.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : B=>b))))
  have heI : Integrable (fun x=>e (x,b)) μ :=
    Integrable.of_bound heM.aestronglyMeasurable 1 (ae_of_all _ fun x=>by
      rw [Real.norm_of_nonneg (he01 (x,b)).1]; exact (he01 (x,b)).2)
  have hM : Measurable (fun x=>∫ t,e (x,t) ∂σ) := he.stronglyMeasurable.integral_prod_right'.measurable
  have hI : Integrable (fun x=>∫ t,e (x,t) ∂σ) μ := hProd.integral_prod_left
  refine ⟨heM.add hM,heI.add hI,?_,?_⟩
  · intro x
    have h0 : 0≤∫ t,e (x,t) ∂σ := integral_nonneg fun t=>(he01 (x,t)).1
    have hL : (∫ t,e (x,t) ∂σ)≤1 := by
      have hs : Integrable (fun t=>e (x,t)) σ :=
        Integrable.of_bound (he.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
          (ae_of_all _ fun t=>by rw [Real.norm_of_nonneg (he01 (x,t)).1]; exact (he01 (x,t)).2)
      simpa [measureReal_def] using (integral_mono hs (integrable_const (1:ℝ))
        (fun t=>(he01 (x,t)).2))
    exact ⟨add_nonneg (he01 (x,b)).1 h0,by linarith [(he01 (x,b)).2]⟩
  rw [integral_add heI hI]
  refine add_le_add (hEg b) ?_
  have hx := integral_integral_swap (f:=fun x t=>e (x,t)) hProd
  rw [hx]
  exact (integral_mono hProd.integral_prod_right hg hEg).trans hBudget

#print axioms odds_positive_anchor_band
#print axioms odds_choose_one_budgeted_anchor
#print axioms odds_joint_base_anchor_budget
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder


namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsUniversality.MeasureGeometry.OddsSubgroups

noncomputable def oddsUniformRankConstant (B b₀ : ℝ) : ℝ :=
  ((1-(Real.exp b₀)⁻¹)⁻¹+1)+2*Real.exp B*(Real.log 2/b₀)

theorem odds_uniform_rank_factor {B b₀ b L : ℝ} (hb₀ : 0<b₀) (hb : b∈Icc b₀ B) (hL : 1≤L) :
    (1-(Real.exp b)⁻¹)⁻¹+2*Real.exp b*(Real.log 2*L/b)+1≤oddsUniformRankConstant B b₀*L := by
  have hb' : 0<b := hb₀.trans_le hb.1
  have he0 : 0<1-(Real.exp b₀)⁻¹ :=
    sub_pos.mpr ((inv_lt_one₀ (Real.exp_pos _)).mpr (Real.one_lt_exp_iff.2 hb₀))
  have heb : 0<1-(Real.exp b)⁻¹ :=
    sub_pos.mpr ((inv_lt_one₀ (Real.exp_pos _)).mpr (Real.one_lt_exp_iff.2 hb'))
  have hstep : (Real.exp b)⁻¹≤(Real.exp b₀)⁻¹ := by
    rw [←Real.exp_neg,←Real.exp_neg]
    exact Real.exp_le_exp.mpr (neg_le_neg hb.1)
  have hInv := (inv_le_inv₀ heb he0).mpr (sub_le_sub_left hstep 1)
  have hA : 0≤(1-(Real.exp b₀)⁻¹)⁻¹+1 := add_nonneg (inv_nonneg.mpr he0.le) zero_le_one
  have h1 := mul_le_mul_of_nonneg_left hL hA
  rw [mul_one] at h1
  have hL0 : 0≤Real.log 2*L := mul_nonneg (Real.log_nonneg (by norm_num)) (zero_le_one.trans hL)
  have h2 : 2*Real.exp b*(Real.log 2*L/b)≤(2*Real.exp B*(Real.log 2/b₀))*L := by
    calc
      _ ≤ 2*Real.exp b*(Real.log 2*L/b₀) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hL0 hb₀ hb.1) (by positivity)
      _ ≤ 2*Real.exp B*(Real.log 2*L/b₀) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb.2) (by norm_num))
          (div_nonneg hL0 hb₀.le)
      _ = _ := by ring
  unfold oddsUniformRankConstant
  rw [add_mul]
  linarith

theorem odds_global_rank_envelope_budget
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (V : Set X)
    (hV : MeasurableSet V) (hS : 0<μ.real V)
    (σ : Measure ℝ) [IsProbabilityMeasure σ]
    {B b₀ b ε K : ℝ} (hb₀ : 0<b₀) (hb : b∈Icc b₀ B)
    (hε : 0<ε) (_hK : 0≤K)
    (L : X→ℝ) (hL : Measurable L) (hL0 : ∀ x,0≤L x) (hL1 : ∀ x∈V,1≤L x)
    (g : X×ℝ→ℝ) (hg : Measurable g) (hg01 : ∀ x,g x∈Icc (0:ℝ) 1)
    (hAnchor : (∫ x,g (x,b) ∂μ)≤K*ε)
    (hAvg : (∫ t,∫ x,g (x,t) ∂μ ∂σ)≤ε) :
    let M := 4*(1+Real.exp B)
    let C := Real.exp (2*B)*(1+2*B/b₀)+1
    let A := M*oddsUniformRankConstant B b₀
    let D := M*(K+1)+1
    (∫ x in V,oddsGlobalRankEnvelope σ B b₀ b ε (ε/μ.real V) L g x ∂μ)
      ≤ max 1 (A*K)*oddsLogRankAllocation μ V L ε+
        4*(1+C*D)*μ.real V*(distributedOddsRate σ B (ENNReal.ofReal (ε/μ.real V))).toReal := by
  dsimp only
  let M : ℝ := 4*(1+Real.exp B)
  let C := Real.exp (2*B)*(1+2*B/b₀)+1
  let A := M*oddsUniformRankConstant B b₀
  let D := M*(K+1)+1
  let z := ε/μ.real V
  let r := (distributedOddsRate σ B (ENNReal.ofReal z)).toReal
  let d (x : X) := M*(g (x,b)+∫ t,g (x,t) ∂σ)+ε
  let e (x : X) := min 1 (A*g (x,b))
  have hB : 0≤B := hb₀.le.trans (hb.1.trans hb.2)
  have hz : 0<z := div_pos hε hS
  have hM : 0≤M := by dsimp [M]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  have hA : 0≤A := by
    have he0 : 0≤1-(Real.exp b₀)⁻¹ :=
      sub_nonneg.mpr ((inv_le_one₀ (Real.exp_pos _)).2 (Real.one_le_exp_iff.mpr hb₀.le))
    have hlog : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
    unfold A oddsUniformRankConstant
    positivity
  have hgM : Measurable (fun x=>g (x,b)) := hg.comp (measurable_id.prodMk measurable_const)
  have hgB : Integrable (fun x=>g (x,b)) μ :=
    Integrable.of_bound hgM.aestronglyMeasurable 1 (ae_of_all _ fun x=>by
      rw [Real.norm_of_nonneg (hg01 (x,b)).1]; exact (hg01 (x,b)).2)
  have hGp : Integrable g (μ.prod σ) :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun x=>by
      rw [Real.norm_of_nonneg (hg01 x).1]; exact (hg01 x).2)
  have hG : Integrable (fun x=>∫ t,g (x,t) ∂σ) μ := hGp.integral_prod_left
  have haq : (∫ x,g (x,b)+∫ t,g (x,t) ∂σ ∂μ)≤(K+1)*ε := by
    rw [integral_add hgB hG,integral_integral_swap (f:=fun x t=>g (x,t)) hGp]
    linarith
  have hdI : Integrable d μ := ((hgB.add hG).const_mul M).add (integrable_const ε)
  have hdN (x : X) : 0≤d x :=
    add_nonneg (mul_nonneg hM (add_nonneg (hg01 _).1 (integral_nonneg (fun t=>(hg01 (x,t)).1)))) hε.le
  have hD' : (∫ x in V,d x ∂μ)≤D*ε := by
    refine (setIntegral_le_integral hdI (ae_of_all _ hdN)).trans ?_
    calc
      (∫ x,d x ∂μ) = M*(∫ x,g (x,b)+∫ t,g (x,t) ∂σ ∂μ)+ε := by
        have heq := integral_add (μ:=μ) ((hgB.add hG).const_mul M) (integrable_const ε)
        change (∫ x,d x ∂μ)=(∫ x,M*(g (x,b)+∫ t,g (x,t) ∂σ) ∂μ)+(∫ _ : X,ε ∂μ) at heq
        rw [heq,integral_const_mul]
        simp
      _ ≤ _ := ?_
    have h := mul_le_mul_of_nonneg_left haq hM
    dsimp [D]
    nlinarith
  have heM : Measurable e := measurable_const.min (measurable_const.mul hgM)
  have he01 (x : X) : e x∈Icc (0:ℝ) 1 :=
    ⟨le_min zero_le_one (mul_nonneg hA (hg01 _).1),min_le_left _ _⟩
  have heBudget : (∫ x in V,e x ∂μ)≤(max 1 (A*K))*ε := by
    have heI : Integrable e (μ.restrict V) :=
      Integrable.of_bound heM.aestronglyMeasurable 1 (ae_of_all _ fun x=>by
        rw [Real.norm_of_nonneg (he01 x).1]; exact (he01 x).2)
    have h := integral_mono heI ((hgB.const_mul A).integrableOn (s:=V)) (fun x=>min_le_right _ _)
    rw [integral_const_mul] at h
    have hVb := (setIntegral_le_integral (s:=V) hgB (ae_of_all _ fun x=>(hg01 (x,b)).1)).trans hAnchor
    calc
      _ ≤ A*(∫ x in V,g (x,b) ∂μ) := h
      _ ≤ A*(K*ε) := mul_le_mul_of_nonneg_left hVb hA
      _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le
  have hAlloc := odds_logRank_allocation_scaling_bound μ V L e hL hL0 heM he01 (le_max_left 1 (A*K)) heBudget
  have hCD' : (∫ x in V,C*d x ∂μ)≤(C*D)*ε := by
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hD' hC).trans_eq (by ring)
  have hDEnv := odds_rate_integrated_fixed_budget_envelope μ V (fun x=>C*d x)
    (hdI.const_mul C).integrableOn σ B hε hS hCD'
  let f (x : X) := min 1 (L x*e x)
  let q (x : X) := (1+C*d x/z)*r
  have hCQI : IntegrableOn (fun x=>C*d x/z) V μ := ((hdI.const_mul C).div_const z).integrableOn
  have hQI : Integrable q (μ.restrict V) :=
    (((integrable_const (1:ℝ)).integrableOn.add hCQI).mul_const r)
  have hfI : Integrable f (μ.restrict V) :=
    Integrable.of_bound (measurable_const.min (hL.mul heM)).aestronglyMeasurable 1
      (ae_of_all _ fun x=>by
        change |min 1 (L x*e x)|≤1
        rw [abs_of_nonneg (le_min zero_le_one (mul_nonneg (hL0 x) (he01 x).1))]
        exact min_le_left _ _)
  have hEnvI : Integrable (oddsGlobalRankEnvelope σ B b₀ b ε z L g) (μ.restrict V) :=
    Integrable.of_bound (oddsGlobalRankEnvelope_measurable σ B b₀ b ε z L hL g hg).aestronglyMeasurable 1
      (ae_of_all _ fun x=>by
        have h := oddsGlobalRankEnvelope_bounds σ hb₀ hb hε.le hz L hL0 g (fun x=>(hg01 x).1) x
        rw [Real.norm_of_nonneg h.1]
        exact h.2)
  have hPoint (x : X) (hx : x∈V) :
      oddsGlobalRankEnvelope σ B b₀ b ε z L g x≤f x+4*q x := by
    let v := A*g (x,b)
    have hk := mul_le_mul_of_nonneg_left (odds_uniform_rank_factor hb₀ hb (hL1 x hx))
      (mul_nonneg hM (hg01 (x,b)).1)
    have hk' : M*g (x,b)*((1-(Real.exp b)⁻¹)⁻¹+2*Real.exp b*(Real.log 2*L x/b)+1)≤L x*v :=
      hk.trans_eq (by unfold v A; ring)
    have hNN : 0≤4*q x := by
      exact mul_nonneg (by norm_num) (mul_nonneg
        (add_nonneg zero_le_one (div_nonneg (mul_nonneg hC (hdN x)) hz.le)) ENNReal.toReal_nonneg)
    have hClip : min 1 (L x*v)=f x := by
      by_cases h : v≤1
      · simp [f,e,v,min_eq_right h]
      · have hv : 1≤v := le_of_not_ge h
        have hL' := hL1 x hx
        have hh : 1≤L x*v := by
          calc
            _ ≤ L x := hL'
            _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv (hL0 x)
        simp [f,e,v,min_eq_left hv,min_eq_left hL',min_eq_left hh]
    change min 1 (_+4*q x)≤f x+4*q x
    refine (min_le_min_left 1 (add_le_add hk' le_rfl)).trans ?_
    rw [←hClip]
    by_cases ha : L x*v≤1
    · rw [min_eq_right ha]; exact min_le_right _ _
    · rw [min_eq_left (le_of_not_ge ha)]
      exact (min_le_left _ _).trans (le_add_of_nonneg_right hNN)
  have hInt := setIntegral_mono_on hEnvI (hfI.add (hQI.const_mul 4)) hV hPoint
  change _≤∫ x in V,f x+4*q x ∂μ at hInt
  rw [integral_add hfI (hQI.const_mul 4),integral_const_mul] at hInt
  change _≤max 1 (A*K)*oddsLogRankAllocation μ V L ε+_
  refine hInt.trans (add_le_add hAlloc ?_)
  have h' : (∫ x in V,q x ∂μ)≤(1+C*D)*(μ.real V)*r := hDEnv
  exact (mul_le_mul_of_nonneg_left h' (by norm_num)).trans_eq (by ring)

#print axioms odds_uniform_rank_factor
#print axioms odds_global_rank_envelope_budget
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder


namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments
open InvariantsUniversality.MeasureGeometry.OddsSubgroups
open scoped BigOperators
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable def oddsWeightedPhysicalVariation {S : Type*} [MeasurableSpace S]
    (a b : Measure S) [IsFiniteMeasure a] [IsFiniteMeasure b] (t : ℝ) : ℝ :=
  (t • a.toSignedMeasure-(1-t) • b.toSignedMeasure).totalVariation.real univ

theorem odds_weighted_variation_meet_formula {S : Type*} [MeasurableSpace S]
    (a b : Measure S) [IsFiniteMeasure a] [IsFiniteMeasure b] {t : ℝ}
    (ht : t∈Icc (0:ℝ) 1) :
    oddsWeightedPhysicalVariation a b t+2*fairPriorWeightedMeet a b t=
      t*a.real univ+(1-t)*b.real univ := by
  let x := t.toNNReal
  let y := (1-t).toNNReal
  have hx : (x:ℝ)=t := Real.coe_toNNReal _ ht.1
  have hy : (y:ℝ)=1-t := Real.coe_toNNReal _ (sub_nonneg.mpr ht.2)
  let A := x • a
  let B := y • b
  have h := congrArg ENNReal.toReal (finite_signed_diff_TV_add_meet A B)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top _ _,measure_ne_top _ _⟩),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top A _) (measure_ne_top B _)] at h
  change (A.toSignedMeasure-B.toSignedMeasure).totalVariation.real univ+
    ((A⊓B).real univ+(A⊓B).real univ)=A.real univ+B.real univ at h
  have htA : A.toSignedMeasure=t • a.toSignedMeasure := by
    change (x • a).toSignedMeasure=_
    rw [Measure.toSignedMeasure_smul]
    change (x:ℝ) • a.toSignedMeasure=_
    rw [hx]
  have htB : B.toSignedMeasure=(1-t) • b.toSignedMeasure := by
    change (y • b).toSignedMeasure=_
    rw [Measure.toSignedMeasure_smul]
    change (y:ℝ) • b.toSignedMeasure=_
    rw [hy]
  have hR : A.real univ=(x:ℝ)*a.real univ := finite_real_scalar _ _ _
  have hS : B.real univ=(y:ℝ)*b.real univ := finite_real_scalar _ _ _
  rw [htA,htB,hR,hS,hx,hy] at h
  change oddsWeightedPhysicalVariation a b t+
    ((A⊓B).real univ+(A⊓B).real univ)=_ at h
  change oddsWeightedPhysicalVariation a b t+2*(A⊓B).real univ=_
  linarith

theorem odds_weighted_loss_is_classification_gain {X S : Type*}
    [MeasurableSpace X] [MeasurableSpace S] (u v : Measure X) (a b : Measure S)
    [IsFiniteMeasure u] [IsFiniteMeasure v] [IsFiniteMeasure a] [IsFiniteMeasure b]
    (hU : u.real univ=a.real univ) (hV : v.real univ=b.real univ) {t : ℝ}
    (ht : t∈Icc (0:ℝ) 1) :
    (oddsWeightedPhysicalVariation u v t-oddsWeightedPhysicalVariation a b t)/2=
      fairPriorWeightedMeet a b t-fairPriorWeightedMeet u v t := by
  have h := odds_weighted_variation_meet_formula u v ht
  rw [hU,hV] at h
  linarith [odds_weighted_variation_meet_formula a b ht]

#print axioms odds_weighted_loss_is_classification_gain
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments
open InvariantsUniversality.MeasureGeometry.OddsSubgroups Function
open scoped BigOperators
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
universe us ub uo uy
variable {S : Type us} {X : Type ub} {Ω : Type uo} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)] [Nonempty Y]
variable {p : S→X} {μ : Measure X} [IsProbabilityMeasure μ]
set_option maxHeartbeats 1400000

theorem odds_actual_worst_gain_eq_classification (hp : Measurable p)
    (D : PositiveBandArrow T P) (hRow : ∀ i,D.map (T i)=P i)
    (hMass : ∀ ξ [IsFiniteMeasure ξ],CountablyGeneratedAC T ξ→D.map ξ univ=ξ univ)
    (t : ℝ) :
    physicalOddsFamilyWorst (p:=p) D t=oddsDistributedPhysicalGain P T t := by
  unfold physicalOddsFamilyWorst oddsDistributedPhysicalGain
  congr 1
  funext i
  have h := physicalOddsGainLaw_exact_classification_univ D hp hMass (T i.1) (T i.2)
    (CountablyGeneratedAC.generator T _) (CountablyGeneratedAC.generator T _) t
  simp only [hRow] at h
  have ha : (T i.1).real univ=(P i.1).real univ := by
    rw [measureReal_def,measureReal_def,←hMass _ (CountablyGeneratedAC.generator T i.1),hRow]
  have hb : (T i.2).real univ=(P i.2).real univ := by
    rw [measureReal_def,measureReal_def,←hMass _ (CountablyGeneratedAC.generator T i.2),hRow]
  change (physicalOddsFamilyGain (p:=p) D t i.1 i.2).real univ=
    (oddsWeightedPhysicalVariation (T i.1) (T i.2) (oddsPrior t)-
      oddsWeightedPhysicalVariation (P i.1) (P i.2) (oddsPrior t))/2 at h
  rw [oddsPriorClamp_exp_eq]
  change (physicalOddsFamilyGain (p:=p) D t i.1 i.2).real univ=_
  exact h.trans (odds_weighted_loss_is_classification_gain _ _ _ _ ha hb (oddsPrior_unit t))

def oddsUpperConstant₁ (B b₀ K : ℝ) : ℝ :=
  max 1 (4*(1+Real.exp B)*oddsUniformRankConstant B b₀*K)

def oddsUpperConstant₂ (B b₀ K : ℝ) : ℝ :=
  4*(1+(Real.exp (2*B)*(1+2*B/b₀)+1)*(4*(1+Real.exp B)*(K+1)+1))

theorem odds_actual_prepared_section_upper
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
    (hECut : ∀ u (hu : InMeasureSolidHull P p μ u) (W : Set X),MeasurableSet W →
      letI := hE.finite u hu
      E (u.restrict (p ⁻¹' W))=finiteBandPart
        (partialRowBandImage A (sourceEventFamily P (p ⁻¹' W))) (E u))
    {R : ℕ→Set X} (hR : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (hAnti : Antitone R)
    (q : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (hAgree : ∀ j W,MeasurableSet W →
      letI := q.row_finite hp j
      J.map ((q.row j).restrict (p ⁻¹' W))=E ((q.row j).restrict (p ⁻¹' W)))
    (Loc : OddsPairGainLocal (P:=P) (p:=p) (physicalOddsFamilyGain (p:=p) D))
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B b₀ ε : ℝ}
    (hb₀ : 0<b₀) (hPos : 0<σ (Icc b₀ B)) (hσ : σ (Icc (0:ℝ) B)ᶜ=0) (hε : 0<ε)
    (hBudget : (∫ t,oddsDistributedPhysicalGain P T t ∂σ)≤ε) :
    let K := 2/(σ.real (Icc b₀ B))
    ∀ y : Y, letI := J.finite (P y) (CountablyGeneratedAC.generator P y)
    ((T y).toSignedMeasure-(J.map (P y)).toSignedMeasure).totalVariation.real univ/2≤
      (μ (⋂ n,R n)).toReal+oddsUpperConstant₁ B b₀ K*sSup (oddsDistributedAllocationSet μ R ε)+
        oddsUpperConstant₂ B b₀ K*distributedFiniteRateTerm μ R σ B ε := by
  classical
  dsimp only
  let K := 2/(σ.real (Icc b₀ B))
  have hK : 0≤K := div_nonneg (by norm_num) ENNReal.toReal_nonneg
  obtain ⟨F,g,l,hFm,hF1,hFread,hg,hg1,hgl,hFe,heBudget,hLip⟩ :=
    actualOddsFamily_joint_countable_localization hp hP hFull D hRow Loc
  let G := physicalOddsFamilyWorst (p:=p) D
  have hG01 (t : ℝ) : G t∈Icc (0:ℝ) 1 := by
    change (⨆ i : Y×Y,(physicalOddsFamilyGain (p:=p) D t i.1 i.2).real univ)∈Icc (0:ℝ) 1
    have h₁ (i : Y×Y) : (physicalOddsFamilyGain (p:=p) D t i.1 i.2).real univ≤1 := by
      have hh := (actualOddsFamily_budget_and_slope hp hP D hRow i.1 i.2).1 t
      have h := ENNReal.toReal_mono (measure_ne_top μ _) (hh univ)
      simpa only [measureReal_def,measure_univ,ENNReal.toReal_one] using h
    exact ⟨(integral_nonneg fun x=>(hg1 (x,t)).1).trans (heBudget t),ciSup_le h₁⟩
  have hGI : Integrable G σ := Integrable.of_bound hLip.continuous.aestronglyMeasurable 1
    (ae_of_all _ fun t=>by rw [Real.norm_of_nonneg (hG01 t).1];exact (hG01 t).2)
  have hBudget' : (∫ t,G t ∂σ)≤ε :=
    (integral_congr_ae (ae_of_all _ fun t=>odds_actual_worst_gain_eq_classification hp D hRow hDmass t)).le.trans hBudget
  obtain ⟨b,hb,hGb⟩ := odds_choose_one_budgeted_anchor σ hε hPos G hGI (fun t=>(hG01 t).1) hBudget'
  have hB : 0<B := (hb₀.trans_le hb.1).trans_le hb.2
  have hGAnchor : (∫ x,g (x,b) ∂μ)≤K*ε := by
    refine (heBudget b).trans (hGb.trans_eq ?_)
    dsimp [K]
    ring
  have hProd : Integrable g (μ.prod σ) :=
    Integrable.of_bound hg.aestronglyMeasurable 1 (ae_of_all _ fun x=>by
      rw [Real.norm_of_nonneg (hg1 x).1];exact (hg1 x).2)
  have hAv : (∫ t,∫ x,g (x,t) ∂μ ∂σ)≤ε :=
    (integral_mono hProd.integral_prod_right hGI heBudget).trans hBudget'
  have hGain (i j : Y) (t : ℝ) (W : Set X) (hW : MeasurableSet W) :
      (physicalOddsFamilyGain (p:=p) D t i j).real W≤∫ x in W,g (x,t) ∂μ := by
    rw [←hFread (i,j) t W hW]
    have he₁ : Measurable (fun x=>F (i,j) (x,t)) := (hFm _).comp (measurable_id.prodMk measurable_const)
    have he₂ : Measurable (fun x=>g (x,t)) := hg.comp (measurable_id.prodMk measurable_const)
    apply integral_mono_ae (threshold_real_bounded_integrable _ he₁ (fun x=>hF1 _ _))
      (threshold_real_bounded_integrable _ he₂ (fun x=>hg1 _))
    exact ae_restrict_le ((hFe (i,j)).mono (fun x hx=>hx t))
  let V := fairFiniteRankPart R
  let L := fairFiniteRankLogTwo R
  have hV : MeasurableSet V := MeasurableSet.iUnion (fun n=>(hR _).1.diff (hR _).1)
  have hL : Measurable L := Measurable.tsum (fun n=>measurable_const.indicator ((hR (n+2)).1.diff (hR (n+3)).1))
  have hL0 (x : X) : 0≤L x := fairFiniteRankLogTwo_nonneg x
  have hL1 (x : X) (hx : x∈V) : 1≤L x := by
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    rw [show L x=Real.log ((n+2:ℕ):ℝ)/Real.log 2 from fairFiniteRankLogTwo_spec hAnti hn]
    rw [le_div_iff₀ (Real.log_pos (by norm_num)),one_mul]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (show 2≤n+2 by omega))
  let δ := if μ.real V=0 then 1 else ε/(μ.real V)
  have hδ : 0<δ := by
    unfold δ
    split_ifs with h
    · exact zero_lt_one
    · exact div_pos hε (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h))
  intro y
  have H' := odds_intrinsic_global_distributed_envelope hp hP hFull D hRow J E hE hERow hRec
    hJRec hDmass hMem hA hECut hR hAnti q hAgree σ g hg hg1 hGain hb₀ hb hσ hε hδ y
  letI := hE.finite (P y) (show InMeasureSolidHull P p μ (P y) from
    ⟨CountablyGeneratedAC.generator P y,(hP y).le⟩)
  letI := J.finite (P y) (CountablyGeneratedAC.generator P y)
  have hEq : (E (P y)).toSignedMeasure=(T y).toSignedMeasure := finite_signed_conversion_congr (hERow y)
  dsimp only at H'
  rw [hEq] at H'
  refine H'.trans ?_
  by_cases hs : μ.real V=0
  · have hs' : μ V=0 := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) ENNReal.zero_ne_top).mp
      (by simpa only [ENNReal.toReal_zero,measureReal_def] using hs)
    have hM0 : μ.restrict V=0 := Measure.restrict_eq_zero.mpr hs'
    have hA0 : oddsDistributedAllocationSet μ R ε={0} := by
      ext x
      constructor
      · rintro ⟨d,hd,hd₀,hdE,rfl⟩
        simp [show μ.restrict (fairFiniteRankPart R)=0 from hM0]
      · intro hx
        have hx' : x=0 := by simpa using hx
        subst x
        exact ⟨fun _=>0,measurable_const,fun _=>⟨le_rfl,zero_le_one⟩,by simpa using hε.le,by simp⟩
    simp only [distributedFiniteRateTerm,show μ.real (fairFiniteRankPart R)=0 from hs,ite_true,
      mul_zero,hA0,csSup_singleton,add_zero]
    rw [show μ.restrict (fairFiniteRankPart R)=0 from hM0,integral_zero_measure,add_zero]
  · have hs0 : 0<μ.real V := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hs)
    have h := odds_global_rank_envelope_budget μ V hV hs0 σ hb₀ hb hε hK L hL hL0 hL1 g hg hg1 hGAnchor hAv
    have h' : oddsLogRankAllocation μ V L ε=sSup (oddsDistributedAllocationSet μ R ε) := rfl
    rw [h'] at h
    rw [show δ=ε/(μ.real V) by simp [δ,hs]]
    refine (add_le_add le_rfl h).trans_eq ?_
    unfold oddsUpperConstant₁ oddsUpperConstant₂ distributedFiniteRateTerm
    dsimp [V,L]
    rw [ite_eq_right hs]
    ring

#print axioms odds_actual_prepared_section_upper
end
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments
open InvariantsUniversality.MeasureGeometry.OddsSubgroups Function
open scoped BigOperators
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
universe us ub uy
variable {S : Type us} {X : Type ub} {Ω : Type us} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Ω]
variable {P : Y→Measure S} {T : Y→Measure Ω}
variable [∀ i,IsFiniteMeasure (P i)] [∀ i,IsFiniteMeasure (T i)] [Nonempty Y]
variable {p : S→X} {μ : Measure X} [IsProbabilityMeasure μ]
set_option maxHeartbeats 1450000

theorem odds_actual_competitor_upper
    (hp : Measurable p) (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set X} (hR : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (hAnti : Antitone R)
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (strict : Bool) (mark : Option (Ω→X))
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B b₀ ε : ℝ}
    (hb₀ : 0<b₀) (hPos : 0<σ (Icc b₀ B)) (hσ : σ (Icc (0:ℝ) B)ᶜ=0) (hε : 0<ε)
    (hAd : OddsDistributedEligible P p μ mark T R σ ε) :
    let K := 2/(σ.real (Icc b₀ B))
    ∃ C,FairCoinComparison hp P strict mark T C ∧
      ∀ y,overlapDistance (T y) (C (P y))≤
        (μ (⋂ n,R n)).toReal+oddsUpperConstant₁ B b₀ K*sSup (oddsDistributedAllocationSet μ R ε)+
          oddsUpperConstant₂ B b₀ K*distributedFiniteRateTerm μ R σ B ε := by
  dsimp only
  obtain ⟨hProb,hIso,hBudget,hM⟩ := hAd
  letI (y : Y) := hProb y
  let L := ⋃ n,R n \ R (n+1)
  let G (j : ℕ) := L∩R (j+1)
  have hG (j : ℕ) : MeasurableSet (G j) :=
    (MeasurableSet.iUnion (fun n=>(hR n).1.diff (hR (n+1)).1)).inter (hR _).1
  obtain ⟨r,hr,he,hNZ,hSing⟩ := z.fairPrescribeAllRows hp hP hFull hG
  let S₀ := {s | ∃ j,z.row j≠0 ∧ s=r j}
  cases mark with
  | none =>
    obtain ⟨h₂,hM⟩ := hM
    obtain ⟨D,A,E,hD,_,hA,hSD,hUnique,hE,hSection⟩ :=
      metricDecodingUnmarked.{us,us,ub,uy,uy,uy} P T hp μ hP hFull hR h₂ hM hIso
    obtain ⟨I,hD',hI,SI,hSI⟩ := hSection S₀ hNZ hSing
    let F : PositiveBandArrow P T := ⟨I,hI.finite,hI.image,hI.add,hI.smul⟩
    have hFr (u : Measure S) [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u) :
        @D.map (F.map u) (F.finite u hu)=u := hI.recover u hu
    have hE0 : E 0=0 := Measure.measure_univ_eq_zero.mp (hE.mass 0 solidHull_zero)
    have hAgree (j : ℕ) (W : Set X) (hW : MeasurableSet W) :
        letI := z.row_finite hp j
        F.map ((z.row j).restrict (p ⁻¹' W))=E ((z.row j).restrict (p ⁻¹' W)) := by
      letI := z.row_finite hp j
      by_cases hj : z.row j=0
      · have hZ : (z.row j).restrict (p ⁻¹' W)=0 := by rw [hj,Measure.restrict_zero]
        rw [F.fair_map_congr hZ,F.zero,hZ,hE0]
      · have h := fairUnmarkedSection_agrees_on_prescribed_base hp hP hFull hR h₂ hM hIso hD' hE
          hI (r j) (⟨j,hj,rfl⟩ : r j∈S₀) hW
        let a := (sourcePartial (measurablePullbackBase hp) P (r j)).restrict (p ⁻¹' W)
        let b := (z.row j).restrict (p ⁻¹' W)
        have heq : a=b := congrArg (fun ν : Measure S=>ν.restrict (p ⁻¹' W)) (he j)
        change F.map a=E a at h
        rw [F.fair_map_congr heq,heq] at h
        exact h
    have hApprox := odds_actual_prepared_section_upper hp hP hFull D hD.recover F E
      (unmarked_odds_physical_arithmetic hp hE) hE.row hE.recover hFr hD'.imageMass hE.image hA
      (fun u hu W hW=>unmarked_nonlinear_original_event_cut hp hD' hA hE hu (hp hW))
      hR hAnti z hAgree (unmarked_actualOddsFamily_locality hp hP hD hA hE)
      σ hb₀ hPos hσ hε hBudget
    have hSF : F.toSignedLinear=SI := by
      apply bandLinear_ext_on_positive
      intro ν _ hν
      apply Subtype.ext
      exact (F.signedVal_positive ν hν).trans (hSI.sectionPositive ν hν).symm
    have hL : ∀ x,D.toSignedLinear (F.toSignedLinear x)=x := hSF.symm ▸ hSI.recover
    have hV : ∀ x,(F.toSignedLinear x).1.totalVariation univ=x.1.totalVariation univ := hSF.symm ▸ hSI.sectionTV
    have hJ : ∀ x,(F.toSignedLinear x).1.toJordanDecomposition.posPart=F.map x.1.toJordanDecomposition.posPart ∧
        (F.toSignedLinear x).1.toJordanDecomposition.negPart=F.map x.1.toJordanDecomposition.negPart :=
      hSF.symm ▸ hSI.sectionJordan
    have hF := fairArrowProbability_of_mass hp hP F hI.mass
    refine ⟨fairArrowMapTotal F,fairArrowComparison_of_signed hp none strict D F hF hL hV hJ hD,?_⟩
    intro y
    letI := hF y
    have hm : T y univ=(F.map (P y)) univ := by rw [measure_univ,measure_univ]
    rw [fairArrowMapTotal_finite F (P y),overlapDistance_eq_half_totalVariation (T y) (F.map (P y)) hm]
    exact hApprox y
  | some q =>
    obtain ⟨hq,hQ,hPaste⟩ := hM
    obtain ⟨D₀,A,E,y₀,hD,hE,_,hA,hSD,hUnique,hS,hPres,hSection⟩ :=
      metricDecodingMarked.{us,us,ub,uy,uy,uy} P T hp hq μ hP hQ hFull hPaste hIso
    let D := D₀.toArrow
    obtain ⟨I,hI,SI,hSI,hSBase,hCuts⟩ := hSection S₀ hNZ hSing
    let F := hI.toPositiveArrow
    have hFr (u : Measure S) [IsFiniteMeasure u] (hu : CountablyGeneratedAC P u) :
        @D.map (F.map u) (F.finite u hu)=u := hI.recover u hu
    have hE0 : E 0=0 := Measure.measure_univ_eq_zero.mp ((marked_odds_physical_arithmetic hp hq hE).mass 0 solidHull_zero)
    have hAgree (j : ℕ) (W : Set X) (hW : MeasurableSet W) :
        letI := z.row_finite hp j
        F.map ((z.row j).restrict (p ⁻¹' W))=E ((z.row j).restrict (p ⁻¹' W)) := by
      letI := z.row_finite hp j
      by_cases hj : z.row j=0
      · have hZ : (z.row j).restrict (p ⁻¹' W)=0 := by rw [hj,Measure.restrict_zero]
        rw [F.fair_map_congr hZ,F.zero,hZ,hE0]
      · have h := fairMarkedSection_agrees_on_prescribed_base hp hq hP hD hE hA
          hCuts (r j) (⟨j,hj,rfl⟩ : r j∈S₀) (hG j) (hr j).symm hW
        let a := (sourcePartial (measurablePullbackBase hp) P (r j)).restrict (p ⁻¹' W)
        let b := (z.row j).restrict (p ⁻¹' W)
        have heq : a=b := congrArg (fun ν : Measure S=>ν.restrict (p ⁻¹' W)) (he j)
        change F.map a=E a at h
        rw [F.fair_map_congr heq,heq] at h
        exact h
    have hApprox := odds_actual_prepared_section_upper hp hP hFull D hD.row F E
      (marked_odds_physical_arithmetic hp hq hE) hE.row hE.recover hFr (hD.mass hp hq) hE.mem hA
      (fun u hu W hW=>by
        letI := hE.finite u hu
        exact (marked_nonlinear_base_cut hp hq hE hu hW).trans
          (fairMarkedIntrinsicBase_projection hp hq hD hA (E u) (hE.mem _ hu) hW).symm)
      hR hAnti z hAgree (marked_actualOddsFamily_locality hp hq hP hD hE)
      σ hb₀ hPos hσ hε hBudget
    have hSF : F.toSignedLinear=SI := by
      apply bandLinear_ext_on_positive
      intro ν _ hν
      apply Subtype.ext
      exact (F.signedVal_positive ν hν).trans (hSI.positive ν hν).symm
    have hD' : (hD.toPositiveArrow hp hq).toSignedLinear=D₀.toArrow.toSignedLinear := by
      apply bandLinear_ext_on_positive
      intro ν _ hν
      apply Subtype.ext
      exact ((hD.toPositiveArrow hp hq).signedVal_positive ν hν).trans
        (D₀.toArrow.signedVal_positive ν hν).symm
    have hL : ∀ x,D₀.toArrow.toSignedLinear (F.toSignedLinear x)=x := by
      simpa only [hSF,←hD'] using hSI.recover
    have hV (x : signedGeneratedBand P) :
        (F.toSignedLinear x).1.totalVariation univ=x.1.totalVariation univ := by
      have h := hSI.variation x 0
      simpa only [hSF,map_zero,Submodule.coe_zero,sub_zero] using h
    have hJ : ∀ x,(F.toSignedLinear x).1.toJordanDecomposition.posPart=F.map x.1.toJordanDecomposition.posPart ∧
        (F.toSignedLinear x).1.toJordanDecomposition.negPart=F.map x.1.toJordanDecomposition.negPart :=
      hSF.symm ▸ hSI.sectionJordan
    have hF := fairArrowProbability_of_mass hp hP F (hI.mass hp hq)
    refine ⟨fairArrowMapTotal F,
      fairArrowComparison_of_signed hp (some q) strict D₀.toArrow F hF hL hV hJ ⟨D₀.toArrow_is_marked,hSF.symm ▸ hSBase⟩,?_⟩
    intro y
    letI := hF y
    have hm : T y univ=(F.map (P y)) univ := by rw [measure_univ,measure_univ]
    rw [fairArrowMapTotal_finite F (P y),overlapDistance_eq_half_totalVariation (T y) (F.map (P y)) hm]
    exact hApprox y

#print axioms odds_actual_competitor_upper
end
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder

namespace InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments
open InvariantsUniversality.MeasureGeometry.OddsSubgroups Function
open scoped BigOperators
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
universe us ub uy
variable {S : Type us} {X : Type ub} {Y : Type uy}
variable [MeasurableSpace S] [MeasurableSpace X]
variable {P : Y→Measure S} {p : S→X} {μ : Measure X} [IsProbabilityMeasure μ]
variable [∀ i,IsFiniteMeasure (P i)] [Nonempty Y]

theorem oddsDistributedAllocation_nonneg {R : ℕ→Set X} {ε : ℝ} (hε : 0≤ε) :
    0≤sSup (oddsDistributedAllocationSet μ R ε) := by
  apply le_csSup
  · refine ⟨1,?_⟩
    rintro a ⟨d,hd,hD,hI,rfl⟩
    have h₀ (x : X) : min 1 (fairFiniteRankLogTwo R x*d x)∈Icc (0:ℝ) 1 :=
      ⟨le_min zero_le_one (mul_nonneg (fairFiniteRankLogTwo_nonneg x) (hD x).1),min_le_left _ _⟩
    apply le_trans (integral_mono_of_nonneg (ae_of_all _ fun x=>(h₀ x).1)
      (integrable_const (1:ℝ)) (ae_of_all _ fun x=>(h₀ x).2))
    rw [integral_const,smul_eq_mul,mul_one,measureReal_def,Measure.restrict_apply_univ]
    simpa only [measure_univ,ENNReal.toReal_one] using ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono (subset_univ (fairFiniteRankPart R)))
  · exact ⟨fun _=>0,measurable_const,fun _=>⟨le_rfl,zero_le_one⟩,by simpa using hε,by simp⟩

theorem distributedFiniteRateTerm_nonneg (R : ℕ→Set X) (σ : Measure ℝ) (B ε : ℝ) :
    0≤distributedFiniteRateTerm μ R σ B ε := by
  dsimp only [distributedFiniteRateTerm]
  split_ifs with h
  · exact le_rfl
  · exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem odds_distributed_modulus_upper
    (hp : Measurable p) (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    {R : ℕ→Set X} (hR : ∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n))
    (hAnti : Antitone R)
    (z : PositiveSimplexNormalForm P p μ (⋃ n,R n \ R (n+1))
      (fun j=>(⋃ n,R n \ R (n+1)) ∩ R (j+1)))
    (strict : Bool) (σ : Measure ℝ) [IsProbabilityMeasure σ] {B b₀ ε : ℝ}
    (hb₀ : 0<b₀) (hPos : 0<σ (Icc b₀ B)) (hσ : σ (Icc (0:ℝ) B)ᶜ=0) (hε : 0<ε) :
    let K := 2/(σ.real (Icc b₀ B))
    oddsDistributedModulus hp P μ R strict σ ε≤
      (μ (⋂ n,R n)).toReal+oddsUpperConstant₁ B b₀ K*sSup (oddsDistributedAllocationSet μ R ε)+
        oddsUpperConstant₂ B b₀ K*distributedFiniteRateTerm μ R σ B ε := by
  dsimp only
  let K := 2/(σ.real (Icc b₀ B))
  have hK : 0≤K := div_nonneg (by norm_num) ENNReal.toReal_nonneg
  have hb : b₀≤B := by by_contra! h; exact hPos.ne' (by simp [Icc_eq_empty (not_le.mpr h)])
  have hB : 0≤B := hb₀.le.trans hb
  have hC1 : 0≤oddsUpperConstant₁ B b₀ K := (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)
  have hC2 : 0≤oddsUpperConstant₂ B b₀ K := by unfold oddsUpperConstant₂;positivity
  apply csSup_le ⟨0,mem_insert _ _⟩
  intro a ha
  rcases Set.mem_insert_iff.mp ha with rfl|h
  · exact add_nonneg
      (add_nonneg ENNReal.toReal_nonneg (mul_nonneg hC1 (oddsDistributedAllocation_nonneg hε.le)))
      (mul_nonneg hC2 (distributedFiniteRateTerm_nonneg R σ B ε))
  obtain ⟨_,_,Ω,m,mark,T,hT,hAd,hErr⟩ := h
  letI := m
  letI (i : Y) := hT i
  obtain ⟨A,hA,hUpper⟩ := odds_actual_competitor_upper hp hP hFull hR hAnti z strict mark σ hb₀ hPos hσ hε hAd
  exact (hErr A hA).trans (ciSup_le hUpper)

theorem oddsLiteralRate_is_supported_finite_path_score
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B z : ℝ} (hB : 0≤B) (hz : 0<z) :
    distributedOddsRate σ B (ENNReal.ofReal z)=
      ⨆ w : Icc (0:ℝ) B,supportedFinitePathScore σ B w.val (ENNReal.ofReal z) := by
  unfold distributedOddsRate
  congr 1
  funext w
  exact oddsStepScore_is_literal_supported_finite_path σ B w.val hB _ (ENNReal.ofReal_pos.mpr hz)


noncomputable def oddsDistributedLowerConstant (B : ℝ) : ℝ :=
  min 1 (min (Real.log 2/(16*(1+B))) (oddsTagAmplitude B*Real.exp (-B)/2))/3

noncomputable def oddsDistributedUpperConstant (σ : Measure ℝ) (B : ℝ)
    (hσPos : 0<σ (Ioc (0:ℝ) B)) : ℝ :=
  let b₀ := Classical.choose (odds_positive_anchor_band σ hσPos)
  let k := 2/(σ.real (Icc b₀ B))
  max (oddsUpperConstant₁ B b₀ k) (oddsUpperConstant₂ B b₀ k)

/-- Printed Random testing odds, 12.4.3: original measurable event space,
complete positive slice, same-observation comparators and literal finite paths. -/
theorem printed_random_testing_odds
    (hp : Measurable p) (hP : ∀ i,(P i).map p=μ) (hFull : GeneratedCompleteLiftFamily P p μ)
    (σ : Measure ℝ) [IsProbabilityMeasure σ] {B : ℝ} (hB : 0<B)
    (hσ : σ (Icc (0:ℝ) B)ᶜ=0) (hσPos : 0<σ (Ioc (0:ℝ) B)) :
    (∀ z>0, distributedOddsRate σ B (ENNReal.ofReal z)=
      ⨆ w : Icc (0:ℝ) B,supportedFinitePathScore σ B w.val (ENNReal.ofReal z)) ∧
    (∀ z>0, distributedOddsRate σ B (ENNReal.ofReal z)=sSup {a : ℝ≥0∞ |
      ∃ (w : ℝ) (f : ℝ→ℝ),w∈Icc (0:ℝ) B ∧
        LipschitzWith 1 f ∧ f 0=0 ∧ (∀ y,f y∈Icc (0:ℝ) B) ∧
        (∫ t,oddsTranslationModulus f t ∂σ)≤z ∧ a=ENNReal.ofReal (f w)}) ∧
    (DistributedOddsTendsToZero σ B ↔
      Dense ((AddSubgroup.closure (oddsLawSupport σ) : AddSubgroup ℝ) : Set ℝ)) ∧
    (HasLinearDistributedOddsRate σ B ↔
      ∃ M : ℝ≥0∞,M≠∞ ∧ ∀ w∈Icc (0:ℝ) B,∃ Q : ProbabilityMeasure (FiniteOddsPath B),
        (∀ A : Set ℝ, MeasurableSet A→
          ∑' i,(Q:Measure (FiniteOddsPath B)) (odListEvent i A)≤(M • σ) A) ∧
        (∀ᵐ r ∂(Q:Measure (FiniteOddsPath B)),odListValue r=w ∧
          ∀ i : Fin r.1,(r.2 i).2.val∈oddsLawSupport σ)) ∧
    0<oddsDistributedLowerConstant B ∧ 0<oddsDistributedUpperConstant σ B hσPos ∧
    ∃ R : ℕ→Set X,Antitone R ∧
      (∀ n,ObservationRankLevel P p μ {C | MeasurableSet C} n (R n)) ∧
      ∀ (strict : Bool) (ε : ℝ),0<ε →
        let h := (μ (⋂ n,R n)).toReal
        let D := sSup (oddsDistributedAllocationSet μ R ε)
        let r := distributedFiniteRateTerm μ R σ B ε
        let A := oddsDistributedModulus hp P μ R strict σ ε
        h≤A ∧ oddsDistributedLowerConstant B*(h+D+r)≤A ∧
          A≤h+oddsDistributedUpperConstant σ B hσPos*(D+r) := by
  refine ⟨fun _ hz=>oddsLiteralRate_is_supported_finite_path_score σ hB.le hz,
    fun _ hz=>distributedOddsRate_eq_translation_dual σ hz hσ,
    distributed_odds_limit_iff_dense_support σ B hB hσ,
    distributedOddsRate_linear_exact_supported_finite_words σ hB.le,?_⟩
  obtain ⟨R,hR,hLevel,⟨z⟩⟩ := finiteSimplex_positive P hp μ hP hFull
  let b₀ := Classical.choose (odds_positive_anchor_band σ hσPos)
  obtain ⟨hb₀,hB₀⟩ := Classical.choose_spec (odds_positive_anchor_band σ hσPos)
  let k := 2/(σ.real (Icc b₀ B))
  let c₁ := Real.log 2/(16*(1+B))
  let c₂ := oddsTagAmplitude B*Real.exp (-B)/2
  let C₁ := oddsUpperConstant₁ B b₀ k
  let C₂ := oddsUpperConstant₂ B b₀ k
  let d := min 1 (min c₁ c₂)
  let C := max C₁ C₂
  have hc₁ : 0<c₁ := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have hc₂ : 0<c₂ := div_pos (mul_pos (oddsTagAmplitude_pos hB.le) (Real.exp_pos _)) (by norm_num)
  have hd : 0<d := lt_min zero_lt_one (lt_min hc₁ hc₂)
  have hC : 0<C := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨div_pos hd (by norm_num),hC,R,hR,hLevel,?_⟩
  intro strict ε hε
  dsimp only
  let h := (μ (⋂ n,R n)).toReal
  let D := sSup (oddsDistributedAllocationSet μ R ε)
  let r := distributedFiniteRateTerm μ R σ B ε
  let A := oddsDistributedModulus hp P μ R strict σ ε
  have hH : h≤A := odds_distributed_infinite_rank_lower hp hP hFull hLevel strict σ hε
  have hL₁ : c₁*D≤A := odds_distributed_rank_allocation_lower hp hP hFull hR hLevel z σ hB.le hσ strict hε.le
  have hL₂ : c₂*r≤A := odds_distributed_rate_lower hp hP hFull hR hLevel z σ hB hε hσ strict
  have hD0 : 0≤D := oddsDistributedAllocation_nonneg hε.le
  have hR0 : 0≤r := distributedFiniteRateTerm_nonneg R σ B ε
  have hdu : d≤1 := min_le_left _ _
  have hd₁ : d≤c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hd₂ : d≤c₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hu₁ : d*h≤A := (mul_le_of_le_one_left ENNReal.toReal_nonneg hdu).trans hH
  have hu₂ : d*D≤A := (mul_le_mul_of_nonneg_right hd₁ hD0).trans hL₁
  have hu₃ : d*r≤A := (mul_le_mul_of_nonneg_right hd₂ hR0).trans hL₂
  change h≤A ∧ (d/3)*(h+D+r)≤A ∧ A≤h+C*(D+r)
  refine ⟨hH,by linarith [show (d/3)*(h+D+r)=(d*h+d*D+d*r)/3 by ring],?_⟩
  have hUpper : A≤h+C₁*D+C₂*r :=
    odds_distributed_modulus_upper hp hP hFull hLevel hR z strict σ hb₀ hB₀ hσ hε
  exact hUpper.trans ((add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hD0))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hR0)).trans_eq (by ring))

#print axioms printed_random_testing_odds
end
end InvariantsUniversality.MeasureGeometry.OddsBinaryEncoder
