module
public import SKColdFreePairCovariance
public import SKColdPositiveSmallTilt
public import SKNativeThresholdEndpoints

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Passive Transfer Marked
open scoped Classical ENNReal BigOperators
namespace SKCold
open Current

def strictLowerSlope : ℝ := strictLowerKCov/32
def strictLowerBump : ℝ := strictLowerSlope^2/(2592*Real.exp 1)
def strictLowerCanonicalRate : ℝ := 1+strictLowerBump/2

theorem strictLower_constants :
    0<strictLowerSlope ∧ strictLowerSlope≤1 ∧
    0<strictLowerBump ∧ strictLowerBump≤1 ∧ 1<strictLowerCanonicalRate ∧
    strictLowerCanonicalRate≤2 := by
  have h := strictLowerKCov_range
  have hc : 0<strictLowerSlope ∧ strictLowerSlope≤1 := by
    unfold strictLowerSlope
    constructor <;> linarith [h.1,h.2]
  have hb₀ : 0<strictLowerBump := by
    unfold strictLowerBump
    exact div_pos (pow_pos hc.1 2) (mul_pos (by norm_num) (Real.exp_pos _))
  have hb₁ : strictLowerBump≤1 := by
    unfold strictLowerBump
    have he : (1:ℝ)≤Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
    apply (div_le_one (by positivity)).mpr
    have hs : strictLowerSlope^2≤1 :=
      (pow_le_pow_left₀ hc.1.le hc.2 2).trans_eq (one_pow _)
    linarith
  exact ⟨hc.1,hc.2,hb₀,hb₁,by dsimp [strictLowerCanonicalRate]; linarith,
    by dsimp [strictLowerCanonicalRate]; linarith⟩

private theorem freeCap_three_one : freeCap 3 1=18 := by
  have hV : (freeTime 3) Set.univ=ENNReal.ofReal 6 := by
    rw [freeTime,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
    norm_num
  have h : ((freeTime 3).prod (freeTime 3)) Set.univ=ENNReal.ofReal 36 := by
    rw [←Set.univ_prod_univ,Measure.prod_prod,hV,←ENNReal.ofReal_mul (by norm_num : 0≤(6:ℝ))]
    norm_num
  unfold freeCap
  rw [measureReal_def,h,ENNReal.toReal_ofReal (by norm_num : 0≤(36:ℝ))]
  norm_num

private theorem strictLowerRect_free_window :
    ((freeTime 3).prod (freeTime 3)) strictLowerRect=ENNReal.ofReal (1/16) := by
  have h : strictLowerRect⊆Icc (-3:ℝ) 3 ×ˢ Icc (-3:ℝ) 3 := by
    intro q hq
    have hs : q.1∈Icc (1/8:ℝ) (3/8) := hq.1
    have hu : q.2∈Icc (5/8:ℝ) (7/8) := hq.2
    exact ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,
      ⟨by linarith [hu.1],by linarith [hu.2]⟩⟩
  rw [freeTime,Measure.prod_restrict,Measure.restrict_apply strictLowerRect_meas,
    inter_eq_left.mpr h]
  exact strictLowerRect_volume

/-- Actual fixed T=3 original free-window covariance slope at zero
retarded coupling. It includes all original retained pairs. -/
theorem physicalFreeWindow_actual_slope_floor {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ t : ℝ} (prior : RateP Γ μ) (hΓ : Γ∈Icc 1 2) (ht : t∈Icc 1 2)
    (pΓ : 0<Γ := by have := hΓ.1; linarith) :
    strictLowerSlope≤∫ y,freeAction 3 (ordinaryFreeLine Γ pΓ).val y*
      ((signP y 0*signP y t)-(∫ z,signP z 0*signP z t ∂μ)) ∂μ := by
  let K := ordinaryFreeLine Γ pΓ
  let N := (freeTime 3).prod (freeTime 3)
  let X := fun y=>signP y 0*signP y t
  let m := ∫ y,X y ∂μ
  let Y := fun y=>X y-m
  let D := fun y (q : ℝ×ℝ)=>freePair K.val y q*Y y
  have hX : Measurable X := (signCoordP 0).mul (signCoordP t)
  have hY : Measurable Y := hX.sub_const m
  have hm : m=rho Γ |t| := by simpa only [m,X,sub_zero] using (freePriorPair_abs prior 0 t)
  have hmB : |m|≤1 := by rw [hm]; exact K.property.2 t
  have hYB (y : PathP) : |Y y|≤2 := by
    refine (abs_sub _ _).trans ?_
    dsimp [X]
    rw [abs_mul,signUnitP,signUnitP,one_mul]
    linarith
  have hDM : Measurable (Function.uncurry D) :=
    (freePair_meas K.property.1).mul (hY.comp measurable_fst)
  have hDI : Integrable (Function.uncurry D) (μ.prod N) :=
    (integrable_const (2:ℝ)).mono' hDM.aestronglyMeasurable
      (Eventually.of_forall fun z=>by
        rcases z with ⟨y,q⟩
        change ‖freePair K.val y q*Y y‖≤2
        rw [Real.norm_eq_abs,abs_mul,freePair_abs]
        simpa only [one_mul] using mul_le_mul (K.property.2 (q.1-q.2)) (hYB y) (abs_nonneg _) zero_le_one)
  have hXq (q : ℝ×ℝ) : Integrable (fun y=>signP y q.1*signP y q.2) μ := by
    exact (integrable_const (1:ℝ)).mono'
      ((signCoordP q.1).mul (signCoordP q.2)).aestronglyMeasurable
      (Eventually.of_forall fun y=>by rw [Real.norm_eq_abs,abs_mul,signUnitP,signUnitP,one_mul])
  have hX2 (q : ℝ×ℝ) : Integrable (fun y=>X y*(signP y q.1*signP y q.2)) μ := by
    exact (integrable_const (1:ℝ)).mono'
      (hX.mul ((signCoordP q.1).mul (signCoordP q.2))).aestronglyMeasurable
      (Eventually.of_forall fun y=>by
        unfold X
        simp only [Real.norm_eq_abs,abs_mul,signUnitP,one_mul,le_refl])
  have hFiber (q : ℝ×ℝ) :
      (∫ y,D y q ∂μ)=K.val (q.1-q.2)*freeTwoPairCov μ Γ t q.1 q.2 := by
    calc
      _ = ∫ y,K.val (q.1-q.2)*(X y*(signP y q.1*signP y q.2)-
          m*(signP y q.1*signP y q.2)) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y=>by unfold D Y freePair internalP; ring
      _ = _ := by
        rw [integral_const_mul,integral_sub (hX2 q) ((hXq q).const_mul m),
          integral_const_mul,hm,freePriorPair_abs prior,freeTwoPairCov]
  have hSlope :
      (∫ y,freeAction 3 K.val y*Y y ∂μ)=(∫ q,∫ y,D y q ∂μ ∂N)/2 := by
    calc
      _ = (∫ y,∫ q,D y q ∂N ∂μ)/2 := by
        rw [←integral_div]
        apply integral_congr_ae
        exact Eventually.of_forall fun y=>by
          change ((∫ q,freePair K.val y q ∂N)/2)*Y y=
            (∫ q,freePair K.val y q*Y y ∂N)/2
          rw [integral_mul_const]
          ring
      _ = _ := by rw [integral_integral_swap hDI]
  have ht₀ : 0≤t := by linarith [ht.1]
  have hR (q : ℝ×ℝ) :
      strictLowerRect.indicator (fun _=>strictLowerKCov) q≤∫ y,D y q ∂μ := by
    rw [hFiber]
    by_cases hq : q∈strictLowerRect
    · rw [Set.indicator_of_mem hq]
      exact freeTwoPairCov_real_rectangle prior hΓ ht hq
    · rw [Set.indicator_of_notMem hq]
      exact mul_nonneg (ordinaryFreeLine_nonneg pΓ _)
        (freeTwoPairCov_nonneg prior pΓ ht₀ _ _)
  have hi : (∫ q,strictLowerRect.indicator (fun _=>strictLowerKCov) q ∂N)≤∫ q,∫ y,D y q ∂μ ∂N :=
    integral_mono ((integrable_const _).indicator strictLowerRect_meas) hDI.integral_prod_right hR
  rw [integral_indicator_const _ strictLowerRect_meas,smul_eq_mul,measureReal_def,
    show N strictLowerRect=ENNReal.ofReal (1/16) from strictLowerRect_free_window,
    ENNReal.toReal_ofReal (by norm_num : 0≤(1/16:ℝ))] at hi
  change _≤∫ y,freeAction 3 K.val y*Y y ∂μ
  rw [hSlope,strictLowerSlope]
  linarith

/-- The actual original free-window update gains one fixed strictly
positive amount above the actual free propagator, uniformly on the lag
interval [1,2] and the rate interval [1,2]. -/
theorem physicalFreeWindow_strict_above_free {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ t : ℝ} (prior : RateP Γ μ) (hΓ : Γ∈Icc 1 2) (ht : t∈Icc 1 2)
    (pΓ : 0<Γ := by have := hΓ.1; linarith) :
    rho Γ |t| +strictLowerBump≤
      freeResponse μ 3 (ordinaryFreeLine Γ pΓ).val (fun y=>signP y 0*signP y t) := by
  let K := ordinaryFreeLine Γ pΓ
  let A := freeAction 3 K.val
  let X := fun y=>signP y 0*signP y t
  let lam := strictLowerSlope/1296
  have h := strictLower_constants
  have hLam : lam∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg h.1.le (by norm_num),by dsimp [lam]; linarith [h.2.1]⟩
  let L : ColdIterBath := ⟨fun t=>lam*K.val t,K.property.1.const_mul lam,fun u=>by
    rw [abs_mul,abs_of_nonneg hLam.1]
    exact mul_le_one₀ hLam.2 (abs_nonneg _) (K.property.2 _)⟩
  have hAB (y : PathP) : |A y|≤18 := by
    rw [←freeCap_three_one]
    exact freeAction_bound K.property.2 3 y
  have hSlope := physicalFreeWindow_actual_slope_floor prior hΓ ht pΓ
  have hg := normalized_positive_small_tilt (μ:=μ) (A:=A) (X:=X)
    (freeAction_meas K.property.1 3) ((signCoordP 0).mul (signCoordP t))
    hAB (fun y=>by unfold X; rw [abs_mul,signUnitP,signUnitP,one_mul])
    h.1 h.2.1 hSlope
  change (∫ y,X y ∂μ)+strictLowerBump≤ratioP μ (fun y=>Real.exp (lam*A y)) X at hg
  have hA (y : PathP) : freeAction 3 L.val y=lam*A y := by
    let N := (freeTime 3).prod (freeTime 3)
    change (∫ q,freePair L.val y q ∂N)/2=lam*((∫ q,freePair K.val y q ∂N)/2)
    have e (q : ℝ×ℝ) : freePair L.val y q=lam*freePair K.val y q := by
      unfold freePair internalP
      change signP y q.1*(lam*K.val (q.1-q.2))*signP y q.2=_
      ring
    simp_rw [e,integral_const_mul]
    ring
  have he : (∫ y,X y ∂μ)=rho Γ |t| := by
    simpa only [X,sub_zero] using (freePriorPair_abs prior 0 t)
  rw [he] at hg
  have hm := physicalFreeWindow_pair_mono μ prior pΓ
    (show (0:ℝ)∈Icc (-3) 3 by norm_num)
    (show t∈Icc (-3) 3 from ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    (K:=L) (L:=K)
    (fun t=>mul_nonneg hLam.1 (ordinaryFreeLine_nonneg pΓ t))
    (fun t=>mul_le_of_le_one_left (ordinaryFreeLine_nonneg pΓ t) hLam.2)
  refine hg.trans ?_
  have hw : freeWeight 3 L.val=(fun y=>Real.exp (lam*A y)) :=
    funext fun y=>congrArg Real.exp (hA y)
  simpa only [freeResponse,hw,X] using hm

end SKCold
end
#print axioms SKCold.strictLower_constants
#print axioms SKCold.physicalFreeWindow_actual_slope_floor
#print axioms SKCold.physicalFreeWindow_strict_above_free
