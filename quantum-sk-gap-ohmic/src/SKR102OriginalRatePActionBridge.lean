module

public import SKOriginalCommonRatePRing
public import SKR102OriginalSameBasePressure
public import SKR102OrderedLeftRecovery

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Marked
open scoped RealInnerProductSpace ENNReal
namespace SK
open SKCold SK.PhysicalRenewal.Mehl

/-- Only the finite chronological normalization is delegated to the
common calendar equivalence. The comparison below is at the true
normalized original two-pin Gibbs law, not at a newly chosen trial. -/
structure OriginalFreeClockNormalization (Γ β : ℝ) where
  path : History 1→PathP
  meas : Measurable path
  map : (freeLoops 1 Γ β).map path=originalUncenteredLoopPrior Γ β
  pairs : ∀ᵐ p ∂freeLoops 1 Γ β,
    ∀ t∈Icc (0:ℝ) β,∀ u∈Icc (0:ℝ) β,spin p 0 t*spin p 0 u=signP (path p) t*signP (path p) u

private theorem original_clock_scale (β : ℝ) (hb : 0<β) :
    clock.map (fun x : ℝ=>β*x)=
      ENNReal.ofReal (β⁻¹) • volume.restrict (Icc (0:ℝ) β) := by
  have hm : Measurable (fun x : ℝ=>β*x) := measurable_const.mul measurable_id
  have pre : (fun x : ℝ=>β*x)⁻¹' Ioc (0:ℝ) β=Ioc (0:ℝ) 1 := by
    ext x
    change (0<β*x ∧ β*x≤β) ↔ 0<x ∧ x≤1
    have e₁ : 0<β*x ↔ 0<x := by
      simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hb : β*0<β*x ↔ 0<x)
    have e₂ : β*x≤β ↔ x≤1 := by
      simpa only [mul_one] using (mul_le_mul_iff_right₀ hb : β*x≤β*1 ↔ x≤1)
    exact and_congr e₁ e₂
  unfold clock
  rw [←pre,←Measure.restrict_map hm measurableSet_Ioc,Real.map_volume_mul_left hb.ne',
    Measure.restrict_smul,abs_of_nonneg (inv_nonneg.mpr hb.le),restrict_Ioc_eq_restrict_Icc]

private theorem original_clock2_scale (β : ℝ) (hb : 0<β) :
    clock2.map (Prod.map (fun x : ℝ=>β*x) (fun x : ℝ=>β*x))=
      (ENNReal.ofReal (β⁻¹)*ENNReal.ofReal (β⁻¹)) •
        (volume.restrict (Icc (0:ℝ) β)).prod (volume.restrict (Icc (0:ℝ) β)) := by
  let T (x : ℝ) := β*x
  change (clock.prod clock).map (Prod.map T T)=_
  have mt : Measurable T := measurable_const.mul measurable_id
  have hT : clock.map T=ENNReal.ofReal (β⁻¹) • volume.restrict (Icc (0:ℝ) β) :=
    original_clock_scale β hb
  rw [←Measure.map_prod_map clock clock mt mt,hT,Measure.prod_smul_left,
    Measure.prod_smul_right,smul_smul]

/-- The precise β²/2 normalized Marked dyad coefficient is the
ordinary-time double integral with one factor 1/2, after the checked
real-time change of variables. The signed mark product, not a square
of time averages, is preserved. -/
theorem original_marked_stationary_action_to_clock
    {Γ β : ℝ} (hb : 0<β) (norm : OriginalFreeClockNormalization Γ β)
    {c : ℝ→ℝ} (mc : Measurable c) (ec : Function.Even c)
    {D : Kern} (hD : r102CircleDyad β c =ᵐ[clock2] D) :
    ∀ᵐ p ∂freeLoops 1 Γ β,
      localMark β (ringField β 1 D) p=originalUncenteredSpinAction β c (norm.path p) := by
  filter_upwards [norm.pairs] with p hPair
  let y := norm.path p
  let T (v : ℝ) := β*v
  let F (v : ℝ×ℝ) := signP y v.1*c (v.2-v.1)*signP y v.2
  let A := volume.restrict (Icc (0:ℝ) β)
  have mt : Measurable T := measurable_const.mul measurable_id
  have mf : Measurable F := (((signMeasP y).comp measurable_fst).mul
    (mc.comp (measurable_snd.sub measurable_fst))).mul ((signMeasP y).comp measurable_snd)
  have hv : (fun v=>D v*crossQ β p p v) =ᵐ[clock2] (fun v=>F (Prod.map T T v)) := by
    filter_upwards [hD,ae_clock] with v hd vb
    have hi := hPair (β*v.1) (clock_duration hb vb.1) (β*v.2) (clock_duration hb vb.2)
    have hs : crossQ β p p v=spin p 0 (β*v.1)*spin p 0 (β*v.2) := by
      simp [crossQ,overlap,spin]
    rw [←hd,hs,hi]
    have hc := ec (β*v.1-β*v.2)
    rw [show -(β*v.1-β*v.2)=β*v.2-β*v.1 by ring] at hc
    unfold F T r102CircleDyad
    rw [Prod.map_fst,Prod.map_snd,mul_sub,←hc]
    ring
  have hinner : inner ℝ D (Qblock β p)=∫ v,F (Prod.map T T v) ∂clock2 := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(cross_mem β p p).coeFn_toLp,hv] with v av bv
    change (Qblock β p) v=crossQ β p p v at av
    rw [Real.inner_apply,av]
    exact bv
  have hScale : (∫ v,F (Prod.map T T v) ∂clock2)=(β⁻¹*β⁻¹)*(∫ v,F v ∂A.prod A) := by
    rw [←integral_map (mt.prodMap mt).aemeasurable mf.aestronglyMeasurable,
      original_clock2_scale β hb,integral_smul_measure,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hb.le)]
  rw [localMark,Nat.cast_one,one_mul,ringField,real_inner_smul_left,hinner,hScale]
  change (2*circleScale β 1)*((β⁻¹*β⁻¹)*(∫ v,F v ∂A.prod A))=
    (∫ v,F v ∂A.prod A)/2
  unfold circleScale
  field_simp
  ring

/-- Exact original normalized pair covariance transported from the
chronological History loop to the common real physical clock, then
translated by half a period. No clock stationarity, positivity,
or RateP verification is hidden in this normalization step. -/
theorem original_marked_stationary_pair_to_clock
    {Γ β : ℝ} (hb : 0<β) (norm : OriginalFreeClockNormalization Γ β)
    {c : ℝ→ℝ} (mc : Measurable c) (ec : Function.Even c)
    {D : Kern} (hD : r102CircleDyad β c =ᵐ[clock2] D)
    {a b : ℝ} (ha : a∈Icc (0:ℝ) 1) (hbb : b∈Icc (0:ℝ) 1) :
    r102RingCov Γ β (ringField β 1 D) (a,b)=
      freeResponse (physicalLoopPrior (originalCenteredClockMeasure Γ β) β) (β/2) c
        (fun y=>signP y (β*a-β/2)*signP y (β*b-β/2)) := by
  let μ := freeLoops 1 Γ β
  let U := originalUncenteredLoopPrior Γ β
  let V := translateTape (β/2)
  let W := fun y=>Real.exp (originalUncenteredSpinAction β c y)
  let R := fun y=>signP y (β*a)*signP y (β*b)
  let S := fun y=>signP y (β*a-β/2)*signP y (β*b-β/2)
  have hW : Measurable W := Real.measurable_exp.comp (originalUncenteredSpinAction_measurable β mc)
  have hR : Measurable R := (signCoordP _).mul (signCoordP _)
  have hS : Measurable S := (signCoordP _).mul (signCoordP _)
  have h1 : r102RingCov Γ β (ringField β 1 D) (a,b)=ratioP U W R := by
    unfold r102RingCov expoE
    change (∫ p,Real.exp (localMark β (ringField β 1 D) p)*crossQ β p p (a,b) ∂μ) /
      (∫ p,Real.exp (localMark β (ringField β 1 D) p) ∂μ) = _
    unfold ratioP
    have hMap : μ.map norm.path=U := norm.map
    have hh : Measurable (fun y=>W y*R y) := hW.mul hR
    rw [←hMap,integral_map norm.meas.aemeasurable hh.aestronglyMeasurable,
      integral_map norm.meas.aemeasurable hW.aestronglyMeasurable]
    have e := original_marked_stationary_action_to_clock hb norm mc ec hD
    congr 1
    · apply integral_congr_ae
      filter_upwards [e,norm.pairs] with p hp hPair
      have h := hPair (β*a) (clock_duration hb ha) (β*b) (clock_duration hb hbb)
      have hs : crossQ β p p (a,b)=spin p 0 (β*a)*spin p 0 (β*b) := by
        simp [crossQ,overlap,spin]
      rw [hp,hs,h]
    · exact integral_congr_ae (e.mono fun _ hp=>congrArg Real.exp hp)
  rw [h1,←original_uncentered_loop_to_centered Γ β]
  change ratioP U W R=ratioP (U.map V) (freeWeight (β/2) c) S
  have hFW : Measurable (freeWeight (β/2) c) := Real.measurable_exp.comp (freeAction_meas mc _)
  have hObs (y : PathP) : S (V y)=R y := by
    unfold S V R
    simp [translateTape_sign]
  have hAct (y : PathP) : freeWeight (β/2) c (V y)=W y :=
    congrArg Real.exp (original_clock_action_exact_centering β mc ec y)
  unfold ratioP
  have hV : Measurable V := translateTape_meas _
  have hf : Measurable (fun y=>freeWeight (β/2) c y*S y) := hFW.mul hS
  rw [integral_map hV.aemeasurable hf.aestronglyMeasurable,
    integral_map hV.aemeasurable hFW.aestronglyMeasurable]
  simp_rw [hAct,hObs]

end SK

#print axioms SK.original_marked_stationary_action_to_clock
#print axioms SK.original_marked_stationary_pair_to_clock
