module

public import SKR102OriginalFourierStationarity
public import SKR102IntervalOscillatorModulation
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section


noncomputable section
open MeasureTheory Filter Set Micro WardSpectral AddCircle
open scoped Topology RealInnerProductSpace
namespace SK

local instance r102CirclePositiveRow : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- A folded oscillator as a continuous function of the literal unit-circle
lag, using the unique unsigned shorter arc. -/
def r102CircleFolded (β w : ℝ) (z : R102UnitCircle) := thermal β (β*‖z‖) w

theorem r102_circle_folded_cont (β w : ℝ) : Continuous (r102CircleFolded β w) := by
  unfold r102CircleFolded thermal
  fun_prop (disch := positivity)

theorem r102_circle_folded_neg (β w : ℝ) (z : R102UnitCircle) :
    r102CircleFolded β w (-z) = r102CircleFolded β w z := by
  simp [r102CircleFolded]

private theorem r102_thermal_reverse (β t w : ℝ) :
    thermal β (β-t) w=thermal β t w := by
  simp only [thermal,sub_sub_cancel,add_comm]

private theorem r102_circle_folded_short (β w : ℝ) {d : ℝ} (hd : |d| ≤ 1/2) :
    r102CircleFolded β w (d:R102UnitCircle) = thermal β (β*|d|) w := by
  unfold r102CircleFolded
  rw [(AddCircle.norm_coe_eq_abs_iff (1:ℝ) (by norm_num)).mpr (by simpa using hd)]

theorem r102_circle_folded_unsigned (β w : ℝ) {d : ℝ} (hd : |d| ≤ 1) :
    r102CircleFolded β w (d:R102UnitCircle) = thermal β (β*|d|) w := by
  have hA : (↑|d| : R102UnitCircle) = (d : R102UnitCircle) ∨
      (↑|d| : R102UnitCircle) = -(d : R102UnitCircle) := by
    rcases le_total 0 d with h|h
    · exact Or.inl (by rw [abs_of_nonneg h])
    · exact Or.inr (by rw [abs_of_nonpos h,AddCircle.coe_neg])
  have ho : r102CircleFolded β w ((|d|:ℝ):R102UnitCircle) =
     r102CircleFolded β w (d:R102UnitCircle) := by
    rcases hA with h|h
    · rw [h]
    · rw [h,r102_circle_folded_neg]
  rw [←ho]
  by_cases h : |d|≤1/2
  · rw [r102_circle_folded_short β w (d:=|d|) (by simpa using h),abs_abs]
  · have hh : |(|d|-1)|≤(1:ℝ)/2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hd)]
      linarith
    have hco : ((↑(|d|-1) : R102UnitCircle))=(↑|d| : R102UnitCircle) := by
      have h := AddCircle.coe_add_period (1:ℝ) (|d|-1)
      simpa only [sub_add_cancel] using h.symm
    rw [←hco,r102_circle_folded_short β w hh,abs_of_nonpos (sub_nonpos.mpr hd)]
    rw [show β*(-(|d|-1))=β-β*|d| by ring,r102_thermal_reverse]

theorem r102_scalar_clock_to_haar (F : R102UnitCircle→ℝ) :
    (∫ t,F (t:R102UnitCircle) ∂clock) = ∫ t,F t ∂haarAddCircle := by
  rw [clock,integral_haarAddCircle,inv_one,one_smul]
  simpa only [zero_add] using (AddCircle.integral_preimage (T:=(1:ℝ)) (0:ℝ) F)

private theorem r102_clock_row_on_interval
    (R : ℝ→ℝ) (hR : Continuous R)
    (h : ∀ b∈Icc (0:ℝ) 1, (∫ t,r102IntervalModulation 0 b t * R t ∂clock)=0) :
    ∀ x∈Icc (0:ℝ) 1,R x = ∫ t,R t ∂clock := by
  let c := ∫ t,R t ∂clock
  have hRi : Integrable R clock := by
    rw [clock]
    exact hR.integrableOn_Ioc
  have hF (b : ℝ) (hb : b∈Icc (0:ℝ) 1) : (∫ t in 0..b,R t)=b*c := by
    have hi : Integrable (fun t=>(Ioc 0 b).indicator (fun _=>(1:ℝ)) t*R t) clock := by
      have e : (fun t=>(Ioc 0 b).indicator (fun _=>(1:ℝ)) t*R t)=(Ioc 0 b).indicator R := by
        funext t
        by_cases ht : t∈Ioc (0:ℝ) b
        · rw [indicator_of_mem ht,indicator_of_mem ht,one_mul]
        · rw [indicator_of_notMem ht,indicator_of_notMem ht,zero_mul]
      rw [e]
      exact hRi.indicator measurableSet_Ioc
    have hh := h b hb
    unfold r102IntervalModulation at hh
    simp only [sub_zero,sub_mul] at hh
    rw [integral_sub hi (hRi.const_mul b),integral_const_mul] at hh
    have hh' : (∫ t in Ioc (0:ℝ) b,R t ∂clock)=b*c := by
      calc
        _ = ∫ t,(Ioc 0 b).indicator (fun _=>(1:ℝ)) t*R t ∂clock := by
          rw [←integral_indicator measurableSet_Ioc]
          apply integral_congr_ae
          exact ae_of_all _ (fun t=>by
            change (Ioc 0 b).indicator R t = (Ioc 0 b).indicator (fun _=>(1:ℝ)) t*R t
            by_cases ht : t∈Ioc (0:ℝ) b
            · rw [indicator_of_mem ht,indicator_of_mem ht,one_mul]
            · rw [indicator_of_notMem ht,indicator_of_notMem ht,zero_mul])
        _ = b*c := sub_eq_zero.mp hh
    rw [clock,Measure.restrict_restrict_of_subset (Ioc_subset_Ioc le_rfl hb.2)] at hh'
    exact (intervalIntegral.integral_of_le hb.1).trans hh'
  have hIoo : Ioo (0:ℝ) 1 ⊆ {x|R x=c} := by
    intro x hx
    have hL := intervalIntegral.integral_hasDerivAt_right (hR.intervalIntegrable 0 x)
      hR.aestronglyMeasurable.stronglyMeasurableAtFilter hR.continuousAt
    have hM := (hasDerivAt_id' x).mul_const c
    have he : (fun u=>∫ t in 0..u,R t) =ᶠ[𝓝 x] (fun u=>u*c) := by
      have nh : ∀ᶠ u in 𝓝 x,u∈Ioo (0:ℝ) 1 := Ioo_mem_nhds hx.1 hx.2
      exact nh.mono (fun u hu=>hF u (Ioo_subset_Icc_self hu))
    have hc : HasDerivAt (fun u=>∫ t in 0..u,R t) c x := by
      have hM' : HasDerivAt (fun u=>u*c) c x := by simpa using hM
      exact hM'.congr_of_eventuallyEq he
    exact hL.unique hc
  have hclosure := closure_minimal hIoo (isClosed_eq hR continuous_const)
  rw [closure_Ioo zero_ne_one] at hclosure
  exact hclosure

/-- Phase row extraction: on the actual normalized unit clock, testing
both endpoints by centered interval indicators forces every oscillator
weighted row to be constant. All factors and the true optimizer's
representative occur under the same product clock. -/
theorem r102_ring_row_constant_of_actual_interval_orthogonality
    {β a w : ℝ} (hb : 0<β) (ha : 0<a) (hw : 0<w)
    {Y : Kern} (H : C(R102UnitCircle×R102UnitCircle,ℝ))
    (hY : (fun v : ℝ×ℝ=>H ((v.1:R102UnitCircle),(v.2:R102UnitCircle)))=ᵐ[clock2] Y)
    (hsym : ∀ s t,H (s,t)=H (t,s))
    (h : ∀ b∈Icc (0:ℝ) 1, inner ℝ Y
      (r102OscModLinear hb a w (r102IntervalModulation 0 b) (r102_interval_modulation_tame 0 b))=0) :
    ∀ s : R102UnitCircle,
      (∫ v,H (s,s+v)*r102CircleFolded β w v ∂haarAddCircle) =
        ∫ v,H (0,v)*r102CircleFolded β w v ∂haarAddCircle := by
  let P : C(R102UnitCircle×R102UnitCircle,ℝ) :=
    ⟨fun v=>H v*r102CircleFolded β w (v.2-v.1),
      H.continuous.mul ((r102_circle_folded_cont β w).comp (continuous_snd.sub continuous_fst))⟩
  let A := fun v : ℝ×ℝ=>P ((v.1:R102UnitCircle),(v.2:R102UnitCircle))
  let R := fun s : ℝ=>∫ t,A (s,t) ∂clock
  have cA : Continuous A := P.continuous.comp
    (((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_snd))
  have bA (v : ℝ×ℝ) : ‖A v‖≤‖P‖ := ContinuousMap.norm_coe_le_norm _ _
  have tA : Tame A := ⟨cA.measurable,‖P‖,fun v=>by simpa [Real.norm_eq_abs] using bA v⟩
  have cR : Continuous R := MeasureTheory.continuous_of_dominated
    (fun s=>(cA.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun s=>ae_of_all _ (fun t=>bA (s,t))) (integrable_const ‖P‖)
    (ae_of_all _ (fun t=>cA.comp (continuous_id.prodMk continuous_const)))
  have symA (v : ℝ×ℝ) : A v.swap=A v := by
    change H ((v.2:R102UnitCircle),(v.1:R102UnitCircle))*r102CircleFolded β w
      ((v.1:R102UnitCircle)-(v.2:R102UnitCircle))=_
    rw [hsym,show (v.1:R102UnitCircle)-(v.2:R102UnitCircle) =
      -((v.2:R102UnitCircle)-(v.1:R102UnitCircle)) by abel,r102_circle_folded_neg]
    rfl
  have hr (b : ℝ) (hB : b∈Icc (0:ℝ) 1) :
      (∫ s,r102IntervalModulation 0 b s*R s ∂clock)=0 := by
    let f := r102IntervalModulation 0 b
    let tf := r102_interval_modulation_tame 0 b
    let L := r102OscModLinear hb a w f tf
    let F := fun v : ℝ×ℝ=>f v.1*A v
    let G := fun v : ℝ×ℝ=>f v.2*A v
    have hF : Integrable F clock2 := tame_int
      (tame_mul (pair_tame tf measurable_fst) tA)
    have hG : Integrable G clock2 := tame_int
      (tame_mul (pair_tame tf measurable_snd) tA)
    have Hswap : (∫ v,G v ∂clock2)=(∫ v,F v ∂clock2) := by
      rw [← integral_prod_swap G]
      apply integral_congr_ae
      exact ae_of_all _ (fun v=>by change f v.1*A v.swap=f v.1*A v; rw [symA])
    have zz : inner ℝ Y L = a*((∫ v,F v ∂clock2)+(∫ v,G v ∂clock2)) := by
      rw [L2.inner_def,←integral_add hF hG,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_clock,hY,r102_original_modulated_probe_linear_ae hb a w f tf]
        with v hv hy hl
      have hh : |v.2-v.1|≤1 := abs_le.mpr ⟨by linarith [hv.1.2,hv.2.1],by linarith [hv.1.1,hv.2.2]⟩
      have e : r102CircleFolded β w ((v.2:R102UnitCircle)-(v.1:R102UnitCircle))=
          oscillator β w v := by
        rw [←AddCircle.coe_sub,r102_circle_folded_unsigned β w hh,oscillator,abs_of_pos hw,
          ←mul_sub,abs_mul,abs_of_pos hb,abs_sub_comm]
      rw [Real.inner_apply,←hy,show L v=_ from hl]
      change _=a*(f v.1*(H _ *r102CircleFolded β w
        ((v.2:R102UnitCircle)-(v.1:R102UnitCircle)))+
        f v.2*(H _ *r102CircleFolded β w ((v.2:R102UnitCircle)-(v.1:R102UnitCircle))))
      rw [e]
      ring
    rw [Hswap,h b hB] at zz
    have z := (mul_eq_zero.mp zz.symm).resolve_left ha.ne'
    have z0 : ∫ v,F v ∂clock2=0 := by linarith
    rw [integral_prod F hF] at z0
    simp only [F,integral_const_mul,R] at z0 ⊢
    exact z0
  have constR := r102_clock_row_on_interval R cR hr
  have re (s : ℝ) :
      R s = ∫ v,H ((s:R102UnitCircle),(s:R102UnitCircle)+v)*r102CircleFolded β w v ∂haarAddCircle := by
    let J := fun t : R102UnitCircle=>P ((s:R102UnitCircle),t)
    change (∫ t,J (t:R102UnitCircle) ∂clock)=_
    rw [r102_scalar_clock_to_haar J,← integral_add_left_eq_self (f:=J) (s:R102UnitCircle)]
    apply integral_congr_ae
    exact ae_of_all _ (fun v=>by
      change H ((s:R102UnitCircle),(s:R102UnitCircle)+v)*r102CircleFolded β w
        ((s:R102UnitCircle)+v-(s:R102UnitCircle))=_
      rw [add_sub_cancel_left])
  intro s
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective s
  let y := Int.fract x
  have hys : (y:R102UnitCircle)=s := by simpa [y,AddCircle.coe_fract] using hx
  have hy : y∈Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  rw [←hys,←re y]
  -- The reference row at zero has the same exact constant.
  have h0 := re 0
  simp only [AddCircle.coe_zero,zero_add] at h0
  rw [←h0,constR y hy,constR 0 (by constructor <;> norm_num)]

#print axioms SK.r102_circle_folded_unsigned
#print axioms SK.r102_ring_row_constant_of_actual_interval_orthogonality
end SK

