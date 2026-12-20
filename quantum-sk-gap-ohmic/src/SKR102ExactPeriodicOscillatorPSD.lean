module

public import SKClockCone
public import SKOscillator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section


noncomputable section
open Filter MeasureTheory Set WardSpectral Micro
open scoped Topology RealInnerProductSpace
namespace SK

/-- Periodized causal exponential on the unit clock. The max only
extends the bounded function off the physical clock, where it is not
used. Its Gram matrix yields the exact normalized thermal probe. -/
private def oscFeature (a x s : ℝ) :=
  Real.exp (-a*max 0 (if s≤x then x-s else x-s+1))

private theorem osc_feature_meas (a : ℝ) :
    Measurable (fun v : ℝ×ℝ=>oscFeature a v.1 v.2) := by
  unfold oscFeature
  exact (measurable_const.mul (measurable_const.max
    (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (measurable_fst.sub measurable_snd)
      ((measurable_fst.sub measurable_snd).add_const 1)))).exp

private theorem osc_feature_bound {a : ℝ} (ha : 0≤a) (x s : ℝ) :
    ‖oscFeature a x s‖≤1 := by
  unfold oscFeature
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (le_max_left _ _))

private theorem osc_feature_interval {a : ℝ} (ha : 0≤a) (x y : ℝ) {l r : ℝ} (hlr : l≤r) :
    IntervalIntegrable (fun s=>oscFeature a x s*oscFeature a y s) volume l r := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlr]
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc l r)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  apply Integrable.of_bound (((osc_feature_meas a).comp (measurable_const.prodMk measurable_id)).mul
    ((osc_feature_meas a).comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable 1
  exact ae_of_all _ (fun s=>by
    change ‖oscFeature a x s*oscFeature a y s‖≤1
    rw [norm_mul]
    exact mul_le_one₀ (osc_feature_bound ha x s) (norm_nonneg _) (osc_feature_bound ha y s))

private theorem osc_exp_integral {a : ℝ} (ha : 0<a) (c l r : ℝ) :
    (∫ s in l..r,Real.exp (-a*(c-2*s))) =
      (Real.exp (-a*(c-2*r))-Real.exp (-a*(c-2*l)))/(2*a) := by
  have h (s : ℝ) : HasDerivAt (fun s=>Real.exp (-a*(c-2*s))/(2*a))
      (Real.exp (-a*(c-2*s))) s := by
    have der : HasDerivAt (fun t=>Real.exp (-a*(c-2*t))/(2*a))
        (Real.exp (-a*(c-2*s))*(-a*(0-2*1))/(2*a)) s :=
      (((hasDerivAt_const s c).sub ((hasDerivAt_id' s).const_mul 2)).const_mul (-a)).exp.div_const (2*a)
    rw [show -a*(0-2*1)=2*a by ring,mul_div_cancel_right₀ _ (by positivity)] at der
    exact der
  have con : Continuous (fun s : ℝ=>Real.exp (-a*(c-2*s))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>h s) (con.intervalIntegrable l r)]
  ring

private theorem osc_feature_gram_sorted {a x y : ℝ} (ha : 0<a)
    (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (h : y≤x) :
    (∫ s,oscFeature a x s*oscFeature a y s ∂clock) =
      (1-Real.exp (-a))*(Real.exp (-a*(x-y))+Real.exp (-a*(1-(x-y))))/(2*a) := by
  let f := fun s=>oscFeature a x s*oscFeature a y s
  have e0 : (∫ s in 0..y,f s)=(∫ s in 0..y,Real.exp (-a*(x+y-2*s))) := by
    rw [intervalIntegral.integral_of_le hy.1,intervalIntegral.integral_of_le hy.1]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    simp only [f,oscFeature,if_pos (hs.2.trans h),if_pos hs.2,
      max_eq_right (sub_nonneg.mpr (hs.2.trans h)),max_eq_right (sub_nonneg.mpr hs.2),
      ←Real.exp_add]
    congr 1
    ring
  have e1 : (∫ s in y..x,f s)=(∫ s in y..x,Real.exp (-a*(x+y+1-2*s))) := by
    rw [intervalIntegral.integral_of_le h,intervalIntegral.integral_of_le h]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have h0 : 0≤y-s+1 := by linarith [hy.1,hs.2,hx.2]
    simp only [f,oscFeature,if_pos hs.2,if_neg (not_le.mpr hs.1),
      max_eq_right (sub_nonneg.mpr hs.2),max_eq_right h0,←Real.exp_add]
    congr 1
    ring
  have e2 : (∫ s in x..1,f s)=(∫ s in x..1,Real.exp (-a*(x+y+2-2*s))) := by
    rw [intervalIntegral.integral_of_le hx.2,intervalIntegral.integral_of_le hx.2]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have h0 : 0≤x-s+1 := by linarith [hx.1,hs.2]
    have h1 : 0≤y-s+1 := by linarith [hy.1,hs.2]
    simp only [f,oscFeature,if_neg (not_le.mpr hs.1),if_neg (not_le.mpr (h.trans_lt hs.1)),
      max_eq_right h0,max_eq_right h1,←Real.exp_add]
    congr 1
    ring
  change (∫ s,f s ∂clock)=_
  rw [clock,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  rw [←intervalIntegral.integral_add_adjacent_intervals
    ((osc_feature_interval ha.le x y hy.1).trans (osc_feature_interval ha.le x y h))
    (osc_feature_interval ha.le x y hx.2),
    ←intervalIntegral.integral_add_adjacent_intervals
      (osc_feature_interval ha.le x y hy.1) (osc_feature_interval ha.le x y h),e0,e1,e2]
  simp_rw [osc_exp_integral ha]
  rw [show x+y-2*y=x-y by ring,show x+y-2*0=x+y by ring,
    show x+y+1-2*x=1-(x-y) by ring,show x+y+2-2*1=x+y by ring,
    show Real.exp (-a*(x+y+1-2*y))=Real.exp (-a)*Real.exp (-a*(x-y)) by
      rw [←Real.exp_add];congr 1;ring,
    show Real.exp (-a*(x+y+2-2*x))=Real.exp (-a)*Real.exp (-a*(1-(x-y))) by
      rw [←Real.exp_add];congr 1;ring]
  ring

private theorem osc_feature_gram {a x y : ℝ} (ha : 0<a)
    (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) :
    (∫ s,oscFeature a x s*oscFeature a y s ∂clock) =
      (1-Real.exp (-a))*(Real.exp (-a*|x-y|)+Real.exp (-a*(1-|x-y|)))/(2*a) := by
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),osc_feature_gram_sorted ha hx hy h]
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),←osc_feature_gram_sorted ha hy hx h]
    simp only [mul_comm]

private theorem osc_probe_pairing {β : ℝ} (hb : 0<β) (w : ℝ) (u v : ClockVector) :
    inner ℝ (clockRank u v) (probeMark hb w)=
      ∫ p,u p.1*v p.2*oscillator β w p ∂clock2 := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(separated_mem u v).coeFn_toLp,(osc_mem hb w).coeFn_toLp] with p hu hv
  simp only [Real.inner_apply,clockRank,probeMark,hu,hv,separableTest]

/-- Global clock positivity of the literal original thermal oscillator
probe, preserving the exact β and w normalization. The representation
is a Gram on the whole periodic clock, not half-reflection positivity. -/
theorem r102_original_positive_oscillator_clock {β w : ℝ} (hb : 0<β) (hw : 0<w) :
    positiveClock (probeMark hb w) := by
  constructor
  · intro u v
    rw [osc_probe_pairing hb,osc_probe_pairing hb,
      ←integral_prod_swap (fun p : ℝ×ℝ=>v p.1*u p.2*oscillator β w p)]
    apply integral_congr_ae
    exact ae_of_all _ fun p=>by
      change u p.1*v p.2*oscillator β w p=v p.2*u p.1*oscillator β w p.swap
      rw [mul_comm (v p.2),oscillator,oscillator]
      simp only [Prod.fst_swap,Prod.snd_swap,abs_sub_comm]
  · intro u
    rw [osc_probe_pairing hb]
    let a := β*w
    let c := (1-Real.exp (-a))*(1+Real.exp (-a))/(2*a)
    have ha : 0<a := mul_pos hb hw
    have hc : 0<c := div_pos (mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha)))
      (by positivity)) (by positivity)
    let G := oscFeature a
    have gram (p : ℝ×ℝ) (hp : p.1∈Icc (0:ℝ) 1 ∧ p.2∈Icc (0:ℝ) 1) :
        (∫ s,G p.1 s*G p.2 s ∂clock)=c*oscillator β w p := by
      change (∫ s,oscFeature a p.1 s*oscFeature a p.2 s ∂clock)=_
      rw [osc_feature_gram ha hp.1 hp.2,oscillator,abs_of_pos hw,←mul_sub,abs_mul,abs_of_pos hb]
      unfold thermal c a
      rw [show -(β*|p.1-p.2|)*w= -(β*w)*|p.1-p.2| by ring,
        show -(β-β*|p.1-p.2|)*w= -(β*w)*(1-|p.1-p.2|) by ring]
      field_simp (disch := positivity)
    let F := fun z : (ℝ×ℝ)×ℝ=>u z.1.1*u z.1.2*(G z.1.1 z.2*G z.1.2 z.2)
    have mu : Measurable (u : ℝ→ℝ) := (Lp.stronglyMeasurable u).measurable
    have iU : Integrable (u : ℝ→ℝ) clock := (Lp.memLp u).integrable (by norm_num)
    have mG := osc_feature_meas a
    have mF : Measurable F :=
      (((mu.comp measurable_fst.fst).mul (mu.comp measurable_fst.snd))).mul
        ((mG.comp (measurable_fst.fst.prodMk measurable_snd)).mul
          (mG.comp (measurable_fst.snd.prodMk measurable_snd)))
    have iF : Integrable F (clock2.prod clock) := by
      apply ((iU.norm.mul_prod iU.norm).comp_fst clock).mono' mF.aestronglyMeasurable
      exact ae_of_all _ fun z=>by
        change ‖u z.1.1*u z.1.2*(G z.1.1 z.2*G z.1.2 z.2)‖≤‖u z.1.1‖*‖u z.1.2‖
        simp only [norm_mul]
        exact mul_le_of_le_one_right (by positivity) (mul_le_one₀
          (osc_feature_bound ha.le _ _) (norm_nonneg _) (osc_feature_bound ha.le _ _))
    have iRow (s : ℝ) : Integrable (fun t=>u t*G t s) clock := by
      apply iU.norm.mono' ((mu.mul (mG.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
      exact ae_of_all _ (fun t=>by
        change ‖u t*G t s‖≤‖u t‖
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (osc_feature_bound ha.le t s))
    have first : (∫ z,F z ∂clock2.prod clock)=
        c*(∫ p,u p.1*u p.2*oscillator β w p ∂clock2) := by
      rw [integral_prod F iF,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ae_clock] with p hp
      change (∫ s,u p.1*u p.2*(G p.1 s*G p.2 s) ∂clock)=_
      rw [integral_const_mul,gram p hp]
      ring
    have last : (∫ z,F z ∂clock2.prod clock)=
        ∫ s,(∫ t,u t*G t s ∂clock)^2 ∂clock := by
      rw [integral_prod_symm F iF]
      apply integral_congr_ae
      exact ae_of_all _ fun s=>by
        have e (p : ℝ×ℝ) : F (p,s)=(u p.1*G p.1 s)*(u p.2*G p.2 s) := by unfold F;ring
        simp_rw [e]
        rw [integral_prod_mul (μ:=clock) (ν:=clock) (fun t=>u t*G t s) (fun t=>u t*G t s),pow_two]
    have nonneg : 0≤∫ s,(∫ t,u t*G t s ∂clock)^2 ∂clock := integral_nonneg fun _=>sq_nonneg _
    rw [←last,first] at nonneg
    exact nonneg_of_mul_nonneg_right nonneg hc

#print axioms r102_original_positive_oscillator_clock
end SK
