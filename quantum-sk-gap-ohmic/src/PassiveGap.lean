module
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FunProp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-! The passive inequality holds including conditional zeros. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter
namespace Passive

def Removes (α : ℝ) (S a : ℂ) : Prop :=
  a = 0 ∨ ∃ p : ℂ, p ≠ 0 ∧ p.im ≤ 0 ∧ p⁻¹ = a⁻¹ + (α : ℂ) * S

theorem inverse_sign {p : ℂ} (hp : p.im ≤ 0) : 0 ≤ p⁻¹.im := by
  rw [Complex.inv_im]
  exact div_nonneg (neg_nonneg.mpr hp) (Complex.normSq_nonneg p)

theorem feedback {α : ℝ} {S a : ℂ} (h : Removes α S a) :
    α * (-S.im) * ‖a‖^2 ≤ -a.im := by
  by_cases h0 : a = 0
  · simp [h0]
  obtain ⟨p, _, hs, eq⟩ := h.resolve_left h0
  have q := inverse_sign hs
  rw [eq, Complex.add_im, Complex.inv_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at q
  rw [← Complex.normSq_eq_norm_sq]
  have t := (le_div_iff₀ (Complex.normSq_pos.mpr h0)).mp (show -(α*S.im) ≤
    -a.im / Complex.normSq a by linarith only [q])
  simpa only [mul_neg, neg_mul] using t

variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
    {f : H → ℂ} {α : ℝ} {S : ℂ}

theorem jensen (hf : Integrable f ν) (hq : Integrable (fun h => ‖f h‖^2) ν) :
    ‖∫ h, f h ∂ν‖^2 ≤ ∫ h, ‖f h‖^2 ∂ν := by
  let m := ∫ h, ‖f h‖ ∂ν
  have hm : ‖∫ h, f h ∂ν‖ ≤ m := norm_integral_le_integral_norm _
  have h : (∫ h, (2*m) * ‖f h‖ - m^2 ∂ν) ≤ ∫ h, ‖f h‖^2 ∂ν := by
    apply integral_mono ((hf.norm.const_mul _).sub (integrable_const _)) hq
    intro x
    change 2 * m * ‖f x‖ - m ^ 2 ≤ ‖f x‖ ^ 2
    nlinarith [sq_nonneg (m - ‖f x‖)]
  rw [integral_sub (hf.norm.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) hm 2).trans (by
    change m^2 ≤ _
    change 2*m*m - m^2 ≤ _ at h
    linarith only [h])

theorem bound (hα : 0 < α) (hS : S.im < 0) (hf : Integrable f ν)
    (mean : (∫ h, f h ∂ν) = S) (pass : ∀ᵐ h ∂ν, Removes α S (f h)) :
    Integrable (fun h => ‖f h‖^2) ν ∧
    (∫ h, ‖f h‖^2 ∂ν) ≤ 1 / α ∧ ‖S‖ ≤ 1 / Real.sqrt α := by
  have c : 0 < α * -S.im := mul_pos hα (neg_pos.mpr hS)
  have i : Integrable (fun h => -(f h).im) ν := hf.im.neg
  have le : ∀ᵐ h ∂ν, α * -S.im * ‖f h‖^2 ≤ -(f h).im := pass.mono fun _ h => feedback h
  have j : Integrable (fun h => ‖f h‖^2) ν := by
    refine (i.div_const (α * -S.im)).mono' (hf.aestronglyMeasurable.norm.pow 2) ?_
    filter_upwards [le] with h e
    rw [Real.norm_of_nonneg (sq_nonneg _), le_div_iff₀ c, mul_comm]
    exact e
  have e := integral_mono_ae (j.const_mul (α * -S.im)) i le
  have hi : (∫ h, (f h).im ∂ν) = S.im := by rw [← mean]; exact integral_im hf
  rw [integral_const_mul, integral_neg, hi] at e
  have q : (∫ h, ‖f h‖^2 ∂ν) ≤ 1 / α := by
    rw [le_div_iff₀ hα]
    apply le_of_mul_le_mul_left _ (neg_pos.mpr hS)
    linarith only [e]
  refine ⟨j,q,?_⟩
  have r := (jensen hf j).trans q
  rw [mean] at r
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, one_pow, Real.sq_sqrt hα.le]
  exact r

end Passive
end
end

/-! The unweighted inelastic law in frequency coordinates. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
namespace Passive

def kernel (z : ℂ) (w : ℝ) : ℂ := 2 * w / ((w:ℂ)^2 + z)
def response (μ : Measure ℝ) (z : ℂ) := ∫ w, kernel z w ∂μ

structure Inelastic (μ : Measure ℝ) : Prop where
  positive : ∀ᵐ w ∂μ, 0 < w
  nonzero : μ ≠ 0

variable {μ : Measure ℝ} {z : ℂ}

theorem denom_bound (w : ℝ) : z.im ≤ ‖(w:ℂ)^2 + z‖ := by
  have e : ((w:ℂ)^2 + z).im = z.im := by simp [sq]
  exact e ▸ ((le_abs_self _).trans (Complex.abs_im_le_norm ((w:ℂ)^2 + z)))

theorem denom_ne (hz : 0 < z.im) (w : ℝ) : (w:ℂ)^2 + z ≠ 0 :=
  norm_pos_iff.mp (hz.trans_le (denom_bound _))

theorem kernel_negative (hz : 0 < z.im) {w : ℝ} (hw : 0 < w) :
    0 < -(kernel z w).im := by
  have hd : 0 < Complex.normSq ((w:ℂ)^2 + z) := Complex.normSq_pos.mpr (denom_ne hz w)
  have e : ((w:ℂ)^2 + z).im = z.im := by simp [sq]
  rw [kernel, Complex.div_im, e]
  simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero, sub_zero,
    zero_div, zero_sub, neg_neg]
  exact div_pos (by positivity) hd

theorem stieltjes_sign {σ : Measure ℝ} {g : ℝ → ℂ} (h : Integrable g σ)
    (hs : ∀ᵐ y ∂σ, (g y).im ≤ 0) : (∫ y, g y ∂σ).im ≤ 0 := by
  have e : (∫ y, (g y).im ∂σ) = (∫ y, g y ∂σ).im := integral_im h
  rw [← e]
  exact integral_nonpos_of_ae hs

theorem stieltjes_passive {σ : Measure ℝ} (hz : 0 < z.im)
    (h : Integrable (fun y : ℝ => ((y:ℂ) + z)⁻¹) σ) :
    (∫ y : ℝ, ((y:ℂ) + z)⁻¹ ∂σ).im ≤ 0 := by
  apply stieltjes_sign h
  filter_upwards with y
  rw [Complex.inv_im, Complex.add_im, Complex.ofReal_im, zero_add]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) (Complex.normSq_nonneg _)

theorem no_zero (h : Inelastic μ) : μ {0} = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  exact h.positive.mono fun _ hx => hx.ne'

variable [IsFiniteMeasure μ]
theorem kernel_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hz : 0 < z.im) :
    Integrable (kernel z) μ := by
  have hc : Continuous (kernel z) := by unfold kernel; fun_prop (disch := exact denom_ne hz)
  refine (integrable_const (1 + (‖z‖ + 1)/z.im)).mono' hc.aestronglyMeasurable ?_
  filter_upwards with w
  have a : w^2 ≤ ‖(w:ℂ)^2 + z‖ + ‖z‖ := by
    have b := norm_sub_le ((w:ℂ)^2 + z) z
    rw [add_sub_cancel_right, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at b
    exact b
  have e : ‖(2:ℂ) * w‖ = 2*|w| := by simp
  rw [kernel, norm_div, e, div_le_iff₀ (norm_pos_iff.mpr (denom_ne hz w))]
  have b := mul_le_mul_of_nonneg_left (denom_bound (z := z) w)
    (show 0 ≤ (‖z‖ + 1) / z.im by positivity)
  rw [div_mul_cancel₀ _ hz.ne'] at b
  nlinarith only [a, b, sq_nonneg (|w| - 1), sq_abs w]

theorem strict_sign (h : Inelastic μ) (hz : 0 < z.im) : (response μ z).im < 0 := by
  have hi := kernel_integrable μ hz
  have hp : ∀ᵐ w ∂μ, 0 < -(kernel z w).im := h.positive.mono fun _ hw => kernel_negative hz hw
  have e : (∫ w, (kernel z w).im ∂μ) = (response μ z).im := integral_im hi
  rw [← e, ← neg_pos, ← integral_neg]
  refine (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h' => h'.le) hi.im.neg).mpr ?_
  have t : (Set.univ : Set ℝ) ≤ᵐ[μ] Function.support (fun w => -(kernel z w).im) :=
    hp.mono fun _ hw _ => hw.ne'
  exact lt_of_lt_of_le (Measure.measure_univ_pos.mpr h.nonzero) (measure_mono_ae t)

structure Channel (μ : Measure ℝ) (α : ℝ) {H : Type} [MeasurableSpace H]
    (ν : Measure H) (F : ℂ → H → ℂ) : Prop where
  spec : Inelastic μ
  integrable : ∀ z : ℂ, 0 < z.im → Integrable (F z) ν
  average : ∀ z : ℂ, 0 < z.im → (∫ h, F z h ∂ν) = response μ z
  removal : ∀ z : ℂ, 0 < z.im → ∀ᵐ h ∂ν, Removes α (response μ z) (F z h)

theorem channel_bound {α : ℝ} {H : Type} [MeasurableSpace H] {ν : Measure H}
    [IsProbabilityMeasure ν] {F : ℂ → H → ℂ} (h : Channel μ α ν F)
    (hα : 0 < α) (hz : 0 < z.im) :
    Integrable (fun t => ‖F z t‖^2) ν ∧
    (∫ t, ‖F z t‖^2 ∂ν) ≤ 1/α ∧ ‖response μ z‖ ≤ 1 / Real.sqrt α :=
  bound hα (strict_sign h.spec hz) (h.integrable z hz) (h.average z hz) (h.removal z hz)

end Passive
end
end

/-! Stieltjes inversion in frequency. Testing at z = -(x-iη)² gives the
difference of two ordinary Poisson kernels. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace Passive

def point (η x : ℝ) : ℂ := ⟨η^2-x^2,2*x*η⟩
def poisson (η w x : ℝ) := η / ((x-w)^2 + η^2)
def diff (η w x : ℝ) := poisson η w x - poisson η (-w) x
def smooth (η w x : ℝ) := ENNReal.ofReal (diff η w x)
variable {η x w a b : ℝ}

theorem upper_point (hη : 0 < η) (hx : 0 < x) : 0 < (point η x).im :=
  mul_pos (mul_pos zero_lt_two hx) hη

theorem reflected (hη : 0 < η) (hx : 0 < x) (w : ℝ) :
    -(kernel (point η x) w).im = diff η w x := by
  have h := Complex.normSq_pos.mpr (denom_ne (upper_point hη hx) w)
  have d : 0 < (w*w+(η^2-x^2)) * (w*w+(η^2-x^2)) + 2*x*η*(2*x*η) := by
    simpa [Complex.normSq_apply, point, sq] using h
  have h₁ : 0 < (x-w)^2 + η^2 := by positivity
  have h₂ : 0 < (x- -w)^2 + η^2 := by positivity
  rw [kernel, Complex.div_im, Complex.normSq_apply, diff, poisson, poisson]
  simp only [Complex.add_re, Complex.add_im, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_div, zero_sub, neg_neg, point]
  rw [show w^2 = w*w by ring]
  field_simp
  ring

theorem diff_pos (hη : 0 < η) (hx : 0 < x) (hw : 0 < w) : 0 < diff η w x := by
  rw [← reflected hη hx]
  exact kernel_negative (upper_point hη hx) hw

theorem measurable_smooth (η : ℝ) : Measurable (Function.uncurry (smooth η)) := by
  unfold Function.uncurry smooth diff poisson
  fun_prop

theorem poisson_cont (hη : 0 < η) (w : ℝ) : Continuous (poisson η w) := by
  unfold poisson
  exact continuous_const.div (by fun_prop) (fun _ => by positivity)

theorem poisson_integral (hη : 0 < η) (w a b : ℝ) :
    (∫ x in a..b, poisson η w x) = Real.arctan ((b-w)/η) - Real.arctan ((a-w)/η) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.arctan ((x-w)/η))
  · intro x _
    have h := (((hasDerivAt_id' x).sub_const w).div_const η).arctan
    convert! h using 1
    unfold poisson
    field_simp
    ring
  · exact (poisson_cont hη w).intervalIntegrable _ _

theorem step_limit (hw : w < b) :
    Tendsto (fun η : ℝ => Real.arctan ((b-w)/η)) (𝓝[>] 0) (𝓝 (Real.pi/2)) := by
  have t := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop (sub_pos.mpr hw)
  simpa only [div_eq_mul_inv, Function.comp_def] using
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp t

theorem diff_integral_limit (ha : 0 < a) (haw : a < w) (hwb : w < b) :
    Tendsto (fun η : ℝ => ∫ x in a..b, diff η w x) (𝓝[>] 0) (𝓝 Real.pi) := by
  have hw := ha.trans haw
  have neg : Tendsto (fun η : ℝ => Real.arctan ((a-w)/η)) (𝓝[>] 0)
      (𝓝 (-(Real.pi/2))) := by
    simpa only [← Real.arctan_neg, ← neg_div, neg_sub] using (step_limit haw).neg
  have lim := ((step_limit hwb).sub neg).sub
    ((step_limit (show -w < b by linarith)).sub (step_limit (show -w < a by linarith)))
  rw [show Real.pi/2 - -(Real.pi/2) - (Real.pi/2 - Real.pi/2) = Real.pi by ring] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rw [show (fun x => diff η w x) = (fun x => poisson η w x - poisson η (-w) x) by rfl,
    intervalIntegral.integral_sub ((poisson_cont hη w).intervalIntegrable a b)
      ((poisson_cont hη (-w)).intervalIntegrable a b), poisson_integral hη, poisson_integral hη]

theorem lower_open {U : Set ℝ} (hu : IsOpen U) (hw : 0 < w) (hU : w ∈ U) :
    ENNReal.ofReal Real.pi ≤ liminf (fun η : ℝ => ∫⁻ x in U, smooth η w x) (𝓝[>] 0) := by
  obtain ⟨l,r,⟨hl,hr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hu.inter isOpen_Ioi).mem_nhds (show w ∈ U ∩ Ioi 0 from ⟨hU,hw⟩))
  obtain ⟨a,hla,haw⟩ := exists_between hl
  obtain ⟨b,hwb,hbr⟩ := exists_between hr
  have ha : 0 < a := (sub (show a ∈ Ioo l r from ⟨hla,haw.trans hr⟩)).2
  have hab := haw.trans hwb
  have lim := ENNReal.tendsto_ofReal (diff_integral_limit ha haw hwb)
  rw [← lim.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
  rw [intervalIntegral.integral_of_le hab.le]
  have hi : IntegrableOn (diff η w) (Icc a b) volume := ((poisson_cont hη w).sub (poisson_cont hη (-w))).integrableOn_Icc (μ := volume) (a := a) (b := b)
  rw [ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ioc_subset_Icc_self)]
  · exact lintegral_mono_set (fun _ h => (sub ⟨hla.trans h.1,h.2.trans_lt hbr⟩).1)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (diff_pos hη (ha.trans hx.1) hw).le

end Passive
end
end

/-! The full positive-frequency density bound, with the sharp factor π. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
namespace Passive
variable {μ : Measure ℝ} [IsFiniteMeasure μ] {M α : ℝ}

theorem smoothing (h : Inelastic μ) (b : ∀ z : ℂ, 0 < z.im → ‖response μ z‖ ≤ M)
    {η x : ℝ} (hη : 0 < η) (hx : 0 < x) :
    (∫⁻ w, smooth η w x ∂μ) ≤ ENNReal.ofReal M := by
  have hz := upper_point hη hx
  have hi := kernel_integrable μ hz
  have e : (∫ w, (kernel (point η x) w).im ∂μ) = (response μ (point η x)).im :=
    integral_im hi
  simp only [smooth, ← reflected hη hx]
  have nn : 0 ≤ᵐ[μ] fun w => -(kernel (point η x) w).im :=
    h.positive.mono fun _ hw => (kernel_negative hz hw).le
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun w => -(kernel (point η x) w).im) hi.im.neg nn, integral_neg, e]
  exact ENNReal.ofReal_le_ofReal ((neg_le_abs _).trans
    ((Complex.abs_im_le_norm _).trans (b _ hz)))

theorem open_estimate (h : Inelastic μ) (b : ∀ z : ℂ, 0 < z.im → ‖response μ z‖ ≤ M)
    {U : Set ℝ} (hU : IsOpen U) (sub : U ⊆ Ioi 0) :
    ENNReal.ofReal Real.pi * μ U ≤ ENNReal.ofReal M * volume U := by
  let F := fun η w => ∫⁻ x in U, smooth η w x
  have hm (η : ℝ) : Measurable (F η) := (measurable_smooth η).lintegral_prod_right
  calc
    _ = ∫⁻ _ in U, ENNReal.ofReal Real.pi ∂μ := by simp
    _ ≤ ∫⁻ w in U, liminf (fun η => F η w) (𝓝[>] 0) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hU.measurableSet] with w hw
      exact lower_open hU (sub hw) hw
    _ ≤ liminf (fun η => ∫⁻ w in U, F η w ∂μ) (𝓝[>] 0) := lintegral_liminf_le hm
    _ ≤ _ := by
      apply liminf_le_of_frequently_le'
      apply Eventually.frequently
      filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      calc
        _ ≤ ∫⁻ w, F η w ∂μ := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ∫⁻ x in U, ∫⁻ w, smooth η w x ∂μ :=
          lintegral_lintegral_swap (measurable_smooth η).aemeasurable
        _ ≤ ∫⁻ _ in U, ENNReal.ofReal M := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
          exact smoothing h b hη (sub hx)
        _ = _ := by simp

theorem inversion (h : Inelastic μ) (b : ∀ z : ℂ, 0 < z.im → ‖response μ z‖ ≤ M) :
    μ ≤ ENNReal.ofReal (M / Real.pi) • (volume : Measure ℝ) := by
  let σ := ENNReal.ofReal (M / Real.pi) • (volume : Measure ℝ)
  have ho : σ.OuterRegular := Measure.OuterRegular.smul _ ENNReal.ofReal_ne_top
  have op (V : Set ℝ) (hv : IsOpen V) : μ V ≤ σ V := by
    let U := V ∩ Ioi 0
    have sub : V ≤ᵐ[μ] U := h.positive.mono fun _ hx hV => ⟨hV,hx⟩
    refine (measure_mono_ae sub).trans ?_
    have key := open_estimate h b (hv.inter isOpen_Ioi) inter_subset_right
    have lt : ENNReal.ofReal Real.pi ≠ 0 := (ENNReal.ofReal_pos.mpr Real.pi_pos).ne'
    unfold σ
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_div_of_pos Real.pi_pos,
      mul_comm, ← mul_div_assoc,
      ENNReal.le_div_iff_mul_le (Or.inl lt) (Or.inl ENNReal.ofReal_ne_top), mul_comm,
      mul_comm (volume V)]
    exact key.trans (mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) bot_le)
  intro s
  by_contra! hn
  change σ s < μ s at hn
  obtain ⟨U,sub,hU,lt⟩ := s.exists_isOpen_lt_of_lt _ hn
  exact lt.not_ge ((measure_mono sub).trans (op U hU))

theorem density_bound {c : ℝ} (d : μ ≤ ENNReal.ofReal c • (volume : Measure ℝ)) :
    μ ≪ volume ∧ volume.withDensity (μ.rnDeriv volume) = μ ∧
    (∀ᵐ w ∂volume, μ.rnDeriv volume w ≤ ENNReal.ofReal c) ∧ ∀ w : ℝ, μ {w} = 0 := by
  have ac : μ ≪ volume := Measure.absolutelyContinuous_of_le_smul d
  refine ⟨ac, Measure.withDensity_rnDeriv_eq μ volume ac, ?_, fun w => ac (by simp)⟩
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (g := fun _ => ENNReal.ofReal c)
    (μ.measurable_rnDeriv volume) (fun s _ _ => ?_)
  refine (Measure.setLIntegral_rnDeriv_le s).trans ((d s).trans ?_)
  simp [Measure.smul_apply]

theorem passive_density {H : Type} [MeasurableSpace H] {ν : Measure H}
    [IsProbabilityMeasure ν] {F : ℂ → H → ℂ} (h : Channel μ α ν F) (hα : 0 < α) :
    (∀ z : ℂ, 0 < z.im → (∫ t, ‖F z t‖^2 ∂ν) ≤ 1/α ∧ ‖response μ z‖ ≤ 1/Real.sqrt α) ∧
    μ ≤ ENNReal.ofReal (1/(Real.pi * Real.sqrt α)) • (volume : Measure ℝ) ∧
    μ ≪ volume ∧ volume.withDensity (μ.rnDeriv volume) = μ ∧
    (∀ᵐ w ∂volume, μ.rnDeriv volume w ≤ ENNReal.ofReal (1/(Real.pi * Real.sqrt α))) ∧
    ∀ w : ℝ, μ {w} = 0 := by
  have d := inversion h.spec (fun _ hz => (channel_bound h hα hz).2.2)
  rw [div_div, mul_comm (Real.sqrt α)] at d
  exact ⟨fun _ hz => (channel_bound h hα hz).2,d,density_bound d⟩

end Passive
end
end

/-! A stopped exponential moment excludes all slow modes. -/
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace Passive
def line (μ : Measure ℝ) (t : ℝ) := ∫ w, Real.exp (-w * |t|) ∂μ
def Gap (μ : Measure ℝ) := ∃ v : ℝ, 0 < v ∧ μ (Ioo 0 v) = 0
def ExpMoment (μ : Measure ℝ) :=
  ∃ v : ℝ, 0 < v ∧ Integrable (fun t => Real.exp (v*|t|) * line μ t)
def cap (v L t : ℝ) := Real.exp (v * min |t| L)
def capped (μ : Measure ℝ) (v L : ℝ) := ∫ t, cap v L t * line μ t
variable {μ : Measure ℝ} [IsFiniteMeasure μ] (h : Inelastic μ)
include h
theorem line_int (t : ℝ) : Integrable (fun w => Real.exp (-w * |t|)) μ := by
  apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  filter_upwards [h.positive] with w hw
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.le) (abs_nonneg t)

omit h in
theorem line_nn (μ : Measure ℝ) (t : ℝ) : 0 ≤ line μ t :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem continuous_line : Continuous (line μ) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  unfold ContinuousAt line
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact Eventually.of_forall fun _ => (line_int h _).aestronglyMeasurable
  · refine Eventually.of_forall fun t => ?_
    filter_upwards [h.positive] with w hw
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.le) (abs_nonneg t)
  · exact integrable_const _
  · exact ae_of_all _ fun w => (show Continuous (fun t : ℝ => Real.exp (-w * |t|))
      by fun_prop).continuousAt

theorem slow (v t : ℝ) :
    μ.real (Ioo 0 v) ≤ Real.exp (v*|t|) * line μ t := by
  rw [line, ← integral_const_mul]
  have hi := (line_int h t).const_mul (Real.exp (v*|t|))
  calc
    _ = ∫ _ in Ioo 0 v, (1 : ℝ) ∂μ := by simp
    _ ≤ ∫ w in Ioo 0 v, Real.exp (v*|t|) * Real.exp (-w * |t|) ∂μ := by
      refine setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Ioo ?_
      intro w hw
      rw [← Real.exp_add, Real.one_le_exp_iff, ← add_mul]
      exact mul_nonneg (by linarith [hw.2]) (abs_nonneg t)
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun _ => by positivity)

theorem slow_integral {v L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ} (hi : Integrable f)
    (hn : ∀ t, 0 ≤ f t) (he : ∀ t ∈ Icc 0 L, f t = Real.exp (v*|t|) * line μ t) :
    L * μ.real (Ioo 0 v) ≤ ∫ t, f t := by
  calc
    _ = ∫ _ in Icc 0 L, μ.real (Ioo 0 v) := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hL, sub_zero]
    _ ≤ ∫ t in Icc 0 L, f t := by
      refine setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Icc ?_
      intro t ht
      rw [he t ht]
      exact slow h v t
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ hn)

omit h in
theorem slow_null {v D : ℝ} (e : ∀ L : ℝ, 0 ≤ L → L * μ.real (Ioo 0 v) ≤ D) :
    μ (Ioo 0 v) = 0 := by
  by_contra hn
  have p : 0 < μ.real (Ioo 0 v) :=
    (measureReal_nonneg).lt_of_ne (Ne.symm (mt (measureReal_eq_zero_iff).mp hn))
  have hd : 0 ≤ D := by simpa using e 0 le_rfl
  have q := e (D/μ.real (Ioo 0 v)+1) (by positivity)
  rw [add_mul, div_mul_cancel₀ _ p.ne', one_mul] at q
  linarith

theorem gap_iff : Gap μ ↔ ExpMoment μ := by
  constructor
  · rintro ⟨v,hv,z⟩
    have p : 0 < v/2 := by positivity
    refine ⟨v/2,p,?_⟩
    have b : Integrable (fun t : ℝ => Real.exp (-(v/2)*|t|)) := by
      have a : IntegrableOn (fun t : ℝ => Real.exp (-(v/2)*|t|)) (Iic 0) := by
        apply (integrableOn_exp_mul_Iic p 0).congr_fun _ measurableSet_Iic
        intro x hx
        simp only [abs_of_nonpos (show x ≤ 0 from hx), neg_mul_neg]
      have c : IntegrableOn (fun t : ℝ => Real.exp (-(v/2)*|t|)) (Ioi 0) := by
        apply (integrableOn_exp_mul_Ioi (neg_neg_of_pos p) 0).congr_fun _ measurableSet_Ioi
        intro x hx
        simp only [abs_of_pos (show 0 < x from hx)]
      simpa using a.union c
    have hc := continuous_line h
    refine (b.mul_const (μ.real univ)).mono' (by fun_prop) ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (line_nn μ _)), line,
      ← integral_const_mul, mul_comm _ (μ.real univ), ← smul_eq_mul (μ.real univ), ← integral_const]
    refine integral_mono_ae ((line_int h t).const_mul _) (integrable_const _) ?_
    filter_upwards [h.positive, measure_eq_zero_iff_ae_notMem.mp z] with w hw hn
    have hl : v ≤ w := le_of_not_gt fun e => hn ⟨hw,e⟩
    rw [← Real.exp_add, Real.exp_le_exp, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)
  · rintro ⟨v,hv,hi⟩
    refine ⟨v,hv,slow_null (D := ∫ t, Real.exp (v * |t|) * line μ t) ?_⟩
    exact fun _ hl => slow_integral h hl hi
      (fun _ => mul_nonneg (Real.exp_pos _).le (line_nn _ _)) (fun _ _ => rfl)

omit h [IsFiniteMeasure μ] in
theorem cap_int (hi : Integrable (line μ)) {v : ℝ} (hv : 0 < v) (L : ℝ) :
    Integrable (fun t => cap v L t * line μ t) := by
  apply (hi.const_mul (Real.exp (v * L))).mono'
  · exact (show Continuous (cap v L) by unfold cap; fun_prop).aestronglyMeasurable.mul
      hi.aestronglyMeasurable
  filter_upwards with t
  rw [cap, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (line_nn μ t))]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hv.le)) (line_nn μ t)

omit h [IsFiniteMeasure μ] in
theorem cap_cont (hi : Integrable (line μ)) {v : ℝ} (hv : 0 < v) : Continuous (capped μ v) := by
  refine continuous_iff_continuousAt.mpr fun L => ?_
  unfold ContinuousAt capped
  apply tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (v*(L+1))*line μ t)
  · exact Eventually.of_forall fun l => (cap_int hi hv l).aestronglyMeasurable
  · filter_upwards [gt_mem_nhds (show L < L+1 by linarith)] with l hl
    filter_upwards with t
    rw [cap, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (line_nn μ t))]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((min_le_right _ l).trans hl.le) hv.le)) (line_nn μ t)
  · exact hi.const_mul _
  · exact ae_of_all _ fun t => (show Continuous (fun l => cap v l t * line μ t) by
      unfold cap; fun_prop).continuousAt

theorem stop (hi : Integrable (line μ)) {v B : ℝ} (hv : 0 < v) (hb : (∫ t, line μ t) < B)
    (barrier : ∀ L : ℝ, 0 ≤ L → capped μ v L = B → False) : μ (Ioo 0 v) = 0 := by
  refine slow_null (D := B) fun L hL => ?_
  have init : capped μ v 0 = ∫ t, line μ t := by
    simp [capped,cap]
  have lt : capped μ v L < B := by
    by_contra! e
    obtain ⟨l,hl,r⟩ := intermediate_value_Icc hL (cap_cont hi hv).continuousOn
      (show B ∈ Icc (capped μ v 0) (capped μ v L) from ⟨by rw [init]; exact hb.le,e⟩)
    exact barrier l hl.1 r
  apply le_trans _ lt.le
  apply slow_integral h hL (cap_int hi hv L) (fun _ => mul_nonneg (Real.exp_pos _).le (line_nn _ _))
  intro t ht
  rw [cap, min_eq_left ((abs_of_nonneg ht.1).le.trans ht.2)]

end Passive
end
end

/-! Stable branch. The hypotheses expose just the required weighted renewal estimates. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace Passive

variable {H : Type*} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} {u : H → ℝ} {U k α : ℝ}

structure Static (μ : Measure ℝ) (ν : Measure H) (u : H → ℝ) (U : ℝ) : Prop where
  bound : 0 ≤ U
  meas : Measurable u
  range_u : ∀ᵐ h ∂ν, u h ∈ Icc 0 U
  time : Integrable (line μ)
  mean : (∫ t, line μ t) = ∫ h, u h ∂ν

def loading (ν : Measure H) (u : H → ℝ) (α : ℝ) := α * ∫ h, u h ^ 2 ∂ν

def Trial (μ : Measure ℝ) (ν : Measure H) (u : H → ℝ) (k α : ℝ) :=
  ∀ᶠ e : ℝ in 𝓝[>] 0, ∃ v : ℝ, 0 < v ∧
    ∀ L : ℝ, 0 ≤ L → capped μ v L ≤ (∫ t, line μ t) + e →
      ∃ (K : ℝ) (P : H → ℝ), K ∈ Icc 0 (k + α*e + e^2) ∧
        (∀ᵐ h ∂ν, P h ∈ Icc 0 (u h / (1+k*u h) + e^2)) ∧
        ((∀ᵐ h ∂ν, K * P h < 1) → capped μ v L ≤ ∫ h, P h / (1-K*P h) ∂ν)

theorem static_pow (a : Static μ ν u U) (n : ℕ) : Integrable (fun h => u h ^ n) ν := by
  refine (integrable_const (U^n)).mono' ((a.meas.pow_const n).aestronglyMeasurable) ?_
  filter_upwards [a.range_u] with h hh
  rw [Real.norm_of_nonneg (pow_nonneg hh.1 n)]
  exact pow_le_pow_left₀ hh.1 hh.2 n

def reserve (U k α e : ℝ) :=
  1 - (α*e + e^2)*U - (k+α*e+e^2)*e^2*(1+k*U)
def cost (U k α : ℝ) := U^2 + (1+k*U)*(1+(k+α+1)*U)

theorem scalar_trial {x e l K P : ℝ} (hk : 0 ≤ k) (ha : 0 ≤ α) (hx : x ∈ Icc 0 U)
    (he : e ∈ Ioc 0 1) (hl : 0 < l) (hm : 1 < l * reserve U k α e)
    (hK : K ∈ Icc 0 (k+α*e+e^2)) (hP : P ∈ Icc 0 (x/(1+k*x)+e^2)) :
    K * P < 1 ∧ P/(1-K*P) ≤ x + l*e*(α*x^2 + e*cost U k α) := by
  obtain ⟨hx,hU⟩ := hx
  obtain ⟨hp,hu⟩ := he
  have u0 := hx.trans hU
  let D := k+α*e+e^2
  let a := 1+k*x
  let b := x+e^2*a
  have ah : 0 < a := by unfold a; positivity
  have bh : 0 ≤ b := by unfold b; positivity
  have dh : 0 ≤ D := hK.1.trans hK.2
  have hd : D ≤ k+α+1 := by unfold D; nlinarith
  have pa : P*a ≤ b := by
    apply le_trans (mul_le_mul_of_nonneg_right hP.2 ah.le)
    change (x/a+e^2)*a ≤ x+e^2*a
    rw [add_mul,div_mul_cancel₀ _ ah.ne']
  have lb : reserve U k α e ≤ a-D*b := by
    calc
      _ ≤ 1 - (α*e+e^2)*x - D*e^2*(1+k*x) := by
        unfold reserve D
        gcongr
      _ = a-D*b := by unfold a b D; ring
  have kab : a-D*b ≤ (1-K*P)*a := by
    rw [sub_mul, one_mul, mul_assoc]
    exact sub_le_sub_left (mul_le_mul hK.2 pa (mul_nonneg hP.1 ah.le) dh) a
  have hb : 1 ≤ l*((1-K*P)*a) :=
    hm.le.trans (mul_le_mul_of_nonneg_left (lb.trans kab) hl.le)
  have hz : 0 < 1-K*P := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos hl.le (mul_nonpos_of_nonpos_of_nonneg hn ah.le)]
  refine ⟨sub_pos.mp hz,(div_le_iff₀ hz).mpr ((mul_le_mul_iff_left₀ ah).mp ?_)⟩
  have est : x^2 + (1+k*x)*(1+D*x) ≤ cost U k α := by
    unfold cost
    gcongr
  have c0 : 0 ≤ cost U k α := by unfold cost; positivity
  calc
    _ ≤ b := pa
    _ = x*(a-D*b) + e*(α*x^2+e*(x^2+(1+k*x)*(1+D*x))) := by unfold a b D; ring
    _ ≤ x*((1-K*P)*a) + e*(α*x^2+e*cost U k α) := by gcongr
    _ ≤ x*((1-K*P)*a) + e*(α*x^2+e*cost U k α)*(l*((1-K*P)*a)) :=
      add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hb)
    _ = _ := by ring


theorem stable_gap [IsFiniteMeasure μ] (h : Inelastic μ) (a : Static μ ν u U)
    (hk : 0 ≤ k) (ha : 0 ≤ α) (r : loading ν u α < 1) (trial : Trial μ ν u k α) :
    Gap μ ∧ ExpMoment μ := by
  suffices g : Gap μ from ⟨g,(gap_iff h).mp g⟩
  let l := 1 + (1 - loading ν u α)/2
  have hl : 1 < l := by unfold l; linarith
  have hp : 0 < l := by linarith
  have lr : l * loading ν u α < 1 := by
    unfold l
    nlinarith [sq_nonneg (loading ν u α - 1)]
  have ee : ∀ᶠ e : ℝ in 𝓝[>] 0, 1 < l*reserve U k α e ∧
      l*(loading ν u α + e*cost U k α) < 1 ∧ e ∈ Ioc 0 1 := by
    have c : Continuous (fun e => l*reserve U k α e) := by unfold reserve; fun_prop
    have d : Continuous (fun e => l*(loading ν u α+e*cost U k α)) := by fun_prop
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (c.continuousAt.eventually (lt_mem_nhds (show 1 < l*reserve U k α 0 by simpa [reserve] using hl))), 
      eventually_nhdsWithin_of_eventually_nhds (d.continuousAt.eventually
        (gt_mem_nhds (show l*(loading ν u α+0*cost U k α) < 1 by simpa using lr))),
      self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with e h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4.le⟩
  obtain ⟨e,⟨hm,hs,he⟩,v,hv,t⟩ := (ee.and trial).exists
  refine ⟨v,hv,stop h a.time hv (lt_add_of_pos_right _ he.1) ?_⟩
  intro L hL eq
  obtain ⟨K,P,hK,hP,f⟩ := t L hL eq.le
  have hb := (a.range_u.and hP).mono fun i hi =>
    scalar_trial hk ha hi.1 he hp hm hK hi.2
  have hkp := hb.mono fun i hi => hi.1
  have ui : Integrable u ν := by simpa using static_pow a 1
  have vi : Integrable (fun x => α * u x ^ 2 + e * cost U k α) ν := ((static_pow a 2).const_mul α).add (integrable_const (μ := ν) (e*cost U k α))
  have b := (f hkp).trans (integral_mono_of_nonneg
    ((hP.and hkp).mono fun i hi => div_nonneg hi.1.1 (sub_nonneg.mpr hi.2.le))
    (ui.add (vi.const_mul (l*e))) (hb.mono fun i hi => hi.2))
  simp only [Pi.add_apply] at b
  rw [eq, a.mean,integral_add ui (vi.const_mul _),integral_const_mul,
    integral_add ((static_pow a 2).const_mul _) (integrable_const _),integral_const_mul,
    integral_const, probReal_univ, one_smul] at b
  unfold loading at hs
  nlinarith [mul_lt_mul_of_pos_left hs he.1]

end Passive
end
end

/-! Resolvent convergence implies weak convergence on the compactification. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace Passive

structure Law where
  m : Measure ℝ
  p : ℝ → ℝ
  x : ℝ → ℝ

structure Good (a : Law) : Prop where
  weight : Integrable a.p a.m
  nn : ∀ᵐ t ∂a.m, 0 ≤ a.p t
  meas : Measurable a.x
  range_x : ∀ᵐ t ∂a.m, a.x t ∈ Icc 0 1

def test (a : Law) (f : ℝ → ℝ) := ∫ t, a.p t * f (a.x t) ∂a.m
def weak (a : ℝ → Law) (b : Law) (f : ℝ → ℝ) :=
  Tendsto (fun s => test (a s) f) (𝓝[>] 0) (𝓝 (test b f))

variable {a : Law} {f g : ℝ → ℝ}
theorem test_int (h : Good a) (hf : Continuous f) :
    Integrable (fun t => a.p t * f (a.x t)) a.m := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn (s := Icc (0:ℝ) 1))
  refine (h.weight.norm.mul_const C).mono'
    (h.weight.aestronglyMeasurable.mul (hf.measurable.comp h.meas).aestronglyMeasurable) ?_
  filter_upwards [h.range_x] with t ht
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC _ ht) (norm_nonneg _)

theorem test_err (h : Good a) (hf : Continuous f) (hg : Continuous g)
    {δ : ℝ} (d : ∀ x ∈ Icc (0:ℝ) 1, |f x - g x| ≤ δ) :
    |test a f - test a g| ≤ test a (fun _ => 1) * δ := by
  unfold test
  simp only [mul_one]
  rw [← integral_sub (test_int h hf) (test_int h hg), ← integral_mul_const, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae ((test_int h hf).sub (test_int h hg)).norm (h.weight.mul_const _)
  filter_upwards [h.nn,h.range_x] with t ht hx
  simp only [Pi.sub_apply, ← mul_sub, norm_mul, Real.norm_of_nonneg ht, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (d _ hx) ht

theorem test_lin (h : Good a) (hf : Continuous f) (hg : Continuous g) (c d : ℝ) :
    test a (fun x => c*f x+d*g x) = c*test a f+d*test a g := by
  unfold test
  rw [← integral_const_mul, ← integral_const_mul d, ← integral_add
    ((test_int h hf).const_mul _) ((test_int h hg).const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  ring

variable {A : ℝ → Law} {B : Law} (ha : ∀ᶠ s in 𝓝[>] 0, Good (A s)) (hb : Good B)
include ha hb

theorem weak_lin (hf : Continuous f) (hg : Continuous g) (u : weak A B f)
    (v : weak A B g) (c d : ℝ) : weak A B (fun x => c*f x+d*g x) := by
  unfold weak at *
  rw [test_lin hb hf hg]
  apply ((u.const_mul c).add (v.const_mul d)).congr'
  filter_upwards [ha] with s hs
  exact (test_lin hs hf hg _ _).symm

theorem weak_close (one : weak A B (fun _ => 1)) (hf : Continuous f)
    (ap : ∀ δ : ℝ, 0 < δ → ∃ g : ℝ → ℝ, Continuous g ∧ weak A B g ∧
      ∀ x ∈ Icc (0:ℝ) 1, |f x-g x| ≤ δ) : weak A B f := by
  let m := test B (fun _ => 1)
  have np : 0 ≤ m := by
    simp only [m,test,mul_one]
    exact integral_nonneg_of_ae hb.nn
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(4*(m+1))
  have pos : 0 < δ := by unfold δ; positivity
  have hd : 4*(m+1)*δ = ε := mul_div_cancel₀ _ (by positivity)
  obtain ⟨g,hg,w,err⟩ := ap δ pos
  filter_upwards [ha, (show Tendsto _ _ (𝓝 m) from one).eventually
    (gt_mem_nhds (show m < m+1 by linarith)), Metric.tendsto_nhds.mp w (ε/2)
    (by positivity)] with s hs h1 h2
  rw [Real.dist_eq] at h2 ⊢
  have u := (test_err hs hf hg err).trans (mul_le_mul_of_nonneg_right h1.le pos.le)
  have v : |test B f - test B g| ≤ m * δ := test_err hb hf hg err
  rw [abs_le] at u v
  rw [abs_lt] at h2 ⊢
  constructor <;> linarith


def resolvent (n : ℕ) (r x : ℝ) := (max x 0)^n/(1+r*max x 0)

omit ha hb in
theorem continuous_res (n : ℕ) {r : ℝ} (hr : 0 ≤ r) : Continuous (resolvent n r) := by
  unfold resolvent
  exact Continuous.div (by fun_prop) (by fun_prop) fun x =>
    (show 0 < 1 + r * max x 0 by have := le_max_right x (0:ℝ); positivity).ne'

theorem weak_res (base : ∀ r : ℝ, 0 ≤ r → weak A B (resolvent 0 r))
    (n : ℕ) : ∀ r : ℝ, 0 ≤ r → weak A B (resolvent n r) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    have step : ∀ r : ℝ, 0 < r → weak A B (resolvent (n+1) r) := by
      intro r hr
      have he : resolvent (n+1) r =
          fun x => (1/r)*resolvent n 0 x + (-(1/r))*resolvent n r x := by
        funext x
        have : 0 ≤ max x 0 := le_max_right _ _
        have h : 0 < 1+r*max x 0 := by positivity
        simp only [resolvent,zero_mul,add_zero,div_one,pow_succ]
        field_simp
        ring
      rw [he]
      exact weak_lin ha hb (continuous_res n le_rfl) (continuous_res n hr.le)
        (ih 0 le_rfl) (ih r hr.le) _ _
    intro r hr
    rcases hr.eq_or_lt with e | e
    · subst r
      have one : weak A B (fun _ => 1) := by rw [show (fun _ : ℝ => (1:ℝ)) = resolvent 0 0 by funext; simp [resolvent]]; exact base 0 le_rfl
      apply weak_close ha hb one (continuous_res _ le_rfl)
      intro δ hδ
      refine ⟨_,continuous_res _ hδ.le,step δ hδ,?_⟩
      intro x hx
      obtain ⟨h0,h1⟩ := hx
      simp only [resolvent,max_eq_left h0,zero_mul,add_zero,div_one]
      have p : 0 < 1+δ*x := by positivity
      rw [show x^(n+1)-x^(n+1)/(1+δ*x)=δ*x^(n+2)/(1+δ*x) by
        rw [pow_succ _ (n+1)]; field_simp; ring, abs_of_nonneg (by positivity)]
      apply (div_le_iff₀ p).mpr
      exact mul_le_mul_of_nonneg_left ((pow_le_one₀ h0 h1).trans
        (le_add_of_nonneg_right (by positivity))) hδ.le
    · exact step r e

theorem weak_all (base : ∀ r : ℝ, 0 ≤ r → weak A B (resolvent 0 r))
    (hf : Continuous f) : weak A B f := by
  have one : weak A B (fun _ => 1) := by rw [show (fun _ : ℝ => (1:ℝ)) = resolvent 0 0 by funext; simp [resolvent]]; exact base 0 le_rfl
  have pol : ∀ p : Polynomial ℝ, weak A B (fun x => p.eval (max x 0)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q ih jh =>
      simpa [Polynomial.eval_add] using weak_lin ha hb
        (show Continuous (fun x => p.eval (max x 0)) by fun_prop)
        (show Continuous (fun x => q.eval (max x 0)) by fun_prop) ih jh 1 1
    | monomial n c =>
      simpa [Polynomial.eval_monomial,show resolvent n 0 = fun x => (max x 0)^n by funext; simp [resolvent]] using weak_lin ha hb
        (continuous_res n le_rfl) continuous_const (weak_res ha hb base n 0 le_rfl) one c 0
  apply weak_close ha hb one hf
  intro δ hδ
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn δ hδ
  refine ⟨_,?_,pol p,?_⟩
  · fun_prop
  intro x hx
  rw [max_eq_left hx.1, abs_sub_comm]
  exact (hp x hx).le

end Passive
end
end

/-! Real spectral decrement, scaled Stieltjes laws and their explicit limit. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace Passive

def axis (μ : Measure ℝ) (s : ℝ) := ∫ w, 2*w/(w^2+s^2) ∂μ
def loss (μ : Measure ℝ) (s : ℝ) := (∫ w, 2/w ∂μ) - axis μ s
def dens (s w : ℝ) := 2*s/(w*(w^2+s^2))
def coord (s w : ℝ) := s^2/(w^2+s^2)
def scaled (μ : Measure ℝ) (s : ℝ) : Law := ⟨μ,dens s,coord s⟩
def refLaw (b : ℝ) : Law :=
  ⟨volume.restrict (Ioi 0),fun w => (2*b/Real.pi)*(1+w^2)⁻¹,coord 1⟩

variable {μ : Measure ℝ} {s b : ℝ}

theorem coord_range (s w : ℝ) (hs : 0 < s) : coord s w ∈ Icc 0 1 :=
  ⟨by unfold coord; positivity, (div_le_one (by positivity : 0 < w^2+s^2)).mpr
    (le_add_of_nonneg_left (sq_nonneg _))⟩

theorem axis_int (h : Inelastic μ) (hi : Integrable (fun w => 2 / w) μ) (s : ℝ) :
    Integrable (fun w => 2*w/(w^2+s^2)) μ := by
  apply hi.mono' (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards [h.positive] with w hw
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2*w/(w^2+s^2))]
  field_simp
  nlinarith [sq_nonneg s]

theorem real_response (h : Inelastic μ) (hi : Integrable (fun w => 2 / w) μ) (s : ℝ) :
    response μ ((s:ℂ)^2) = (axis μ s : ℂ) := by
  have _ := axis_int h hi s
  rw [axis, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with w
  simp [kernel]

theorem loss_small (h : Inelastic μ) (hi : Integrable (fun w => 2 / w) μ) :
    Tendsto (loss μ) (𝓝[>] 0) (𝓝 0) := by
  have u : Tendsto (axis μ) (𝓝[>] 0) (𝓝 (∫ w, 2/w ∂μ)) := by
    unfold axis
    apply tendsto_integral_filter_of_dominated_convergence (fun w => 2/w)
    · exact Eventually.of_forall fun s => (axis_int h hi s).aestronglyMeasurable
    · refine Eventually.of_forall fun s => ?_
      filter_upwards [h.positive] with w hw
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2*w/(w^2+s^2))]
      field_simp
      nlinarith [sq_nonneg s]
    · exact hi
    · filter_upwards [h.positive] with w hw
      have hc : ContinuousAt (fun s : ℝ => 2*w/(w^2+s^2)) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
      have e : 2/w = 2*w/(w^2+(0:ℝ)^2) := by field_simp; ring
      rw [e]
      exact hc.continuousWithinAt
  unfold loss
  simpa only [sub_self] using u.const_sub (∫ w, 2/w ∂μ)

theorem dens_eq {w : ℝ} (hs : 0 < s) (hw : 0 < w) :
    dens s w = (2/w - 2*w/(w^2+s^2))/s := by
  unfold dens
  field_simp
  ring

theorem good_scaled (h : Inelastic μ) (hi : Integrable (fun w => 2 / w) μ)
    (hs : 0 < s) : Good (scaled μ s) := by
  constructor
  · apply ((hi.sub (axis_int h hi s)).div_const s).congr
    filter_upwards [h.positive] with w hw
    exact (dens_eq hs hw).symm
  · filter_upwards [h.positive] with w hw
    change 0 ≤ dens s w
    unfold dens
    positivity
  · simp only [scaled]
    unfold coord
    fun_prop
  · exact ae_of_all _ fun w => coord_range s w hs

theorem mass_scaled (h : Inelastic μ) (hi : Integrable (fun w => 2 / w) μ) (hs : 0 < s) :
    (∫ w, dens s w ∂μ) = loss μ s / s := by
  rw [loss,axis,← integral_sub hi (axis_int h hi s),← integral_div]
  apply integral_congr_ae
  filter_upwards [h.positive] with w hw
  exact dens_eq hs hw

theorem loss_pos (h : Inelastic μ) (hi : Integrable (fun w => 2 / w) μ) (hs : 0 < s) :
    0 < loss μ s := by
  have u := good_scaled h hi hs
  suffices e : 0 < loss μ s / s from (div_pos_iff_of_pos_right hs).mp e
  rw [← mass_scaled h hi hs]
  apply (integral_pos_iff_support_of_nonneg_ae u.nn u.weight).mpr
  have t : (Set.univ : Set ℝ) ≤ᵐ[μ] Function.support (dens s) := by
    filter_upwards [h.positive] with w hw
    intro _
    change dens s w ≠ 0
    unfold dens
    positivity
  exact lt_of_lt_of_le (Measure.measure_univ_pos.mpr h.nonzero) (measure_mono_ae t)

theorem good_ref (hb : 0 ≤ b) : Good (refLaw b) := by
  constructor
  · exact integrable_inv_one_add_sq.integrableOn.const_mul _
  · apply ae_of_all
    intro t
    change 0 ≤ (2*b/Real.pi)*(1+t^2)⁻¹
    positivity
  · simp only [refLaw]
    unfold coord
    fun_prop
  · exact ae_of_all _ fun w => coord_range 1 w one_pos

theorem test_ref {r y : ℝ} (hy : 0 < y) (e : y^2 = 1+r) (b : ℝ) :
    test (refLaw b) (resolvent 0 r) = b/y := by
  let f := fun u : ℝ => (1+u^2)⁻¹
  calc
    _ = ∫ w in Ioi (0:ℝ), (2*b/Real.pi/y^2)*f (y⁻¹*w) := by
      apply integral_congr_ae
      filter_upwards with w
      change (2*b/Real.pi)*(1+w^2)⁻¹ * resolvent 0 r (coord 1 w) = _
      rw [resolvent, max_eq_left (coord_range 1 w one_pos).1]
      have hr : r = y^2-1 := by linarith
      subst r
      unfold coord f
      rw [show 1+(y^2-1)*(1^2/(w^2+1^2)) = (w^2+y^2)/(w^2+1^2) by field_simp; ring]
      field_simp
      ring
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi f _ (by positivity),mul_zero,
        inv_inv,smul_eq_mul]
      unfold f
      rw [integral_Ioi_inv_one_add_sq,Real.arctan_zero]
      field_simp
      ring

theorem weak_scaled (h : Inelastic μ) (hi : Integrable (fun w => 2 / w) μ)
    (hb : 0 ≤ b) (lim : Tendsto (fun s => loss μ s / s) (𝓝[>] 0) (𝓝 b))
    {f : ℝ → ℝ} (hf : Continuous f) : weak (scaled μ) (refLaw b) f := by
  apply weak_all (Eventually.mono self_mem_nhdsWithin fun _ hs => good_scaled h hi hs)
    (good_ref hb) _ hf
  intro r hr
  let y := Real.sqrt (1+r)
  have hy : 0 < y := by unfold y; positivity
  have he : y^2 = 1+r := Real.sq_sqrt (by positivity)
  have sc : Tendsto (fun s : ℝ => s*y) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
        (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id)).mul_const y
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos hs hy
  unfold weak
  rw [test_ref hy he]
  apply ((lim.comp sc).div_const y).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  change loss μ (s*y) / (s*y) / y = _
  rw [← mass_scaled h hi (mul_pos hs hy), ← integral_div]
  apply integral_congr_ae
  filter_upwards [h.positive] with w hw
  change dens (s*y) w / y = dens s w * resolvent 0 r (coord s w)
  rw [resolvent, max_eq_left (coord_range s w hs).1]
  unfold coord dens
  field_simp
  rw [he]
  ring
end Passive
end
end

/-! Approximation at a single continuity point of the limit law. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace Passive

def ramp (c n x : ℝ) := min 1 (max 0 (c+n*(x-1/2)))
def edge (x : ℝ) := if 1/2 ≤ x then (1:ℝ) else 0

theorem ramp_lim (c : ℝ) {x : ℝ} (hx : x ≠ 1/2) :
    Tendsto (fun n => ramp c n x) atTop (𝓝 (edge x)) := by
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hx with h | h
  · filter_upwards [eventually_ge_atTop (c/(1/2-x))] with n hn
    have hq := (div_le_iff₀ (by linarith : 0 < 1/2-x)).mp hn
    rw [edge,if_neg (not_le.mpr h),ramp,max_eq_left (by linarith),min_eq_right zero_le_one]
  · filter_upwards [eventually_ge_atTop ((1-c)/(x-1/2))] with n hn
    have hq := (div_le_iff₀ (by linarith : 0 < x-1/2)).mp hn
    rw [edge,if_pos h.le,ramp,min_eq_left (le_max_of_le_right (by linarith))]

theorem ramp_bounds {n : ℝ} (hn : 0 ≤ n) (x : ℝ) :
    ramp 0 n x ≤ edge x ∧ edge x ≤ ramp 1 n x := by
  unfold edge ramp
  split_ifs with h
  · refine ⟨min_le_left _ _, le_min le_rfl (le_max_of_le_right ?_)⟩
    exact le_add_of_nonneg_right (mul_nonneg hn (sub_nonneg.mpr h))
  · rw [zero_add,max_eq_left (mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr (le_of_not_ge h)))]
    exact ⟨min_le_right _ _,le_min zero_le_one (le_max_left _ _)⟩

theorem ramp_cont (c n : ℝ) : Continuous (ramp c n) := by unfold ramp; fun_prop
theorem edge_cont_ae {B : Law} (hb : Good B)
    (hx : ∀ᵐ t ∂B.m, B.x t ≠ 1/2) {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) :
    Tendsto (fun n => test B (fun x => g x * ramp c n x)) atTop
      (𝓝 (test B (fun x => g x * edge x))) := by
  unfold test
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖B.p t * g (B.x t)‖)
  · exact Eventually.of_forall fun n =>
      (test_int hb (hg.mul (ramp_cont c n))).aestronglyMeasurable
  · refine Eventually.of_forall fun n => ae_of_all _ fun t => ?_
    have l : ramp c n (B.x t) ∈ Icc 0 1 :=
      ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    rw [← mul_assoc,norm_mul, Real.norm_of_nonneg l.1]
    exact mul_le_of_le_one_right (norm_nonneg _) l.2
  · exact (test_int hb hg).norm
  · filter_upwards [hx] with t ht
    exact ((ramp_lim c ht).const_mul _).const_mul _

theorem cut_int {B : Law} (hb : Good B) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun t => B.p t * (g (B.x t) * edge (B.x t))) B.m := by
  have he : Measurable edge := by
    unfold edge
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  refine (test_int hb hg).norm.mono' (hb.weight.aestronglyMeasurable.mul
    (((hg.measurable.mul he).comp hb.meas).aestronglyMeasurable)) ?_
  filter_upwards with t
  unfold edge
  split_ifs <;> simp
  positivity

theorem weak_cut {A : ℝ → Law} {B : Law} (ha : ∀ᶠ s in 𝓝[>] 0, Good (A s))
    (hb : Good B) (hx : ∀ᵐ t ∂B.m, B.x t ≠ 1/2)
    (weakly : ∀ f : ℝ → ℝ, Continuous f → weak A B f)
    {g : ℝ → ℝ} (hg : Continuous g) (hn : ∀ x, 0 ≤ g x) :
    weak A B (fun x => g x * edge x) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨n,hn0,h⟩ := ((eventually_ge_atTop (0:ℝ)).and
      ((edge_cont_ae hb hx hg 0).eventually (lt_mem_nhds hy))).exists
    have w := weakly _ (hg.mul (ramp_cont 0 n))
    unfold weak at w
    filter_upwards [ha,w.eventually (lt_mem_nhds h)] with s hs hl
    refine lt_of_lt_of_le hl (integral_mono_ae (test_int hs (hg.mul (ramp_cont 0 n)))
      (cut_int hs hg) ?_)
    filter_upwards [hs.nn] with t ht
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (ramp_bounds hn0 _).1 (hn _)) ht
  · intro y hy
    obtain ⟨n,hn0,h⟩ := ((eventually_ge_atTop (0:ℝ)).and
      ((edge_cont_ae hb hx hg 1).eventually (gt_mem_nhds hy))).exists
    have w := weakly _ (hg.mul (ramp_cont 1 n))
    unfold weak at w
    filter_upwards [ha,w.eventually (gt_mem_nhds h)] with s hs hl
    refine lt_of_le_of_lt (integral_mono_ae (cut_int hs hg)
      (test_int hs (hg.mul (ramp_cont 1 n))) ?_) hl
    filter_upwards [hs.nn] with t ht
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (ramp_bounds hn0 _).2 (hn _)) ht


def undo (x : ℝ) :=
  Real.sqrt (1/(max x (1/4))-1)/(2*max x (1/4))

theorem undo_cont : Continuous undo := by
  have hm (x : ℝ) : 0 < max x (1/4) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  unfold undo
  fun_prop (disch := intro x; have := hm x; positivity)

theorem undo_nn (x : ℝ) : 0 ≤ undo x := by
  have hm : 0 < max x (1/4) := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  unfold undo
  positivity

theorem coord_cut {s w : ℝ} (hw : 0 < w) (hs : 0 < s) :
    1/2 ≤ coord s w ↔ w ≤ s := by
  unfold coord
  rw [le_div_iff₀ (by positivity)]
  constructor
  · intro h
    by_contra! e
    nlinarith
  · intro h
    nlinarith

theorem undo_cut {s w : ℝ} (hw : 0 < w) (hs : 0 < s) :
    dens s w * (undo (coord s w) * edge (coord s w)) =
      (Ioc 0 s).indicator (fun _ => 1/s^2) w := by
  rw [edge]
  split_ifs with e
  · rw [indicator_of_mem (show w ∈ Ioc 0 s from ⟨hw,(coord_cut hw hs).mp e⟩),
      mul_one,undo,max_eq_left (by linarith)]
    have eq : 1/coord s w - 1 = (w/s)^2 := by unfold coord; field_simp; ring
    rw [eq, Real.sqrt_sq (by positivity)]
    unfold dens coord
    field_simp
  · rw [indicator_of_notMem (show w ∉ Ioc 0 s from fun m => e ((coord_cut hw hs).mpr m.2))]
    simp

theorem scaled_cut {μ : Measure ℝ} (h : Inelastic μ) {s : ℝ} (hs : 0 < s) :
    test (scaled μ s) (fun x => undo x * edge x) = μ.real (Ioc 0 s)/s^2 := by
  calc
    _ = ∫ w, (Ioc 0 s).indicator (fun _ => 1/s^2) w ∂μ :=
      integral_congr_ae (h.positive.mono fun _ hw => undo_cut hw hs)
    _ = _ := by rw [integral_indicator measurableSet_Ioc,setIntegral_const, smul_eq_mul]; ring

theorem ref_cut (b : ℝ) :
    test (refLaw b) (fun x => undo x * edge x) = b/(2*Real.pi) := by
  calc
    _ = ∫ w in Ioi (0:ℝ), (Ioc 0 1).indicator (fun w => (b/Real.pi)*w) w := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      change 0 < w at hw
      change (2*b/Real.pi)*(1+w^2)⁻¹ * (undo (coord 1 w) * edge (coord 1 w)) = _
      have e : (2*b/Real.pi)*(1+w^2)⁻¹ = b/Real.pi*w*dens 1 w := by
        unfold dens
        field_simp
        ring
      rw [e,mul_assoc,undo_cut hw one_pos]
      by_cases q : w ∈ Ioc (0:ℝ) 1 <;> simp [q]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right Ioc_subset_Ioi_self,
        integral_const_mul,← intervalIntegral.integral_of_le zero_le_one,integral_id]
      ring

theorem integrated {μ : Measure ℝ} (h : Inelastic μ) (hi : Integrable (fun w => 2/w) μ)
    {b : ℝ} (hb : 0 ≤ b) (lim : Tendsto (fun s => loss μ s / s) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun s => μ.real (Ioc 0 s) / s^2) (𝓝[>] 0) (𝓝 (b/(2*Real.pi))) := by
  have he : ∀ᵐ t ∂(refLaw b).m, (refLaw b).x t ≠ 1/2 := by
    apply ae_restrict_of_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) (1:ℝ)),
      measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := volume) (-1:ℝ))] with w h1 h2
    change w ≠ 1 at h1
    change w ≠ -1 at h2
    change 1^2/(w^2+1^2) ≠ 1/2
    intro ew
    field_simp at ew
    have q : (w-1)*(w+1) = 0 := by linarith
    exact (mul_ne_zero (sub_ne_zero.mpr h1) (by intro hn; apply h2; linarith)) q
  have l := weak_cut (A := scaled μ)
    (Eventually.mono self_mem_nhdsWithin fun _ hs => good_scaled h hi hs)
    (good_ref hb) he (fun _ => weak_scaled h hi hb lim) undo_cont undo_nn
  unfold weak at l
  rw [ref_cut] at l
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact scaled_cut h hs

end Passive
end
end

/-! The exact normal form, including the contribution of small and vanishing responses. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace Passive
variable {H : Type*} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} {u : H → ℝ} {U α : ℝ} {J : ℝ → H → ℝ}

def cube (α d x : ℝ) := x^3/(1+α*x*d)
def remainder (α d x j : ℝ) := x^2*j/((1+α*x*d)*(1+x*(α*d+j)))
def resp (α d x j : ℝ) := x/(1+x*(α*d+j))

structure Dyson (μ : Measure ℝ) (ν : Measure H) (u : H → ℝ) (U α : ℝ)
    (J : ℝ → H → ℝ) : Prop extends Static μ ν u U where
  inelastic : Inelastic μ
  chi : Integrable (fun w => 2/w) μ
  static_eq : (∫ w, 2/w ∂μ) = ∫ h, u h ∂ν
  nn : 0 ≤ α
  measurable : ∀ s, 0 < s → Measurable (J s)
  incr : ∀ s, 0 < s → ∀ᵐ h ∂ν, 0 ≤ J s h
  dyson : ∀ s, 0 < s → axis μ s = ∫ h, resp α (loss μ s) (u h) (J s h) ∂ν

theorem scalar_form {d x j : ℝ} (ha : 0 ≤ α) (hd : 0 ≤ d) (hx : 0 ≤ x) (hj : 0 ≤ j) :
    remainder α d x j =
      (x - resp α d x j) - (α*d)*x^2 + (α^2*d^2)*cube α d x := by
  unfold remainder resp cube
  field_simp
  ring

variable (a : Dyson μ ν u U α J)
include a

theorem cube_int {s : ℝ} (hs : 0 < s) :
    Integrable (fun h => cube α (loss μ s) (u h)) ν := by
  have hm := a.meas
  apply (static_pow a.toStatic 3).mono' (Measurable.aestronglyMeasurable (by unfold cube; fun_prop))
  filter_upwards [a.range_u] with h hh
  have hx := hh.1
  have hd := loss_pos a.inelastic a.chi hs
  have ha := a.nn
  unfold cube
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))

theorem normal_form {s : ℝ} (hs : 0 < s) :
    (1-loading ν u α)*loss μ s + α^2*(loss μ s)^2*
      (∫ h, cube α (loss μ s) (u h) ∂ν) =
      ∫ h, remainder α (loss μ s) (u h) (J s h) ∂ν := by
  have hu : Integrable u ν := by simpa using static_pow a.toStatic 1
  have hd := loss_pos a.inelastic a.chi hs
  have ha := a.nn
  have hr : Integrable (fun h => resp α (loss μ s) (u h) (J s h)) ν := by
    have hm := a.meas
    have hj := a.measurable s hs
    apply hu.mono' (Measurable.aestronglyMeasurable (by unfold resp; fun_prop))
    filter_upwards [a.range_u,a.incr s hs] with h hh he
    have hx := hh.1
    unfold resp
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self hx (le_add_of_nonneg_right (by positivity))
  have ht : loss μ s = (∫ h, u h ∂ν) - ∫ h, resp α (loss μ s) (u h) (J s h) ∂ν :=
    (congrArg₂ (· - ·) a.static_eq (a.dyson s hs))
  have h1 : Integrable (fun h => u h - resp α (loss μ s) (u h) (J s h)) ν := hu.sub hr
  have h2 := (static_pow a.toStatic 2).const_mul (α*loss μ s)
  have h3 := (cube_int a hs).const_mul (α^2*(loss μ s)^2)
  have h12 : Integrable (fun h => u h - resp α (loss μ s) (u h) (J s h) -
      α*loss μ s*(u h)^2) ν := h1.sub h2
  have e : (∫ h, remainder α (loss μ s) (u h) (J s h) ∂ν) =
      ∫ h, (u h - resp α (loss μ s) (u h) (J s h)) - (α*loss μ s)*(u h)^2 +
        α^2*(loss μ s)^2*cube α (loss μ s) (u h) ∂ν := by
    apply integral_congr_ae
    filter_upwards [a.range_u,a.incr s hs] with h hh he
    exact scalar_form ha hd.le hh.1 he
  rw [e,integral_add h12 h3,integral_sub h1 h2,integral_sub hu hr,
    integral_const_mul,integral_const_mul, ← ht,loading]
  ring

theorem cube_limit :
    Tendsto (fun s => ∫ h, cube α (loss μ s) (u h) ∂ν) (𝓝[>] 0)
      (𝓝 (∫ h, (u h)^3 ∂ν)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun h => (u h)^3)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (cube_int a hs).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    filter_upwards [a.range_u] with h hh
    have hx := hh.1
    have ha := a.nn
    have hd := loss_pos a.inelastic a.chi hs
    unfold cube
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))
  · exact static_pow a.toStatic 3
  · filter_upwards with h
    have q := (loss_small a.inelastic a.chi).const_mul (α*u h)
    simpa [cube] using! (tendsto_const_nhds (x := (u h)^3)).div (q.const_add 1) (by simp)

theorem loading_le : loading ν u α ≤ 1 := by
  have b : Tendsto (fun s => 1-loading ν u α + α^2*loss μ s*
      (∫ h, cube α (loss μ s) (u h) ∂ν)) (𝓝[>] 0) (𝓝 (1-loading ν u α)) := by
    simpa using (((loss_small a.inelastic a.chi).const_mul (α^2)).mul
      (cube_limit a)).const_add (1-loading ν u α)
  apply sub_nonneg.mp
  apply ge_of_tendsto b
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hd := loss_pos a.inelastic a.chi hs
  have ha := a.nn
  apply (mul_nonneg_iff_of_pos_right hd).mp
  rw [show (1-loading ν u α + α^2*loss μ s*(∫ h, cube α (loss μ s) (u h) ∂ν))*loss μ s =
    (1-loading ν u α)*loss μ s + α^2*(loss μ s)^2*(∫ h, cube α (loss μ s) (u h) ∂ν) by ring,
    normal_form a hs]
  apply integral_nonneg_of_ae
  filter_upwards [a.incr s hs,a.range_u] with h hj hu
  have hx := hu.1
  unfold remainder
  positivity
end Passive
end
end

/-! Marginal branch downstream of the proper and faster-bath moment bounds. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace Passive

variable {H : Type*} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} {u : H → ℝ} {U α N₂ : ℝ} {J : ℝ → H → ℝ} {A : H → ℝ}

structure Moments (ν : Measure H) (u : H → ℝ) (J : ℝ → H → ℝ) (A : H → ℝ) (N₂ : ℝ) : Prop where
  positive : ∀ᵐ h ∂ν, 0 < u h → 0 < A h + N₂
  finite : Integrable (fun h => u h ^ 2 * (A h + N₂)) ν
  leading : ∀ᵐ h ∂ν, 0 < u h → Tendsto (fun s => J s h / s^2) (𝓝[>] 0) (𝓝 (A h + N₂))
  dom : ∃ D, Integrable D ν ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᵐ h ∂ν,
    u h ^ 2 * J s h / (1 + u h * J s h) ≤ D h * s^2

def coefficient (ν : Measure H) (u A : H → ℝ) (N₂ α : ℝ) :=
  Real.sqrt ((∫ h, u h ^ 2 * (A h + N₂) ∂ν)/(α^2 * ∫ h, u h ^ 3 ∂ν))

theorem scaled_remainder {x j d s : ℝ} (hx : 0 ≤ x) (hj : 0 ≤ j) (hd : 0 ≤ d)
    (ha : 0 ≤ α) (hs : 0 < s) :
    ‖remainder α d x j / s^2‖ ≤ (x^2*j/(1+x*j))/s^2 := by
  unfold remainder
  rw [Real.norm_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by positivity)) hx))
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))

theorem point_limit {x L : ℝ} {j d : ℝ → ℝ} (α : ℝ) (hx : 0 ≤ x)
    (hd : Tendsto d (𝓝[>] 0) (𝓝 0))
    (hj : 0 < x → Tendsto (fun s => j s / s^2) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun s => remainder α (d s) x (j s) / s^2) (𝓝[>] 0) (𝓝 (x^2 * L)) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [remainder]
  have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have zero : Tendsto j (𝓝[>] 0) (𝓝 0) := by
    have b := (hj h).mul (hs.pow 2)
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at b
    apply b.congr'
    filter_upwards [self_mem_nhdsWithin] with s he
    exact div_mul_cancel₀ _ (pow_ne_zero _ (show 0 < s from he).ne')
  have v := (((hd.const_mul (α*x)).const_add 1).mul
    ((((hd.const_mul α).add zero).const_mul x).const_add 1))
  have l := ((hj h).const_mul (x^2)).div v (by simp)
  simp only [mul_zero, add_zero, mul_one, div_one] at l
  apply l.congr'
  filter_upwards with s
  unfold remainder
  simp only [Pi.div_apply]
  rw [← mul_div_assoc,div_right_comm]

variable (a : Dyson μ ν u U α J) (m : Moments ν u J A N₂)
include a m

omit [IsProbabilityMeasure ν] in
theorem numerator_limit :
    Tendsto (fun s => (∫ h, remainder α (loss μ s) (u h) (J s h) ∂ν)/s^2)
      (𝓝[>] 0) (𝓝 (∫ h, u h^2*(A h+N₂) ∂ν)) := by
  obtain ⟨D,hD,b⟩ := m.dom
  simp only [← integral_div]
  apply tendsto_integral_filter_of_dominated_convergence D
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have hm := a.meas
    have hj := a.measurable s hs
    apply Measurable.aestronglyMeasurable
    unfold remainder
    fun_prop
  · filter_upwards [self_mem_nhdsWithin,b] with s hs hb
    have hd := loss_pos a.inelastic a.chi hs
    filter_upwards [a.range_u,a.incr s hs,hb] with h hx hj he
    exact (scaled_remainder hx.1 hj hd.le a.nn hs).trans
      ((div_le_iff₀ (pow_pos (show 0 < s from hs) 2)).mpr he)
  · exact hD
  · filter_upwards [a.range_u,m.leading] with h hx hj
    exact point_limit α hx.1 (loss_small a.inelastic a.chi) hj

theorem coeff_pos (crit : loading ν u α = 1) :
    0 < α ∧ 0 < (∫ h, u h ^ 3 ∂ν) ∧ 0 < (∫ h, u h ^ 2 * (A h+N₂) ∂ν) := by
  unfold loading at crit
  have hp : 0 < α := lt_of_le_of_ne a.nn (by intro e; rw [← e,zero_mul] at crit; norm_num at crit)
  have ph : 0 < ∫ h, u h ^ 2 ∂ν := (mul_pos_iff_of_pos_left hp).mp (by rw [crit]; norm_num)
  have hh := (integral_pos_iff_support_of_nonneg_ae (ae_of_all ν (fun h => sq_nonneg (u h)))
    (static_pow a.toStatic 2)).mp ph
  refine ⟨hp,?_,?_⟩
  · apply (integral_pos_iff_support_of_nonneg_ae
      (a.range_u.mono fun _ hx => pow_nonneg hx.1 3) (static_pow a.toStatic 3)).mpr
    apply hh.trans_le
    apply measure_mono
    intro i hi
    exact pow_ne_zero 3 (fun e => hi (by simp [e]))
  · have z : ∀ᵐ h ∂ν, 0 ≤ u h ^ 2 * (A h+N₂) := by
      filter_upwards [a.range_u,m.positive] with h hx hj
      rcases hx.1.eq_or_lt with e | e
      · simp [← e]
      · exact mul_nonneg (sq_nonneg _) (hj e).le
    apply (integral_pos_iff_support_of_nonneg_ae z m.finite).mpr
    apply hh.trans_le
    apply measure_mono_ae
    filter_upwards [a.range_u,m.positive] with h hx hj
    intro he
    have p : 0 < u h := lt_of_le_of_ne hx.1 (fun e => he (by simp [← e]))
    exact mul_ne_zero (pow_ne_zero 2 p.ne') (hj p).ne'

theorem critical_slope (crit : loading ν u α = 1) :
    0 < coefficient ν u A N₂ α ∧
    Tendsto (fun s => loss μ s/s) (𝓝[>] 0) (𝓝 (coefficient ν u A N₂ α)) := by
  obtain ⟨ha,hc,hn⟩ := coeff_pos a m crit
  have p : 0 < α^2*(∫ h, u h^3 ∂ν) := mul_pos (sq_pos_of_pos ha) hc
  refine ⟨Real.sqrt_pos.mpr (div_pos hn p),?_⟩
  have t := (cube_limit a).const_mul (α^2)
  have l := (numerator_limit a m).div t p.ne'
  have sq : Tendsto (fun s => (loss μ s / s)^2) (𝓝[>] 0)
      (𝓝 ((∫ h, u h^2*(A h+N₂) ∂ν)/(α^2*(∫ h, u h^3 ∂ν)))) := by
    apply l.congr'
    filter_upwards [self_mem_nhdsWithin,t.eventually (lt_mem_nhds p)] with s hs he
    have b := normal_form a hs
    rw [crit,sub_self,zero_mul,zero_add] at b
    simp only [Pi.div_apply,← b,div_pow]
    rw [show α^2 * loss μ s ^ 2 * (∫ h, cube α (loss μ s) (u h) ∂ν) =
      (loss μ s)^2*(α^2*(∫ h, cube α (loss μ s) (u h) ∂ν)) by ring,
      div_right_comm,mul_div_cancel_right₀ _ he.ne']
  apply sq.sqrt.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact Real.sqrt_sq (div_nonneg (loss_pos a.inelastic a.chi hs).le (show 0 < s from hs).le)

theorem critical_integrated (crit : loading ν u α = 1) :
    let B := coefficient ν u A N₂ α
    0 < B ∧ Tendsto (fun s => loss μ s / s) (𝓝[>] 0) (𝓝 B) ∧
      Tendsto (fun s => μ.real (Ioc 0 s) / s^2) (𝓝[>] 0) (𝓝 (B/(2*Real.pi))) := by
  obtain ⟨p,l⟩ := critical_slope a m crit
  exact ⟨p,l,integrated a.inelastic a.chi p.le l⟩

end Passive
end
end

/-! The Laplace test is continuous, even at the compactification point. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace Passive

def shape (u : ℝ) := (u * Real.exp (-u) + u^3 * Real.exp (-u))/2
def lap (x : ℝ) := shape (Real.sqrt (1/x-1))

theorem lap_cont : Continuous lap := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst x
    have hz : lap 0 = 0 := by simp [lap,shape,Real.sqrt_eq_zero_of_nonpos]
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · unfold ContinuousWithinAt
      rw [hz]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      have h : 1/x-1 ≤ 0 := sub_nonpos.mpr ((div_nonpos_of_nonneg_of_nonpos
        zero_le_one (show x < 0 from hx).le).trans zero_le_one)
      rw [lap,Real.sqrt_eq_zero_of_nonpos h]
      simp [shape]
    · have d : Tendsto (fun x : ℝ => Real.sqrt (1/x-1)) (𝓝[>] 0) atTop := by
        simp only [one_div]
        have q : Tendsto (fun x : ℝ => x⁻¹ - 1) (𝓝[>] 0) atTop := by
          apply tendsto_atTop.2
          intro b
          filter_upwards [(show Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) atTop from tendsto_inv_nhdsGT_zero).eventually (eventually_ge_atTop (b+1))] with x h
          exact le_sub_iff_add_le.mpr h
        exact Real.tendsto_sqrt_atTop.comp q
      have u : Tendsto shape atTop (𝓝 0) := by
        simpa [shape,pow_one] using! ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3)).div_const (2:ℝ)
      unfold ContinuousWithinAt
      rw [hz]
      exact u.comp d
  · unfold lap shape
    fun_prop (disch := assumption)

theorem lap_coord {s w : ℝ} (hw : 0 < w) (hs : 0 < s) :
    lap (coord s w) = shape (w/s) := by
  have eq : 1/coord s w - 1 = (w/s)^2 := by unfold coord; field_simp; ring
  rw [lap,eq,Real.sqrt_sq (by positivity)]

theorem exp_moment_one :
    (∫ x in Ioi (0:ℝ), x * Real.exp (-x)) = 1 := by
  have v : Tendsto (fun x => -(x*Real.exp (-x)+Real.exp (-x))) atTop (𝓝 0) := by
    simpa using! ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0)).neg
  have hd : ∀ x ∈ Ici (0:ℝ), HasDerivAt (fun x => -(x*Real.exp (-x)+Real.exp (-x)))
      (x * Real.exp (-x)) x := by
    intro x _
    have h := (hasDerivAt_id' x).neg.exp
    convert! (((hasDerivAt_id' x).mul h).add h).neg using 1
    simp only [Pi.neg_apply]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun x hx =>
    mul_nonneg (le_of_lt hx) (Real.exp_pos _).le) v]
  simp

theorem lap_limit {μ : Measure ℝ} (h : Inelastic μ) (hi : Integrable (fun w => 2/w) μ)
    {b : ℝ} (hb : 0 ≤ b) (lim : Tendsto (fun s => loss μ s/s) (𝓝[>] 0) (𝓝 b)) :
    Tendsto (fun t => t^2 * line μ t) atTop (𝓝 (b/Real.pi)) := by
  have l := weak_scaled h hi hb lim lap_cont
  have z : test (refLaw b) lap = b/Real.pi := by
    calc
      _ = ∫ w in Ioi (0:ℝ), (b/Real.pi)*(w*Real.exp (-w)) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
        change (2*b/Real.pi)*(1+w^2)⁻¹ * lap (coord 1 w) = _
        rw [lap_coord hw one_pos,div_one,shape]
        field_simp
      _ = _ := by rw [integral_const_mul,exp_moment_one,mul_one]
  unfold weak at l
  rw [z] at l
  apply (l.comp tendsto_inv_atTop_nhdsGT_zero).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change test (scaled μ t⁻¹) lap = t^2*line μ t
  rw [line,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h.positive] with w hw
  change dens t⁻¹ w * lap (coord t⁻¹ w) = _
  rw [lap_coord hw (inv_pos.mpr ht),shape,div_inv_eq_mul,abs_of_pos ht,neg_mul]
  unfold dens
  field_simp
  ring
end Passive
end
end

/-! Spectral scope. Removal via a scalar representation and the invisible endpoint. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Passive

theorem sign_from_spectrum {z : ℂ} (hz : 0 < z.im) {α : ℝ} {S a : ℂ}
    (σ : Measure ℝ) (hi : Integrable (fun y : ℝ => ((y:ℂ)+z)⁻¹) σ)
    (ne : (∫ y : ℝ, ((y:ℂ)+z)⁻¹ ∂σ) ≠ 0)
    (dyson : (∫ y : ℝ, ((y:ℂ)+z)⁻¹ ∂σ)⁻¹ = a⁻¹ + (α:ℂ)*S) :
    Removes α S a :=
  Or.inr ⟨_,ne,stieltjes_passive hz hi,dyson⟩

theorem elastic_invisible (μ : Measure ℝ) [IsFiniteMeasure μ] {z : ℂ}
    (hz : 0 < z.im) (q : ℝ≥0∞) (hq : q ≠ ∞) :
    response (μ + q • Measure.dirac (0:ℝ)) z = response μ z := by
  have hi : Integrable (kernel z) (q • Measure.dirac (0:ℝ)) :=
    (integrable_dirac (f := kernel z) (a := (0:ℝ)) (by simp [kernel])).smul_measure hq
  rw [response,integral_add_measure (kernel_integrable μ hz) hi,integral_smul_measure,
    integral_dirac]
  simp [kernel,response]

theorem zero_loading_atom : ∃ (μ : Measure ℝ) (_ : IsFiniteMeasure μ)
    (F : ℂ → Unit → ℂ), Channel μ 0 (Measure.dirac ()) F ∧ μ {1} ≠ 0 := by
  let μ := Measure.dirac (1:ℝ)
  have h : Inelastic μ := ⟨by simp [μ],by simp [μ]⟩
  refine ⟨μ,inferInstance,fun z _ => response μ z,⟨h,?_,?_,?_⟩,by simp [μ]⟩
  · exact fun _ _ => integrable_const _
  · intro z _
    simp
  · intro z hz
    have hn := strict_sign h hz
    exact ae_of_all _ fun _ => Or.inr ⟨response μ z,
      fun e => by rw [e,Complex.zero_im] at hn; exact lt_irrefl _ hn, hn.le, by simp⟩
end Passive
end
end

/-! Conditional analytic conclusions. The renewal and moment inputs are branch-specific. -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace Passive

theorem analytic_branches {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsFiniteMeasure μ] {u : H → ℝ} {U k α N₂ : ℝ}
    {J : ℝ → H → ℝ} {A : H → ℝ} {F : ℂ → H → ℂ}
    (realAxis : Dyson μ ν u U α J) (hk : 0 ≤ k)
    (complexAxis : 0 < α → Channel μ α ν F)
    (weightedRenewal : loading ν u α < 1 → Trial μ ν u k α)
    (properMoments : loading ν u α = 1 → Moments ν u J A N₂) :
    loading ν u α ≤ 1 ∧ μ {0} = 0 ∧
    (loading ν u α < 1 → Gap μ ∧ ExpMoment μ) ∧
    (0 < α →
      (∀ z : ℂ, 0 < z.im → (∫ t, ‖F z t‖^2 ∂ν) ≤ 1/α ∧ ‖response μ z‖ ≤ 1/Real.sqrt α) ∧
      μ ≤ ENNReal.ofReal (1/(Real.pi * Real.sqrt α)) • (volume : Measure ℝ) ∧
      μ ≪ volume ∧ volume.withDensity (μ.rnDeriv volume) = μ ∧
      (∀ᵐ w ∂volume, μ.rnDeriv volume w ≤ ENNReal.ofReal (1/(Real.pi * Real.sqrt α))) ∧
      ∀ w : ℝ, μ {w} = 0) ∧
    (loading ν u α = 1 →
      let B := coefficient ν u A N₂ α
      0 < B ∧
      Tendsto (fun s => loss μ s/s) (𝓝[>] 0) (𝓝 B) ∧
      Tendsto (fun s => μ.real (Ioc 0 s) / s^2) (𝓝[>] 0) (𝓝 (B/(2*Real.pi))) ∧
      Tendsto (fun t => t^2 * line μ t) atTop (𝓝 (B/Real.pi))) := by
  refine ⟨loading_le realAxis,no_zero realAxis.inelastic,
    fun r => stable_gap realAxis.inelastic realAxis.toStatic hk realAxis.nn r (weightedRenewal r),
    fun p => passive_density (complexAxis p) p,?_⟩
  intro r
  obtain ⟨p,l,c⟩ := critical_integrated realAxis (properMoments r) r
  exact ⟨p,l,c,lap_limit realAxis.inelastic realAxis.chi p.le l⟩
end Passive
end
end

/-! Kernel dependencies of all named results. -/
#print Passive.Inelastic
#print Passive.Channel
#print Passive.Static
#print Passive.Law
#print Passive.Good
#print Passive.Dyson
#print Passive.Moments
#check Passive.inverse_sign
#print axioms Passive.inverse_sign
#check Passive.feedback
#print axioms Passive.feedback
#check Passive.jensen
#print axioms Passive.jensen
#check Passive.bound
#print axioms Passive.bound
#check Passive.denom_bound
#print axioms Passive.denom_bound
#check Passive.denom_ne
#print axioms Passive.denom_ne
#check Passive.kernel_negative
#print axioms Passive.kernel_negative
#check Passive.stieltjes_sign
#print axioms Passive.stieltjes_sign
#check Passive.stieltjes_passive
#print axioms Passive.stieltjes_passive
#check Passive.no_zero
#print axioms Passive.no_zero
#check Passive.kernel_integrable
#print axioms Passive.kernel_integrable
#check Passive.strict_sign
#print axioms Passive.strict_sign
#check Passive.channel_bound
#print axioms Passive.channel_bound
#check Passive.upper_point
#print axioms Passive.upper_point
#check Passive.reflected
#print axioms Passive.reflected
#check Passive.diff_pos
#print axioms Passive.diff_pos
#check Passive.measurable_smooth
#print axioms Passive.measurable_smooth
#check Passive.poisson_cont
#print axioms Passive.poisson_cont
#check Passive.poisson_integral
#print axioms Passive.poisson_integral
#check Passive.step_limit
#print axioms Passive.step_limit
#check Passive.diff_integral_limit
#print axioms Passive.diff_integral_limit
#check Passive.lower_open
#print axioms Passive.lower_open
#check Passive.smoothing
#print axioms Passive.smoothing
#check Passive.open_estimate
#print axioms Passive.open_estimate
#check Passive.inversion
#print axioms Passive.inversion
#check Passive.density_bound
#print axioms Passive.density_bound
#check Passive.passive_density
#print axioms Passive.passive_density
#check Passive.line_int
#print axioms Passive.line_int
#check Passive.line_nn
#print axioms Passive.line_nn
#check Passive.continuous_line
#print axioms Passive.continuous_line
#check Passive.slow
#print axioms Passive.slow
#check Passive.slow_integral
#print axioms Passive.slow_integral
#check Passive.slow_null
#print axioms Passive.slow_null
#check Passive.gap_iff
#print axioms Passive.gap_iff
#check Passive.cap_int
#print axioms Passive.cap_int
#check Passive.cap_cont
#print axioms Passive.cap_cont
#check Passive.stop
#print axioms Passive.stop
#check Passive.static_pow
#print axioms Passive.static_pow
#check Passive.scalar_trial
#print axioms Passive.scalar_trial
#check Passive.stable_gap
#print axioms Passive.stable_gap
#check Passive.test_int
#print axioms Passive.test_int
#check Passive.test_err
#print axioms Passive.test_err
#check Passive.test_lin
#print axioms Passive.test_lin
#check Passive.weak_lin
#print axioms Passive.weak_lin
#check Passive.weak_close
#print axioms Passive.weak_close
#check Passive.continuous_res
#print axioms Passive.continuous_res
#check Passive.weak_res
#print axioms Passive.weak_res
#check Passive.weak_all
#print axioms Passive.weak_all
#check Passive.coord_range
#print axioms Passive.coord_range
#check Passive.axis_int
#print axioms Passive.axis_int
#check Passive.real_response
#print axioms Passive.real_response
#check Passive.loss_small
#print axioms Passive.loss_small
#check Passive.dens_eq
#print axioms Passive.dens_eq
#check Passive.good_scaled
#print axioms Passive.good_scaled
#check Passive.mass_scaled
#print axioms Passive.mass_scaled
#check Passive.loss_pos
#print axioms Passive.loss_pos
#check Passive.good_ref
#print axioms Passive.good_ref
#check Passive.test_ref
#print axioms Passive.test_ref
#check Passive.weak_scaled
#print axioms Passive.weak_scaled
#check Passive.ramp_lim
#print axioms Passive.ramp_lim
#check Passive.ramp_bounds
#print axioms Passive.ramp_bounds
#check Passive.ramp_cont
#print axioms Passive.ramp_cont
#check Passive.edge_cont_ae
#print axioms Passive.edge_cont_ae
#check Passive.cut_int
#print axioms Passive.cut_int
#check Passive.weak_cut
#print axioms Passive.weak_cut
#check Passive.undo_cont
#print axioms Passive.undo_cont
#check Passive.undo_nn
#print axioms Passive.undo_nn
#check Passive.coord_cut
#print axioms Passive.coord_cut
#check Passive.undo_cut
#print axioms Passive.undo_cut
#check Passive.scaled_cut
#print axioms Passive.scaled_cut
#check Passive.ref_cut
#print axioms Passive.ref_cut
#check Passive.integrated
#print axioms Passive.integrated
#check Passive.scalar_form
#print axioms Passive.scalar_form
#check Passive.cube_int
#print axioms Passive.cube_int
#check Passive.normal_form
#print axioms Passive.normal_form
#check Passive.cube_limit
#print axioms Passive.cube_limit
#check Passive.loading_le
#print axioms Passive.loading_le
#check Passive.scaled_remainder
#print axioms Passive.scaled_remainder
#check Passive.point_limit
#print axioms Passive.point_limit
#check Passive.numerator_limit
#print axioms Passive.numerator_limit
#check Passive.coeff_pos
#print axioms Passive.coeff_pos
#check Passive.critical_slope
#print axioms Passive.critical_slope
#check Passive.critical_integrated
#print axioms Passive.critical_integrated
#check Passive.lap_cont
#print axioms Passive.lap_cont
#check Passive.lap_coord
#print axioms Passive.lap_coord
#check Passive.exp_moment_one
#print axioms Passive.exp_moment_one
#check Passive.lap_limit
#print axioms Passive.lap_limit
#check Passive.sign_from_spectrum
#print axioms Passive.sign_from_spectrum
#check Passive.elastic_invisible
#print axioms Passive.elastic_invisible
#check Passive.zero_loading_atom
#print axioms Passive.zero_loading_atom
#check Passive.analytic_branches
#print axioms Passive.analytic_branches
