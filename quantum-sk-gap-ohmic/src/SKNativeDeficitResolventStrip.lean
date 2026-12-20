module
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal Classical
namespace SKCold.Deficit

def rowIndex (n : ℕ) : ℝ := (n:ℝ)+1

theorem rowIndex_pos (n : ℕ) : 0<rowIndex n := by unfold rowIndex; positivity

theorem rowIndex_infty : Tendsto rowIndex atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

def stripFactor (n : ℕ) (w : ℝ) : ℝ := rowIndex n/(w^2+rowIndex n)

def stripped (μ : Measure ℝ) (p n : ℕ) : ℝ := ∫ w,|w|^p*stripFactor n w ∂μ

theorem stripFactor_bounds (n : ℕ) (w : ℝ) : 0≤stripFactor n w ∧ stripFactor n w≤1 := by
  have hp := rowIndex_pos n
  have hd := add_pos_of_nonneg_of_pos (sq_nonneg w) hp
  exact ⟨div_nonneg hp.le hd.le,(div_le_one hd).mpr (le_add_of_nonneg_left (sq_nonneg w))⟩

theorem stripFactor_mono (w : ℝ) : Monotone (fun n=>stripFactor n w) := by
  intro n m hnm
  have h : rowIndex n≤rowIndex m := by
    unfold rowIndex
    have hh : (n:ℝ)≤(m:ℝ) := by exact_mod_cast hnm
    linarith only [hh]
  have hn := rowIndex_pos n
  have hm := rowIndex_pos m
  unfold stripFactor
  apply (div_le_div_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg w) hn)
    (add_pos_of_nonneg_of_pos (sq_nonneg w) hm)).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg w)]

theorem stripFactor_tendsto (w : ℝ) : Tendsto (fun n=>stripFactor n w) atTop (𝓝 1) := by
  have ht : Tendsto (fun n=>w^2+rowIndex n) atTop atTop := by
    simpa only [add_comm] using (rowIndex_infty.atTop_add (tendsto_const_nhds (x:=w^2)))
  have hv := (tendsto_const_nhds (x:=w^2)).div_atTop ht
  have h := tendsto_const_nhds (x:=(1:ℝ)) |>.sub hv
  simp only [sub_zero] at h
  apply h.congr
  intro n
  have hD := add_pos_of_nonneg_of_pos (sq_nonneg w) (rowIndex_pos n)
  unfold stripFactor
  field_simp [hD.ne']
  ring

private theorem stripFactor_measurable (n : ℕ) : Measurable (stripFactor n) :=
  measurable_const.div ((measurable_id.pow_const 2).add measurable_const)

private theorem absPower_measurable (p : ℕ) : Measurable (fun w : ℝ=>|w|^p) :=
  continuous_abs.measurable.pow_const p

theorem stripped_tendsto {μ : Measure ℝ} {p : ℕ} (hI : Integrable (fun w : ℝ=>|w|^p) μ) :
    Tendsto (stripped μ p) atTop (𝓝 (∫ w,|w|^p ∂μ)) := by
  unfold stripped
  refine tendsto_integral_of_dominated_convergence (fun w : ℝ=>|w|^p)
    (fun n=>((absPower_measurable p).mul (stripFactor_measurable n)).aestronglyMeasurable) hI
    (fun n=>Eventually.of_forall fun w=>?_) (Eventually.of_forall fun w=>?_)
  · have hq := stripFactor_bounds n w
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) hq.1)]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) hq.2
  · simpa only [mul_one] using (stripFactor_tendsto w).const_mul (|w|^p)

theorem stripped_next_integrable {μ : Measure ℝ} {p : ℕ}
    (hI : Integrable (fun w : ℝ=>|w|^p) μ) (n : ℕ) :
    Integrable (fun w=>|w|^(p+2)*stripFactor n w) μ := by
  refine (hI.const_mul (rowIndex n)).mono' (((absPower_measurable (p+2)).mul (stripFactor_measurable n)).aestronglyMeasurable)
    (Eventually.of_forall fun w=>?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (stripFactor_bounds n w).1)]
  rw [pow_add,sq_abs,mul_assoc]
  rw [mul_comm (rowIndex n) (|w|^p)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (abs_nonneg _) _)
  unfold stripFactor
  rw [←mul_div_assoc]
  apply (div_le_iff₀ (add_pos_of_nonneg_of_pos (sq_nonneg w) (rowIndex_pos n))).mpr
  nlinarith only [sq_nonneg (rowIndex n)]

/-- Exact resolvent subtraction before taking any high-frequency limit. -/
theorem stripped_subtract {μ : Measure ℝ} {p : ℕ}
    (hI : Integrable (fun w : ℝ=>|w|^p) μ) (n : ℕ) :
    rowIndex n*((∫ w,|w|^p ∂μ)-stripped μ p n)=stripped μ (p+2) n := by
  have hS : Integrable (fun w=>|w|^p*stripFactor n w) μ := by
    refine hI.mono' (((absPower_measurable p).mul (stripFactor_measurable n)).aestronglyMeasurable) (Eventually.of_forall fun w=>?_)
    have hq := stripFactor_bounds n w
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) hq.1)]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) _) hq.2
  unfold stripped
  rw [←integral_sub hI hS,←integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun w=>?_
  have hD := add_pos_of_nonneg_of_pos (sq_nonneg w) (rowIndex_pos n)
  change rowIndex n*(|w|^p-|w|^p*stripFactor n w)=|w|^(p+2)*stripFactor n w
  rw [pow_add,sq_abs]
  unfold stripFactor
  field_simp [hD.ne']
  ring

/-- Conversely a finite real limit of the increasing stripped moments
proves the genuine moment integrable and identifies it. This is the
nonnegative monotone convergence step, not uniform-integrability
assumed on the proper Schur measure. -/
theorem stripped_recovers_moment {μ : Measure ℝ} {p : ℕ} {a : ℝ}
    (hI : ∀ n, Integrable (fun w : ℝ=>|w|^p*stripFactor n w) μ)
    (hL : Tendsto (stripped μ p) atTop (𝓝 a)) :
    Integrable (fun w : ℝ=>|w|^p) μ ∧ (∫ w,|w|^p ∂μ)=a := by
  let F (n : ℕ) (w : ℝ) := ENNReal.ofReal (|w|^p*stripFactor n w)
  have hF (n : ℕ) : Measurable (F n) :=
    ENNReal.measurable_ofReal.comp ((absPower_measurable p).mul (stripFactor_measurable n))
  have hMo : Monotone F := fun n m hnm w=>ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (stripFactor_mono w hnm) (pow_nonneg (abs_nonneg _) _))
  have hP (w : ℝ) : (⨆ n,F n w)=ENNReal.ofReal (|w|^p) := by
    have hl := ENNReal.tendsto_ofReal ((stripFactor_tendsto w).const_mul (|w|^p))
    simp only [mul_one] at hl
    exact tendsto_nhds_unique (tendsto_atTop_iSup (fun n m hnm=>hMo hnm w)) hl
  have hm : (∫⁻ w,ENNReal.ofReal (|w|^p) ∂μ)=⨆ n,∫⁻ w,F n w ∂μ := by
    simp_rw [←hP]
    exact lintegral_iSup hF hMo
  have hEq (n : ℕ) : (∫⁻ w,F n w ∂μ)=ENNReal.ofReal (stripped μ p n) :=
    (ofReal_integral_eq_lintegral_ofReal (hI n) (Eventually.of_forall fun w=>
      mul_nonneg (pow_nonneg (abs_nonneg _) _) (stripFactor_bounds n w).1)).symm
  have hl : Tendsto (fun n=>∫⁻ w,F n w ∂μ) atTop (𝓝 (ENNReal.ofReal a)) := by
    simpa only [hEq] using ENNReal.tendsto_ofReal hL
  have hm' : (∫⁻ w,ENNReal.ofReal (|w|^p) ∂μ)=ENNReal.ofReal a := by
    rw [hm]
    exact tendsto_nhds_unique (tendsto_atTop_iSup (fun n m hnm=>lintegral_mono (hMo hnm))) hl
  have hInt : Integrable (fun w : ℝ=>|w|^p) μ :=
    ⟨(absPower_measurable p).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w=>pow_nonneg (abs_nonneg _) _)).mpr
        (hm'.trans_lt ENNReal.ofReal_lt_top)⟩
  have ha : 0≤a := le_of_tendsto_of_tendsto' tendsto_const_nhds hL (fun n=>by
    unfold stripped
    exact integral_nonneg fun w=>mul_nonneg (pow_nonneg (abs_nonneg _) _) (stripFactor_bounds n w).1)
  refine ⟨hInt,(ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun w=>pow_nonneg (abs_nonneg _) _) ha).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hInt
    (Eventually.of_forall fun w=>pow_nonneg (abs_nonneg _) _),hm']

end SKCold.Deficit
end
#print axioms SKCold.Deficit.stripped_subtract
#print axioms SKCold.Deficit.stripped_recovers_moment
