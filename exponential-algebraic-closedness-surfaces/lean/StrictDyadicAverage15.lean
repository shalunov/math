module
public import StrictDyadicSlope15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace EAC.ResultI.Phase15
def dyadicMean (f:ℝ→ℂ) (T:ℝ):ℂ:=(T:ℂ)⁻¹*(∫x in T..(2*T),f x)

/-- The paper's O(T^{-j}) character cancellation from its actual power asymptotic,
without differentiating an asymptotic equivalence. Includes eventual C² only. -/
theorem dyadic_cancellation (f:ℝ→ℝ) (j:ℕ) {c U:ℝ} (p:c≠0)
    (asym:Tendsto (fun x=>f x/x^(j+1)) atTop (𝓝 c)) (smooth:∀x∈Ioi U,ContDiffAt ℝ 2 f x)
    (mono:MonotoneOn (deriv f) (Ioi U) ∨AntitoneOn (deriv f) (Ioi U)) :
    (∃C:ℝ,0<C ∧∀ᶠ T in atTop,‖dyadicMean (wave f) T‖≤C/T^(j+1)) ∧ Tendsto (dyadicMean (wave f)) atTop (𝓝 0) := by
  obtain ⟨k,kp,slow⟩:=signed_slope f j p asym (fun x hx=>(smooth x hx).differentiableAt (by norm_num)) mono
  obtain ⟨M,bound⟩:=eventually_atTop.mp slow
  let C:=4/k
  have pos:0<C:=by dsimp [C]; positivity
  have good:∀ᶠ T in atTop,‖dyadicMean (wave f) T‖≤C/T^(j+1):=by
    filter_upwards [eventually_ge_atTop M,eventually_gt_atTop U,eventually_gt_atTop (0:ℝ)] with T mt ut tp
    have bd:=first_derivative_test f ut (show T≤2*T by linarith) (mul_pos kp (pow_pos tp j)) smooth mono
      (fun x hx=>(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tp.le hx.1 j) kp.le).trans (bound x (mt.trans hx.1)))
    rw [dyadicMean,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp]
    refine (mul_le_mul_of_nonneg_left bd (inv_nonneg.mpr tp.le)).trans_eq ?_
    dsimp [C];rw [pow_succ];ring
  refine ⟨⟨C,pos,good⟩,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  apply squeeze_zero' (.of_forall fun _=>norm_nonneg _) good
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : j+1≠0))
end EAC.ResultI.Phase15
end
