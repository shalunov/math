module
public import IUPrintedEntropyExtendedLogLimitStock
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal Topology Classical
open Filter MeasureTheory Set
noncomputable section

def logDirectionStep (n : ℕ) : ℝ := entropyEps n / 2

def logDirectionQuotient (t r : ℝ) : ℝ := Real.log (1+t*r)/t

theorem logDirectionStep_pos (n : ℕ) : 0<logDirectionStep n := div_pos (entropyEps_pos n) (by norm_num)
theorem logDirectionStep_le_half (n : ℕ) : logDirectionStep n≤1/2 :=
  div_le_div_of_nonneg_right (entropyEps_le_one n) (by norm_num)

theorem logDirection_den_ge_half {t r : ℝ} (ht : 0<t) (ht' : t≤1/2) (hr : -1≤r) :
    (1/2:ℝ) ≤ 1+t*r := by
  have h := mul_le_mul_of_nonneg_left hr ht.le
  linarith

theorem logDirectionQuotient_squeezed {t r : ℝ} (ht : 0<t) (ht' : t≤1/2) (hr : -1≤r) :
    r/(1+t*r) ≤ logDirectionQuotient t r ∧ logDirectionQuotient t r ≤ r := by
  have hq : 0<1+t*r := (by norm_num : (0:ℝ)<1/2).trans_le (logDirection_den_ge_half ht ht' hr)
  have hUp := Real.log_le_sub_one_of_pos hq
  have hLow := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [Real.log_inv] at hLow
  unfold logDirectionQuotient
  constructor
  · apply (le_div_iff₀ ht).mpr
    have e : r/(1+t*r)*t = 1-(1+t*r)⁻¹ := by
      calc
        _ = (r*t)/(1+t*r) := div_mul_eq_mul_div _ _ _
        _ = ((1+t*r)-1)/(1+t*r) := by congr 1; ring
        _ = (1+t*r)/(1+t*r)-1/(1+t*r) := sub_div _ _ _
        _ = _ := by rw [div_self hq.ne',one_div]
    linarith
  · exact (div_le_iff₀ ht).mpr (by linarith)

theorem logDirectionQuotient_bound {t r M : ℝ} (ht : 0<t) (ht' : t≤1/2) (hr : -1≤r)
    (hM : 0≤M) (hMr : |r|≤M) : |logDirectionQuotient t r|≤2*M := by
  have hq := logDirection_den_ge_half ht ht' hr
  have hq' : 0<1+t*r := (by norm_num : (0:ℝ)<1/2).trans_le hq
  have hlo : -2*M ≤ r/(1+t*r) := by
    apply (le_div_iff₀ hq').mpr
    nlinarith [mul_nonneg hM (show 0≤2*(1+t*r)-1 by linarith), (abs_le.mp hMr).1]
  have h := logDirectionQuotient_squeezed ht ht' hr
  exact abs_le.mpr ⟨by linarith [hlo.trans h.1],by linarith [h.2.trans (abs_le.mp hMr).2]⟩

theorem logDirectionQuotient_tendsto {r : ℝ} (hr : -1≤r) :
    Tendsto (fun n => logDirectionQuotient (logDirectionStep n) r) atTop (𝓝 r) := by
  have ht : Tendsto logDirectionStep atTop (𝓝 0) := by
    change Tendsto (fun n => entropyEps n/2) atTop (𝓝 0)
    simpa only [zero_div] using entropyEps_tendsto_zero.div_const (2:ℝ)
  have hden : Tendsto (fun n => 1+logDirectionStep n*r) atTop (𝓝 1) := by
    simpa only [zero_mul,add_zero] using (ht.mul_const r).const_add (1:ℝ)
  have hlow : Tendsto (fun n => r/(1+logDirectionStep n*r)) atTop (𝓝 r) := by
    have hc : Tendsto (fun _ : ℕ => r) atTop (𝓝 r) := tendsto_const_nhds
    have he : ((fun _ : ℕ => r) / (fun n => 1+logDirectionStep n*r)) =
      (fun n => r/(1+logDirectionStep n*r)) := funext fun _ => rfl
    simpa only [he,div_one] using hc.div hden one_ne_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n => (logDirectionQuotient_squeezed (logDirectionStep_pos n) (logDirectionStep_le_half n) hr).1)
    (fun n => (logDirectionQuotient_squeezed (logDirectionStep_pos n) (logDirectionStep_le_half n) hr).2)

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.logDirectionQuotient_tendsto
