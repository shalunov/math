module

public import Minkowski50.Sonin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open MeasureTheory Real Filter Topology Set
noncomputable section
namespace Inhomogeneous
open Cert
variable {m : ℕ} {x : ℝ}

lemma ampW_atTop (a : ℝ) : Tendsto (ampW a) atTop (𝓝 1) := by
  unfold ampW wA
  simpa using (((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_div_atTop a).const_sub 1).sqrt

lemma gapW_atTop (a : ℝ) : Tendsto (gapW a) atTop atTop :=
  tendsto_atTop.2 (by
    intro b
    have hh : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
    filter_upwards [hh.eventually (eventually_ge_atTop (b+a))] with x hx
    exact le_sub_iff_add_le.mpr hx)

lemma bendW_atTop (a : ℝ) : Tendsto (bendW a) atTop (𝓝 0) := by
  apply Tendsto.const_div_atTop
  exact (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).atTop_mul_atTop₀ (gapW_atTop a)

lemma speedW_atTop (a : ℝ) : Tendsto (speedW a) atTop (𝓝 1) := by
  have hq := ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp (gapW_atTop a)).const_mul_atTop
    (by norm_num : (0:ℝ) < 4)
  have hr := ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (gapW_atTop a)).const_mul_atTop
    (by norm_num : (0:ℝ) < 2)
  unfold speedW
  simpa [Function.comp_def] using ((hq.const_div_atTop (5*a^2)).const_add 1).add
    (hr.const_div_atTop (3*a))

lemma sonin_limit (m : ℕ) : Tendsto (sonin m) atTop (𝓝 ((oddProd (m+1):ℝ)^2)) := by
  let a := tauW m
  let w := fun x => (ampW a x * speedW a x)⁻¹
  have hw : Tendsto w atTop (𝓝 1) := by
    simpa [w] using ((ampW_atTop a).mul (speedW_atTop a)).inv₀ (by norm_num)
  have ha : Tendsto (fun x => ampW a x + bendW a x ^ 2 * w x - 1) atTop (𝓝 0) := by
    simpa using ((ampW_atTop a).add (((bendW_atTop a).pow 2).mul hw)).sub_const 1
  have hb : Tendsto (fun x => 2*bendW a x*w x) atTop (𝓝 0) := by
    simpa using ((bendW_atTop a).const_mul 2).mul hw
  have hc : Tendsto (fun x => w x-1) atTop (𝓝 0) := by simpa using hw.sub_const 1
  refine (quad_limit (w_size m) ha hb hc).congr' (Eventually.of_forall fun x => ?_)
  unfold sonin wP w a
  ring

lemma sonin_le (hx : 0 < x) (ht : tauW m < x^2) :
    ampW (tauW m) x * wY m x ^ 2 ≤ (oddProd (m+1):ℝ)^2 := by
  have h : √(tauW m) < x := (Real.sqrt_lt (Nat.cast_nonneg _) hx.le).mpr ht
  have hc := ampW_pos hx ht
  have hb := speedW_pos (Nat.cast_nonneg _) ht
  refine le_trans (b:=sonin m x) (le_add_of_nonneg_right (by positivity)) ?_
  refine ge_of_tendsto (sonin_limit m) ?_
  filter_upwards [eventually_ge_atTop x] with y hy
  exact sonin_mono m (show x ∈ Ioi (√(tauW m)) from h) (h.trans_le hy) hy

theorem wave_estimate {m : ℕ} {x : ℝ} (hx : 0 < x) (ht : tauW m < x^2) :
    wave (m+1) (x^2) * fball m x ^ 4 ≤ (oddProd (m+1):ℝ)^4 := by
  have h := (sq_le_sq₀ (mul_nonneg (ampW_pos hx ht).le (sq_nonneg _))
    (sq_nonneg _)).mpr (sonin_le hx ht)
  rw [mul_pow,ampW_sq hx ht,wA,wY,mul_pow] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by ring)))
  unfold wave tauW
  rw [show 2*(m+1)-1 = 2*m+1 by omega]
  field_simp
  ring

end Inhomogeneous
end
