module

public import Minkowski50.WavePair
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open MeasureTheory Real Filter Topology Set
noncomputable section
namespace Inhomogeneous
open Cert
variable {m : ℕ} {x : ℝ}

lemma quad_limit {u v A B C : ℝ → ℝ} {r : ℝ}
    (hs : Tendsto (fun x => u x^2+v x^2) atTop (𝓝 r))
    (ha : Tendsto A atTop (𝓝 0)) (hb : Tendsto B atTop (𝓝 0))
    (hc : Tendsto C atTop (𝓝 0)) :
    Tendsto (fun x => u x^2+v x^2 + A x*u x^2 + B x*(u x*v x) + C x*v x^2)
      atTop (𝓝 r) := by
  have hu : Tendsto (fun x => A x*u x^2) atTop (𝓝 0) := by
    refine ha.zero_mul_isBoundedUnder_le (hs.isBoundedUnder_le.mono_le ?_)
    filter_upwards with x
    simp [Real.norm_eq_abs,sq_nonneg]
  have hv : Tendsto (fun x => C x*v x^2) atTop (𝓝 0) := by
    refine hc.zero_mul_isBoundedUnder_le (hs.isBoundedUnder_le.mono_le ?_)
    filter_upwards with x
    simp [Real.norm_eq_abs,sq_nonneg]
  have hw : Tendsto (fun x => B x*(u x*v x)) atTop (𝓝 0) := by
    refine hb.zero_mul_isBoundedUnder_le (hs.isBoundedUnder_le.mono_le ?_)
    filter_upwards with x
    simp only [Function.comp_apply,Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u x + v x),sq_nonneg (u x - v x)]
  simpa only [add_zero] using ((hs.add hu).add hw).add hv

lemma w_size (m : ℕ) :
    Tendsto (fun x => wY m x ^ 2 + wV m x ^ 2) atTop (𝓝 ((oddProd (m+1):ℝ)^2)) := by
  induction m with
  | zero =>
    simp only [wY_base,wV_base,sin_sq_add_cos_sq]
    norm_num [oddProd]
  | succ m ih =>
    let t := fun x : ℝ => ((m:ℝ)+1)/x
    have ht : Tendsto t atTop (𝓝 0) := tendsto_id.const_div_atTop _
    have ha : Tendsto (fun x => t x^4 - t x^2) atTop (𝓝 0) := by
      simpa using (ht.pow 4).sub (ht.pow 2)
    have hb : Tendsto (fun x => -2*t x^3) atTop (𝓝 0) := by
      simpa using (ht.pow 3).const_mul (-2)
    have hc : Tendsto (fun x => t x^2) atTop (𝓝 0) := by simpa using ht.pow 2
    have h := (quad_limit ih ha hb hc).const_mul ((2*(m:ℝ)+3)^2)
    rw [show (oddProd (m+1+1):ℝ)^2 =
      (2*(m:ℝ)+3)^2 * (oddProd (m+1):ℝ)^2 by rw [oddProd]; push_cast; ring]
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [wV_step m hx.ne',wY_step m hx.ne']
    unfold t
    ring

end Inhomogeneous
end
