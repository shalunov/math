import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.Uniform

/-! Passage of the Clarkson law to completion, its exact midpoint bound,
and uniform convexity. -/

namespace IU179

open UniformSpace UniformSpace.Completion

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ}
  (hp : 2 < p)
  (hc : ∀ x y : E, ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ p + ‖(2 : ℝ)⁻¹ • (x - y)‖ ^ p ≤
    (‖x‖ ^ p + ‖y‖ ^ p) / 2)

omit hp hc in
private theorem isClosedClarkson (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hp' : 0 ≤ p) :
    IsClosed {z : F × F | ‖(2 : ℝ)⁻¹ • (z.1 + z.2)‖ ^ p + ‖(2 : ℝ)⁻¹ • (z.1 - z.2)‖ ^ p ≤
      (‖z.1‖ ^ p + ‖z.2‖ ^ p) / 2} := by
  have hx : Continuous (fun z : F × F => z.1) := continuous_fst
  have hy : Continuous (fun z : F × F => z.2) := continuous_snd
  have hpow (f : F × F → F) (h : Continuous f) : Continuous (fun z => ‖f z‖ ^ p) :=
    h.norm.rpow_const fun _ => Or.inr hp'
  exact isClosed_le
    ((hpow _ ((hx.add hy).const_smul (2 : ℝ)⁻¹)).add (hpow _ ((hx.sub hy).const_smul (2 : ℝ)⁻¹)))
    (((hpow _ hx).add (hpow _ hy)).div_const 2)

include hp hc

/-- The Clarkson inequality is a closed condition on pairs and hence
persists on the metric completion with the same exponent. -/
theorem clarksonCompletion : ∀ x y : Completion E,
    ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ p + ‖(2 : ℝ)⁻¹ • (x - y)‖ ^ p ≤
      (‖x‖ ^ p + ‖y‖ ^ p) / 2 := by
  intro x y
  have hp' : 0 ≤ p := by linarith
  induction x, y using induction_on₂ with
  | hp => exact isClosedClarkson (Completion E) hp'
  | ih x y =>
    simpa only [← coe_add, ← coe_sub, ← coe_smul, norm_coe] using hc x y

omit hp in
private theorem midpointPower {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ p ≤ 1 - (‖x - y‖ / 2) ^ p := by
  have h := hc x y
  rw [hx, hy, Real.one_rpow, norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹) (x - y),
    ← div_eq_inv_mul] at h
  linarith

/-- The modulus estimate at the actual distance, as in the last line of
the proof of one guest omitted by the whole list. -/
theorem clarksonMidpoint {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖(2 : ℝ)⁻¹ • (x + y)‖ ≤ (1 - (‖x - y‖ / 2) ^ p) ^ (1 / p) := by
  have h := midpointPower hc hx hy
  have h0 := (Real.rpow_nonneg (norm_nonneg _) _).trans h
  rw [one_div, Real.le_rpow_inv_iff_of_pos (norm_nonneg _) h0 (by linarith : 0 < p)]
  exact h

/-- Uniform convexity with a positive deficit for each positive separation.
Taking the maximum with zero covers vacuous separations larger than two. -/
theorem clarksonUniformConvex : UniformConvexSpace E := by
  constructor
  intro ε hε
  have hp' : 0 < p := by linarith
  let r := max 0 (1 - (ε / 2) ^ p)
  have hr : 0 ≤ r := le_max_left _ _
  have hr' : r < 1 :=
    max_lt zero_lt_one (sub_lt_self _ (Real.rpow_pos_of_pos (by positivity) _))
  have hrp := Real.rpow_lt_one hr hr' (by positivity : 0 < (1 / p))
  refine ⟨2 - 2 * r ^ (1 / p), by linarith, ?_⟩
  intro x hx y hy hxy
  have he := Real.rpow_le_rpow (by positivity : 0 ≤ ε / 2)
    (div_le_div_of_nonneg_right hxy (by norm_num)) hp'.le
  have h := (midpointPower hc hx hy).trans ((sub_le_sub_left he 1).trans
    (le_max_right 0 _))
  have hh : ‖(2 : ℝ)⁻¹ • (x + y)‖ ≤ r ^ (1 / p) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (norm_nonneg _) hr hp']
    exact h
  rw [norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹)] at hh
  linarith

end IU179

#print axioms IU179.clarksonCompletion
#print axioms IU179.clarksonMidpoint
#print axioms IU179.clarksonUniformConvex
