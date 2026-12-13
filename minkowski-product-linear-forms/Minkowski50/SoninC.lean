module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Minkowski50.WaveODE
public import Minkowski50.WaveSize
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open MeasureTheory Real Filter Topology Set
noncomputable section
namespace Inhomogeneous
open Cert
variable {m : ℕ} {x : ℝ}

def gapW (a x : ℝ) := x^2-a
def ampW (a x : ℝ) := √(wA a x)
def bendW (a x : ℝ) := a/(2*x*gapW a x)
def speedW (a x : ℝ) := 1 + 5*a^2/(4*gapW a x^3) + 3*a/(2*gapW a x^2)
def slowW (a x : ℝ) := 15*a^2*x/(2*gapW a x^4) + 6*a*x/gapW a x^3
variable {a : ℝ}

lemma wA_pos (hx : 0 < x) (ha : a < x^2) : 0 < wA a x := by
  rw [wA,sub_pos,div_lt_iff₀ (by positivity),one_mul]
  exact ha

lemma ampW_pos (hx : 0 < x) (ha : a < x^2) : 0 < ampW a x :=
  Real.sqrt_pos.mpr (wA_pos hx ha)

lemma ampW_sq (hx : 0 < x) (ha : a < x^2) : ampW a x^2 = wA a x :=
  sq_sqrt (wA_pos hx ha).le

lemma speedW_pos (h : 0 ≤ a) (ha : a < x^2) : 0 < speedW a x := by
  have hg : 0 < gapW a x := sub_pos.mpr ha
  unfold speedW
  positivity

lemma slowW_nn (hx : 0 < x) (h : 0 ≤ a) (ha : a < x^2) : 0 ≤ slowW a x := by
  have hg : 0 < gapW a x := sub_pos.mpr ha
  unfold slowW
  positivity

lemma gapW_deriv (a x : ℝ) : HasDerivAt (gapW a) (2*x) x := by
  convert! (((hasDerivAt_id' x).pow 2).sub_const a) using 1
  norm_num

lemma ampW_deriv (hx : 0 < x) (ha : a < x^2) :
    HasDerivAt (ampW a) (2*bendW a x*ampW a x) x := by
  have hg : 0 < gapW a x := sub_pos.mpr ha
  have hs := ampW_pos hx ha
  have ht := ampW_sq hx ha
  have hq := ((hasDerivAt_const x a).div ((hasDerivAt_id' x).pow 2)
      (show x^2 ≠ 0 from by positivity)).const_sub 1
  convert! hq.sqrt (wA_pos hx ha).ne' using 1
  change _ = _ / (2 * ampW a x)
  rw [eq_div_iff (by positivity),mul_assoc, mul_left_comm (ampW a x) 2,
    ← pow_two,ht]
  unfold bendW wA gapW
  simp only [Pi.pow_apply]
  have hxx := sub_pos.mpr ha
  field_simp
  ring

lemma speedW_deriv (ha : a < x^2) :
    HasDerivAt (speedW a) (-slowW a x) x := by
  have hg : 0 < gapW a x := sub_pos.mpr ha
  have hq := (hasDerivAt_const x (5*a^2)).div (((gapW_deriv a x).pow 3).const_mul 4)
    (show 4 * gapW a x ^ 3 ≠ 0 from by positivity)
  have hr := (hasDerivAt_const x (3*a)).div (((gapW_deriv a x).pow 2).const_mul 2)
    (show 2 * gapW a x ^ 2 ≠ 0 from by positivity)
  convert! (hq.const_add 1).add hr using 1
  simp only [slowW,Pi.pow_apply]
  field_simp
  ring

lemma bendW_deriv (hx : 0 < x) (ha : a < x^2) :
    HasDerivAt (bendW a) (bendW a x ^ 2 + wA a x * (1-speedW a x)) x := by
  have hg : 0 < gapW a x := sub_pos.mpr ha
  convert! (hasDerivAt_const x a).div (((hasDerivAt_id' x).const_mul 2).mul (gapW_deriv a x))
    (show 2*x*gapW a x ≠ 0 from by positivity) using 1
  simp only [bendW,speedW,Pi.mul_apply]
  have hw : wA a x = gapW a x/x^2 := by
    unfold wA gapW
    field_simp
  rw [hw]
  field_simp
  unfold gapW
  ring

end Inhomogeneous
end
