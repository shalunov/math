module

public import Minkowski50.SPack
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

open MeasureTheory Real Metric Set Filter Topology
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace Inhomogeneous
variable {n : ℕ}
open Cert

def liftPoint (r : ℝ) (x : Euc n) := stitch (√(r^2-‖x‖^2)) x
lemma lift_norm {x : Euc n} {r : ℝ} (h : ‖x‖ ≤ r) : ‖liftPoint r x‖ = r := by
  have hn := (norm_nonneg _).trans h
  apply (sq_eq_sq₀ (norm_nonneg _) hn).mp
  rw [liftPoint, stitch_norm, sq_sqrt (sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) hn).mpr h)),
    sub_add_cancel]

lemma lift_dist (r : ℝ) (x y : Euc n) : dist x y ≤ dist (liftPoint r x) (liftPoint r y) := by
  rw [dist_eq_norm,dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h : liftPoint r x - liftPoint r y =
      stitch (√(r^2-‖x‖^2)-√(r^2-‖y‖^2)) (x-y) := by
    ext i
    cases i using Fin.cases <;> simp [liftPoint]
  rw [h,stitch_norm]
  exact le_add_of_nonneg_left (sq_nonneg _)

def capRadius (r : ℝ) := √(r^2-1/2)
def capCost (d : ℕ) := ((d:ℝ)+1)*√(2*π*((d:ℝ)+1))*√2^d
lemma capCost_pos (d : ℕ) : 0 < capCost d := by unfold capCost; positivity
lemma capRadius_sq {r : ℝ} (hr : 1 ≤ r) : capRadius r ^2 = r^2-1/2 :=
  Real.sq_sqrt (by nlinarith)
lemma capRadius_pos {r : ℝ} (hr : 1 ≤ r) : 0 < capRadius r :=
  Real.sqrt_pos_of_pos (by nlinarith)

lemma capCoast {r : ℝ} (hr : 1 ≤ r) : coast r (capRadius r) = ((√2*r)⁻¹)^2 := by
  have hp := capRadius_pos hr
  have hr' : 0 < r := by linarith
  have he : alpha r (capRadius r) = capRadius r / r := by
    unfold alpha
    rw [capRadius_sq hr]
    field_simp
    nlinarith [capRadius_sq hr]
  rw [coast_eq,he,div_pow,capRadius_sq hr,inv_pow,mul_pow,sq_sqrt (by norm_num)]
  field_simp
  ring

lemma cap_lower {r : ℝ} (hr : 1 ≤ r) {d : ℝ} (hd : 2 ≤ d) :
    (d+2)*r ≤ (d+1)*2*capRadius r := by
  have hr' : 0 < r := by linarith
  have hp := capRadius_pos hr
  have hs : (4/3:ℝ)*r ≤ 2*capRadius r := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith [capRadius_sq hr]
  nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ d+1 by linarith)]

lemma cap_edge {r : ℝ} {d : ℕ} (hr : 1 ≤ r) (hd : 2 ≤ d) :
    Edge (d+1) 0 r (capRadius r) (capCost d*r^d) := by
  have hr' : 0 < r := by linarith
  have hp := capRadius_pos hr
  have hpos := capCost_pos d
  have hco : 0 < coast r (capRadius r) := by rw [capCoast hr]; positivity
  rw [edge_iff (by omega) hr hp (by positivity) hco,capCoast hr,
    Real.sqrt_sq (by positivity),pow_zero,mul_one]
  apply le_trans (b:=((d:ℝ)+2)*√(2*π*((d:ℝ)+1)))
  · unfold tariff
    push_cast
    rw [show (d:ℝ)+1+1 = (d:ℝ)+2 by ring]
    exact mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (mul_nonneg (frac_nn _) (sq_nonneg _)))
  · unfold capCost
    rw [mul_assoc (_ * _ : ℝ) (√2^d) (r^d),← mul_pow, inv_pow,
      show d+1+1 = d+2 by omega,pow_add (√2*r) d 2]
    have hc := cap_lower hr (show (2:ℝ) ≤ d by exact_mod_cast hd)
    have hconv : ((d:ℝ)+1)*√(2*π*((d:ℝ)+1))*(√2*r)^d *
        (4*r*capRadius r)*((√2*r)^d*(√2*r)^2)⁻¹ =
        ((d:ℝ)+1)*2*capRadius r*√(2*π*((d:ℝ)+1))/r := by
      rw [mul_pow (√2) r 2,sq_sqrt (by norm_num)]
      field_simp
      ring
    rw [hconv,le_div_iff₀ hr']
    nlinarith only [mul_le_mul_of_nonneg_right hc (sqrt_nonneg (2*π*((d:ℝ)+1)))]

lemma count_cap {d : ℕ} {r : ℝ} (hd : 2 ≤ d) (hr : 1 ≤ r) {V : Finset (Euc d)}
    (hV : Separated V) (hh : ∀ x ∈ V, ‖x‖ ≤ r) :
    (V.card:ℝ) ≤ capCost d*r^d := by
  have hpos := capCost_pos d
  have hr' : 0 < r := by linarith
  have h := slab_uniform (by omega : 3 ≤ d+1) (capRadius_pos hr)
    (show 0 ≤ capCost d*r^d by positivity) V (liftPoint r)
    (fun x hx y hy hne => (hV.2 x hx y hy hne).trans (lift_dist _ _ _))
    (fun x hx => by rw [lift_norm (hh x hx)]; exact hr)
    (s:=0) (fun x hx => by rw [lift_norm (hh x hx)]; exact cap_edge hr hd)
  simpa using h

end Inhomogeneous
end
