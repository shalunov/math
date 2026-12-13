module

public import Minkowski50.Cone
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

def tariffLog (d : ℕ) (x : ℝ) := ((d:ℝ)+1)*log x - 2*log (1-frac d*x)

lemma frac_good (d : ℕ) {x : ℝ} (hx : x ≤ 1/2) : 0 < 1-frac d*x :=
  sub_pos.mpr ((mul_le_of_le_one_right (frac_nn d) (by linarith : x ≤ 1)).trans_lt (frac_lt d))

lemma tariffLog_mon (d : ℕ) {x y : ℝ} (hx : 0 < x) (hy : y ≤ 1/2) (hxy : x ≤ y) :
    tariffLog d x ≤ tariffLog d y := by
  have h1 := log_le_log hx hxy
  have h2 := log_le_log (frac_good d hy) (sub_le_sub_left (mul_le_mul_of_nonneg_left hxy
    (frac_nn d)) (1:ℝ))
  unfold tariffLog
  exact sub_le_sub (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left h2 (by norm_num))

lemma tariffLog_deriv (d : ℕ) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) (1/2)) :
    HasDerivAt (tariffLog d) (((d:ℝ)-1)/x + 2/(x*(1-frac d*x))) x := by
  have he := frac_good d hx.2
  have hp := hx.1
  have h := ((((hasDerivAt_id' x).log hp.ne').const_mul ((d:ℝ)+1)).sub
    ((((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id' x).const_mul (frac d))).log
      he.ne').const_mul (2:ℝ)))
  convert! h using 1
  dsimp only [Pi.sub_apply]
  have hz : 1-x*frac d ≠ 0 := by rw [mul_comm x]; exact he.ne'
  field_simp [hz,he.ne']
  ring

lemma tariffLog_concave {d : ℕ} (hd : 1 ≤ d) :
    ConcaveOn ℝ (Ioc (0:ℝ) (1/2)) (tariffLog d) := by
  have hh : DifferentiableOn ℝ (tariffLog d) (Ioc (0:ℝ) (1/2)) :=
    fun _ hx => (tariffLog_deriv d hx).differentiableAt.differentiableWithinAt
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioc _ _) hh.continuousOn
    (hh.mono interior_subset) ?_
  intro x hx y hy hxy
  have hx' := interior_subset hx
  have hy' := interior_subset hy
  rw [(tariffLog_deriv _ hx').deriv,(tariffLog_deriv _ hy').deriv]
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have ht : frac d*(x+y) ≤ 1 := (mul_le_of_le_one_right (frac_nn d)
    (by linarith [hx'.2,hy'.2])).trans (frac_lt d).le
  apply add_le_add
  · exact div_le_div_of_nonneg_left (by linarith) hx'.1 hxy
  · apply div_le_div_of_nonneg_left (by norm_num) (mul_pos hx'.1 (frac_good d hx'.2))
    nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr ht)]

lemma coast_log_id {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    4*t^2*(1-coast r t) = exp (2*log r) + 2*(t^2-1/2) + (t^2-1/2)^2*exp (-(2*log r)) := by
  rw [exp_neg,two_mul (log r),Real.exp_add,exp_log hr]
  unfold coast
  field_simp
  ring

lemma coast_log_concave {r l h t a b : ℝ} (hr : 0 < r) (hl : 0 < l) (hh : 0 < h)
    (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (hlog : a*log l+b*log h=log r) :
    a*coast l t+b*coast h t ≤ coast r t := by
  have he : ∀ s : ℝ, exp (s*log r) ≤ a*exp (s*log l)+b*exp (s*log h) := by
    intro s
    rw [show s*log r = a*(s*log l)+b*(s*log h) by rw [← hlog]; ring]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have he' := he (-2)
  simp only [neg_mul] at he'
  apply (mul_le_mul_iff_right₀ (show 0 < 4*t^2 by positivity)).mp
  linarith only [he 2,mul_le_mul_of_nonneg_left he' (sq_nonneg (t^2-1/2)),
    coast_log_id hr ht,congrArg (fun x => a*x) (coast_log_id hl ht),
    congrArg (fun x => b*x) (coast_log_id hh ht),
    congrArg (fun x => x*(2*(t^2-1/2)-4*t^2)) hab]

end Inhomogeneous
end
