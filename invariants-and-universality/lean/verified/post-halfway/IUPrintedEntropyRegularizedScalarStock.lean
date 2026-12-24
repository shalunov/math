module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped Classical
noncomputable section

def regularizedLogLoss (ε x : ℝ) : ℝ := Real.log (1+ε)-Real.log (x+ε)

theorem regularizedLogLoss_nonneg {ε x : ℝ} (hε : 0<ε) (hx0 : 0≤x) (hx1 : x≤1) :
    0≤regularizedLogLoss ε x :=
  sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))

theorem regularizedLogLoss_le_at_zero {ε x : ℝ} (hε : 0<ε) (hx : 0≤x) :
    regularizedLogLoss ε x≤regularizedLogLoss ε 0 := by
  unfold regularizedLogLoss
  exact sub_le_sub_left (Real.log_le_log (by simpa using hε) (by linarith)) _

theorem regularizedLogLoss_antitone_eps {ε e x : ℝ}
    (hε : 0<ε) (he : ε≤e) (hx : 0≤x) (hx' : x≤1) :
    regularizedLogLoss e x≤regularizedLogLoss ε x := by
  unfold regularizedLogLoss
  rw [←Real.log_div (by linarith : (1+e)≠0) (by linarith : (x+e)≠0),
    ←Real.log_div (by linarith : (1+ε)≠0) (by linarith : (x+ε)≠0)]
  apply Real.log_le_log (div_pos (by linarith : 0<1+e) (by linarith : 0<x+e))
  apply (div_le_div_iff₀ (by linarith : 0<x+e) (by linarith : 0<x+ε)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hx')]

private theorem log_add_reciprocal_one_sided {ε x y : ℝ}
    (hε : 0<ε) (hx : 0≤x) (hy : 0≤y) :
    Real.log (x+ε)-Real.log (y+ε) ≤ |x-y|/ε := by
  have hy' : 0<y+ε := by linarith
  have hx' : 0<x+ε := by linarith
  calc
    _ = Real.log ((x+ε)/(y+ε)) := (Real.log_div hx'.ne' hy'.ne').symm
    _ ≤ (x+ε)/(y+ε)-1 := Real.log_le_sub_one_of_pos (div_pos hx' hy')
    _ = (x+ε-(y+ε))/(y+ε) := by rw [sub_div,div_self hy'.ne']
    _ = (x-y)/(y+ε) := by congr 1; ring
    _ ≤ |x-y|/(y+ε) := div_le_div_of_nonneg_right (le_abs_self _) hy'.le
    _ ≤ |x-y|/ε := div_le_div_of_nonneg_left (abs_nonneg _) hε (by linarith)

theorem regularizedLogLoss_lipschitz {ε x y : ℝ}
    (hε : 0<ε) (hx : 0≤x) (hy : 0≤y) :
    |regularizedLogLoss ε x-regularizedLogLoss ε y| ≤ |x-y|/ε := by
  unfold regularizedLogLoss
  rw [show Real.log (1+ε) - Real.log (x+ε) - (Real.log (1+ε) - Real.log (y+ε)) =
    Real.log (y+ε)-Real.log (x+ε) by ring]
  apply abs_le.mpr
  constructor
  · linarith [log_add_reciprocal_one_sided hε hx hy]
  · simpa only [abs_sub_comm y x] using log_add_reciprocal_one_sided hε hy hx

/-- Uniformly quadratic midpoint gap for the actual printed regularization
on [0,1], 0 < ε ≤ 1. The explicit gap permits a strong L¹ minimizer proof. -/
theorem regularizedLogLoss_midpoint_gap {ε x y : ℝ}
    (hε : 0<ε) (he : ε≤1) (hx0 : 0≤x) (hx1 : x≤1) (hy0 : 0≤y) (hy1 : y≤1) :
    (x-y)^2/16 ≤ regularizedLogLoss ε x + regularizedLogLoss ε y -
      2*regularizedLogLoss ε ((x+y)/2) := by
  let u := x+ε
  let v := y+ε
  let w := (u+v)/2
  let q := u*v/w^2
  have hu : 0<u := by dsimp [u]; linarith
  have hv : 0<v := by dsimp [v]; linarith
  have hw : 0<w := by dsimp [w]; positivity
  have hsum : 0<u+v := add_pos hu hv
  have hq : 0<q := by dsimp [q]; positivity
  have wEq : (x+y)/2+ε=w := by dsimp [w,u,v]; ring
  have hd : (u+v)^2≤16 := by
    calc
      _ ≤ (4:ℝ)^2 := pow_le_pow_left₀ hsum.le (by dsimp [u,v]; linarith) _
      _ = _ := by norm_num
  have hIdentity : (x-y)^2/(u+v)^2 = 1-q := by
    dsimp only [q]
    field_simp [hsum.ne',hw.ne']
    dsimp [w,u,v]
    ring
  have hLog : Real.log q = Real.log u+Real.log v-2*Real.log w := by
    dsimp only [q]
    rw [Real.log_div (mul_ne_zero hu.ne' hv.ne') (pow_ne_zero _ hw.ne'),
      Real.log_mul hu.ne' hv.ne',Real.log_pow]
    norm_num
  calc
    _ ≤ (x-y)^2/(u+v)^2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_ne_zero hsum.ne') hd
    _ = 1-q := hIdentity
    _ ≤ -Real.log q := by linarith [Real.log_le_sub_one_of_pos hq]
    _ = _ := by
      unfold regularizedLogLoss
      rw [wEq,hLog]
      change -(Real.log u+Real.log v-2*Real.log w) =
        (Real.log (1+ε)-Real.log u)+(Real.log (1+ε)-Real.log v)-2*(Real.log (1+ε)-Real.log w)
      ring

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.regularizedLogLoss_lipschitz
#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.regularizedLogLoss_midpoint_gap
