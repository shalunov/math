import KoebeWork.Angle

/-! Complex unit rotations for an oriented triangle of tangent disks. -/

noncomputable section
namespace PlanarHost
open Real

variable {x y z : ℝ}

/-- Exterior turn of a counterclockwise walk along the triangle at x. -/
def cornerTurn (x y z : ℝ) : ℂ := Complex.exp (((π - cornerAngle x y z : ℝ) : ℂ) * Complex.I)

theorem cornerTurn_norm (x y z : ℝ) : ‖cornerTurn x y z‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem cornerTurn_comm (x y z : ℝ) : cornerTurn x y z = cornerTurn x z y := by
  rw [cornerTurn, cornerTurn, cornerAngle_comm]

theorem cornerTurn_mul (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    cornerTurn x y z * cornerTurn y z x * cornerTurn z x y = 1 := by
  unfold cornerTurn
  rw [← Complex.exp_add, ← Complex.exp_add, ← add_mul, ← add_mul,
    ← Complex.ofReal_add, ← Complex.ofReal_add,
    show π - cornerAngle x y z + (π - cornerAngle y z x) + (π - cornerAngle z x y) =
      2 * π by linarith only [cornerAngle_sum hx hy hz]]
  push_cast
  exact Complex.exp_two_pi_mul_I

/-- Walk the first two edges. The endpoint is in direction A from the start. -/
theorem cornerTurn_advance (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ((x+y : ℝ) : ℂ) + ((y+z : ℝ) : ℂ) * cornerTurn y z x =
      ((z+x : ℝ) : ℂ) * Complex.exp ((cornerAngle x y z : ℂ) * Complex.I) := by
  unfold cornerTurn
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub,
      cos_cornerAngle hy hz hx, cos_cornerAngle hx hy hz]
    rw [show y+x = x+y by ring, show z+x = x+z by ring]
    field_simp
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, zero_add, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub,
      sin_cornerAngle hy hz hx, sin_cornerAngle hx hy hz]
    rw [show y+x = x+y by ring, show z+x = x+z by ring,
      show y*z*x*(y+z+x) = x*y*z*(x+y+z) by ring]
    field_simp

/-- Orient the first edge along the positive real axis and turn left at each
successive center. The three directed edge vectors add to zero. -/
theorem cornerTurn_closure (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    ((x+y : ℝ) : ℂ) + ((y+z : ℝ) : ℂ) * cornerTurn y z x +
      ((z+x : ℝ) : ℂ) * (cornerTurn y z x * cornerTurn z x y) = 0 := by
  rw [cornerTurn_advance hx hy hz]
  unfold cornerTurn
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    show π - cornerAngle y z x + (π - cornerAngle z x y) = cornerAngle x y z + π by
      linarith only [cornerAngle_sum hx hy hz], Complex.ofReal_add (cornerAngle x y z) π, add_mul _ _ Complex.I,
    Complex.exp_add_pi_mul_I, mul_neg, add_neg_cancel]

end PlanarHost
