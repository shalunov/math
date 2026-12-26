import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interior angles of the triangle of centers of three mutually tangent disks. -/

noncomputable section
namespace PlanarHost
open Real Filter Topology

/-- The angle at the disk of radius x, with adjacent sides x+y and x+z. -/
def cornerAngle (x y z : ℝ) : ℝ := arccos (1 - 2 * y * z / ((x+y)*(x+z)))

variable {x y z x' y' z' t : ℝ}

private theorem cornerArg_lt (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    1 - 2 * y * z / ((x+y)*(x+z)) < 1 :=
  sub_lt_self _ (by positivity)

private theorem lt_cornerArg (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    -1 < 1 - 2 * y * z / ((x+y)*(x+z)) := by
  have h : 2 * y * z / ((x+y)*(x+z)) < 2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [mul_pos hx hy, mul_pos hx hz, sq_pos_of_pos hx]
  linarith only [h]

theorem cornerAngle_pos (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : 0 < cornerAngle x y z :=
  arccos_pos.mpr (cornerArg_lt hx hy hz)

theorem cornerAngle_lt_pi (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) : cornerAngle x y z < π :=
  arccos_lt_pi.mpr (lt_cornerArg hx hy hz)

theorem cornerAngle_comm (x y z : ℝ) : cornerAngle x y z = cornerAngle x z y := by
  unfold cornerAngle
  congr 1
  ring

theorem cornerAngle_scale (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 < t) :
    cornerAngle (t*x) (t*y) (t*z) = cornerAngle x y z := by
  unfold cornerAngle
  congr 1
  field_simp

theorem cornerAngle_strictAnti (hx : 0 < x) (hx' : x < x') (hy : 0 < y) (hz : 0 < z) :
    cornerAngle x' y z < cornerAngle x y z := by
  refine arccos_lt_arccos (lt_cornerArg hx hy hz).le ?_ (cornerArg_lt (hx.trans hx') hy hz).le
  apply sub_lt_sub_left
  apply div_lt_div_of_pos_left (by positivity) (by positivity)
  have hp := hx.trans hx'
  calc
    (x + y) * (x + z) < (x' + y) * (x + z) :=
      mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ < (x' + y) * (x' + z) := mul_lt_mul_of_pos_left (by linarith) (by positivity)

theorem cornerAngle_strictMono_left (hx : 0 < x) (hy : 0 < y) (hy' : y < y') (hz : 0 < z) :
    cornerAngle x y z < cornerAngle x y' z := by
  have hy₁ := hy.trans hy'
  refine arccos_lt_arccos (lt_cornerArg hx hy₁ hz).le ?_ (cornerArg_lt hx hy hz).le
  apply sub_lt_sub_left
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : 0 < 2 * x * z * (x + z) * (y' - y) := by
    have := sub_pos.mpr hy'
    positivity
  linarith only [h]

theorem cornerAngle_strictMono_right (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hz' : z < z') :
    cornerAngle x y z < cornerAngle x y z' := by
  rw [cornerAngle_comm x y z, cornerAngle_comm x y z']
  exact cornerAngle_strictMono_left hx hz hz' hy

theorem cos_cornerAngle (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    cos (cornerAngle x y z) = 1 - 2 * y * z / ((x+y)*(x+z)) :=
  cos_arccos (lt_cornerArg hx hy hz).le (cornerArg_lt hx hy hz).le

theorem sin_cornerAngle (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    sin (cornerAngle x y z) = 2 * √(x*y*z*(x+y+z)) / ((x+y)*(x+z)) := by
  apply (sq_eq_sq₀ (sin_pos_of_pos_of_lt_pi (cornerAngle_pos hx hy hz)
    (cornerAngle_lt_pi hx hy hz)).le (by positivity)).mp
  rw [Real.sin_sq, cos_cornerAngle hx hy hz, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- Cyclic angle sum. The first two angles have sum below π because
their cosines have positive sum. This fixes the branch of arccos. -/
theorem cornerAngle_sum (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    cornerAngle x y z + cornerAngle y z x + cornerAngle z x y = π := by
  have hab : -(cos (cornerAngle y z x)) < cos (cornerAngle x y z) := by
    rw [cos_cornerAngle hy hz hx, cos_cornerAngle hx hy hz]
    rw [show y+x=x+y by ring]
    field_simp
    linarith only [mul_pos (mul_pos hx hy) (by positivity : 0 < x+y+2*z)]
  have hlt := Real.arccos_le_arccos hab.le
  rw [arccos_neg, arccos_cos (cornerAngle_pos hx hy hz).le (cornerAngle_lt_pi hx hy hz).le,
    arccos_cos (cornerAngle_pos hy hz hx).le (cornerAngle_lt_pi hy hz hx).le] at hlt
  have he :
      cos (cornerAngle x y z + cornerAngle y z x) = -cos (cornerAngle z x y) := by
    rw [cos_add, cos_cornerAngle hx hy hz, cos_cornerAngle hy hz hx,
      cos_cornerAngle hz hx hy, sin_cornerAngle hx hy hz, sin_cornerAngle hy hz hx,
      show y*z*x*(y+z+x) = x*y*z*(x+y+z) by ring,
      show y+x=x+y by ring, show z+x=x+z by ring, show z+y=y+z by ring]
    rw [div_mul_div_comm, mul_mul_mul_comm (2 : ℝ) _ 2, ← sq, ← sq, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have h := congrArg Real.arccos he
  rw [arccos_neg, arccos_cos (add_nonneg (cornerAngle_pos hx hy hz).le
    (cornerAngle_pos hy hz hx).le) (by linarith),
    arccos_cos (cornerAngle_pos hz hx hy).le (cornerAngle_lt_pi hz hx hy).le] at h
  linarith

section Limits
variable {α : Type*} {l : Filter α} {f g h : α → ℝ}

theorem tendsto_cornerAngle (fx : Tendsto f l (𝓝 x)) (fy : Tendsto g l (𝓝 y))
    (fz : Tendsto h l (𝓝 z)) (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Tendsto (fun a => cornerAngle (f a) (g a) (h a)) l (𝓝 (cornerAngle x y z)) := by
  unfold cornerAngle
  exact (tendsto_const_nhds.sub (((tendsto_const_nhds.mul fy).mul fz).div
    ((fx.add fy).mul (fx.add fz)) (by positivity))).arccos

theorem tendsto_cornerAngle_zero_left (fx : Tendsto f l (𝓝 x)) (fy : Tendsto g l (𝓝 0))
    (fz : Tendsto h l (𝓝 z)) (hx : 0 < x) (hz : 0 ≤ z) :
    Tendsto (fun a => cornerAngle (f a) (g a) (h a)) l (𝓝 0) := by
  simpa [cornerAngle] using tendsto_cornerAngle fx fy fz hx le_rfl hz

theorem tendsto_cornerAngle_zero_right (fx : Tendsto f l (𝓝 x)) (fy : Tendsto g l (𝓝 y))
    (fz : Tendsto h l (𝓝 0)) (hx : 0 < x) (hy : 0 ≤ y) :
    Tendsto (fun a => cornerAngle (f a) (g a) (h a)) l (𝓝 0) := by
  simpa [cornerAngle] using tendsto_cornerAngle fx fy fz hx hy le_rfl

theorem continuousAt_cornerAngle [TopologicalSpace α] {a : α}
    (fx : ContinuousAt f a) (fy : ContinuousAt g a) (fz : ContinuousAt h a)
    (hx : 0 < f a) (hy : 0 ≤ g a) (hz : 0 ≤ h a) :
    ContinuousAt (fun b => cornerAngle (f b) (g b) (h b)) a :=
  tendsto_cornerAngle fx fy fz hx hy hz

end Limits

