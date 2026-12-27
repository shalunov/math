import ScalarDifferences1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {x y z w : MagnitudeCut s}

theorem val_rearrange (l : x ≤ y) (k : z ≤ w) : x*w + y*z ≤ x*z + y*w := by
  obtain ⟨a,rfl⟩ := val_diff l
  obtain ⟨b,rfl⟩ := val_diff k
  have p : x*z + (x+a)*(z+b) = (x*(z+b)+(x+a)*z) + a*b := by grind
  rw [p]
  exact val_left _ _

theorem val_notzero (h : x ≤ y) (n : x ≠ 0) : y ≠ 0 := by
  intro e
  exact n (val_unique (e ▸ h) (val_zero _))

theorem val_one_above (a : MagnitudeCut s) (h : 1 ≤ a) :
    ∀ r : Radius M, M.mem (frac r) a.obj → (unitRadius M).le r := by
  intro r hr
  have v := h _ hr
  rw [MagnitudeCut.one_obj] at v
  exact ((s.coeff.test _).mp v).1

structure Curve (s : ScalarSystem M) where
  T : M.obj
  U : M.obj
  p : M.obj
  P : M.obj
  exponent : Exponent M s.Q s.R T U p s.f P

def Curve.atCut (o : Curve s) (v : MagnitudeCut s) : MagnitudeCut s :=
  ⟨M.app o.P v.obj,(o.exponent.map.2 _ v.valid).1⟩

variable (o : Curve s)

theorem Curve.mul (x y : MagnitudeCut s) : o.atCut (x*y) = o.atCut x * o.atCut y :=
  MagnitudeCut.unique (o.exponent.mul s.coeff.times x.valid y.valid)

theorem Curve.zero : o.atCut 0 = 0 := MagnitudeCut.unique o.exponent.zero

theorem Curve.positive (n : x ≠ 0) : o.atCut x ≠ 0 :=
  fun h => n (MagnitudeCut.unique (o.exponent.nonzero x.valid (congrArg MagnitudeCut.obj h)))

theorem Curve.mono (h : x ≤ y) : o.atCut x ≤ o.atCut y :=
  o.exponent.monotone x.valid y.valid h

theorem Curve.one : o.atCut 1 = 1 := by
  have p := o.positive (val_nonzero s)
  have e : o.atCut 1 * o.atCut 1 = o.atCut 1 * 1 := by
    rw [← o.mul,MagnitudeCut.one_mul,Lean.Grind.Semiring.mul_one]
  exact val_unique (val_cancel_mul p (e.symm ▸ val_refl _)) (val_cancel_mul p (e ▸ val_refl _))

theorem Curve.expand (h : 1 ≤ x) : x ≤ o.atCut x := by
  have k := o.mono h
  rw [o.one] at k
  intro i hi
  obtain ⟨r,rfl⟩ := (s.coeff.add.1 _).mp (((s.coeff.line _).mp (o.atCut x).valid).sub _ hi)
  exact o.exponent.over_one x.valid (val_one_above _ k r hi) hi

theorem Curve.ratio (h : x ≤ y) : y * o.atCut x ≤ x * o.atCut y := by
  by_cases nx : x = 0
  · rw [nx,o.zero,Lean.Grind.Semiring.zero_mul,Lean.Grind.Semiring.mul_zero]
    exact val_refl _
  obtain ⟨u,eq⟩ := val_inverse nx
  have k := val_mul u h
  rw [eq] at k
  have t := val_mul (x * o.atCut x) (o.expand k)
  rw [o.mul] at t
  have e : o.atCut u * o.atCut x = 1 := by rw [← o.mul,eq,o.one]
  have a : x * o.atCut x * (u * y) = y * o.atCut x := by
    calc
      _ = (u*x)*(y*o.atCut x) := by grind
      _ = _ := by rw [eq,MagnitudeCut.one_mul]
  have b : x * o.atCut x * (o.atCut u * o.atCut y) = x * o.atCut y := by
    calc
      _ = (o.atCut u*o.atCut x)*(x*o.atCut y) := by grind
      _ = _ := by rw [e,MagnitudeCut.one_mul]
  rw [a,b] at t
  exact t

end IU1796.History
