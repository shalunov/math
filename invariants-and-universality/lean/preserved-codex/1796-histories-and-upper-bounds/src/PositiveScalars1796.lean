import CutGap1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

structure ScalarSystem (M : ZFCModel.{0}) where
  Q : M.obj
  R : M.obj
  f : M.obj
  g : M.obj
  w : M.obj
  coeff : Coefficients M Q R f g w

structure MagnitudeCut (s : ScalarSystem M) where
  obj : M.obj
  valid : M.mem obj s.R

variable {s : ScalarSystem M}

theorem MagnitudeCut.unique {x y : MagnitudeCut s} (h : x.obj = y.obj) : x = y := by
  cases x
  cases y
  cases h
  rfl

def MagnitudeCut.nat (s : ScalarSystem M) : Nat → MagnitudeCut s
  | 0 => ⟨s.Q,s.coeff.zero⟩
  | n + 1 => ⟨joinVal M s.f (MagnitudeCut.nat s n).obj s.w,
      s.coeff.add.closed (MagnitudeCut.nat s n).valid s.coeff.one⟩

instance (s : ScalarSystem M) : Add (MagnitudeCut s) where
  add x y := ⟨joinVal M s.f x.obj y.obj,s.coeff.add.closed x.valid y.valid⟩

instance (s : ScalarSystem M) : Mul (MagnitudeCut s) where
  mul x y := ⟨joinVal M s.g x.obj y.obj,s.coeff.times.closed x.valid y.valid⟩

instance (s : ScalarSystem M) (n : Nat) : OfNat (MagnitudeCut s) n where
  ofNat := MagnitudeCut.nat s n

theorem MagnitudeCut.one_obj (s : ScalarSystem M) : (1 : MagnitudeCut s).obj = s.w :=
  s.coeff.add.add_zero_left s.coeff.line s.coeff.one

theorem MagnitudeCut.one_mul (x : MagnitudeCut s) : 1 * x = x := by
  apply MagnitudeCut.unique
  change joinVal M s.g (1 : MagnitudeCut s).obj x.obj = x.obj
  rw [MagnitudeCut.one_obj,s.coeff.one_mul x.valid]

theorem MagnitudeCut.add_assoc (x y z : MagnitudeCut s) : x + y + z = x + (y + z) := by
  apply MagnitudeCut.unique
  have a := s.coeff.add
  have c := s.coeff.line
  change joinVal M s.f (joinVal M s.f x.obj y.obj) z.obj =
    joinVal M s.f x.obj (joinVal M s.f y.obj z.obj)
  rw [a.add_comm c x.valid y.valid,a.add_switch c y.valid x.valid z.valid,
    a.add_comm c (a.closed y.valid z.valid) x.valid]

theorem MagnitudeCut.mul_assoc (x y z : MagnitudeCut s) : x * y * z = x * (y * z) := by
  apply MagnitudeCut.unique
  have a := s.coeff.times
  have c := s.coeff.line
  change joinVal M s.g (joinVal M s.g x.obj y.obj) z.obj =
    joinVal M s.g x.obj (joinVal M s.g y.obj z.obj)
  rw [a.times_comm c x.valid y.valid,a.times_switch c y.valid x.valid z.valid,
    a.times_comm c (a.closed y.valid z.valid) x.valid]

theorem MagnitudeCut.mul_comm (x y : MagnitudeCut s) : x * y = y * x :=
  MagnitudeCut.unique (s.coeff.times.times_comm s.coeff.line x.valid y.valid)

def MagnitudeCut.iterPower (x : MagnitudeCut s) : Nat → MagnitudeCut s
  | 0 => 1
  | n + 1 => MagnitudeCut.iterPower x n * x

instance (s : ScalarSystem M) : Lean.Grind.CommSemiring (MagnitudeCut s) where
  natCast := ⟨MagnitudeCut.nat s⟩
  nsmul := ⟨fun n x => MagnitudeCut.nat s n * x⟩
  npow := ⟨MagnitudeCut.iterPower⟩
  add_zero x := MagnitudeCut.unique (s.coeff.add.add_zero s.coeff.line x.valid)
  add_comm x y := MagnitudeCut.unique (s.coeff.add.add_comm s.coeff.line x.valid y.valid)
  add_assoc := MagnitudeCut.add_assoc
  mul_assoc := MagnitudeCut.mul_assoc
  mul_comm := MagnitudeCut.mul_comm
  mul_one x := (x.mul_comm 1).trans x.one_mul
  left_distrib x y z := MagnitudeCut.unique
    (s.coeff.times.distribute s.coeff.add s.coeff.line x.valid y.valid z.valid)
  one_mul := MagnitudeCut.one_mul
  mul_zero x := MagnitudeCut.unique (s.coeff.times.zero_right s.coeff.line x.valid)
  right_distrib x y z := by
    rw [MagnitudeCut.mul_comm, MagnitudeCut.mul_comm x z, MagnitudeCut.mul_comm y z]
    exact MagnitudeCut.unique (s.coeff.times.distribute s.coeff.add s.coeff.line z.valid x.valid y.valid)
  zero_mul x := by
    rw [MagnitudeCut.mul_comm]
    exact MagnitudeCut.unique (s.coeff.times.zero_right s.coeff.line x.valid)
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := by
    apply MagnitudeCut.unique
    change joinVal M s.f (MagnitudeCut.nat s n).obj s.w =
      joinVal M s.f (MagnitudeCut.nat s n).obj (1 : MagnitudeCut s).obj
    rw [MagnitudeCut.one_obj]

theorem MagnitudeCut.balance (x y z : MagnitudeCut s) : (x + z) * y = x * y + y * z := by grind

end IU1796.History
