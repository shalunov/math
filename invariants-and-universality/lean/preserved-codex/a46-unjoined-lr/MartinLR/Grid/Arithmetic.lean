import FirstJump.Internal.Estimates.Sum
import FirstJump.Transfer.Internal.Arithmetic
import RR.ModelWordSum
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500

scoped instance : Mul (N M) := ⟨times⟩

def num (k : Nat) : N M := Nat.rec 0 (fun _ n => S n) k

scoped instance : NatCast (N M) := ⟨num⟩
scoped instance (priority := low) (k : Nat) : OfNat (N M) k := ⟨num k⟩
scoped instance : HPow (N M) Nat (N M) := ⟨fun a k => Nat.rec 1 (fun _ n => n*a) k⟩

theorem mul_eq (x y : N M) : times x y = x * y := rfl

theorem natScale (n : Nat) (a : N M) : n • a = (Nat.cast n : N M) * a := by
  induction n with
  | zero => exact (times0 a).symm
  | succ k ih =>
    change plus (k • a) a = times (S (num k)) a
    rw [ih,timesS]
    rfl

scoped instance : Lean.Grind.CommSemiring (N M) where
  add_zero := p0
  add_comm := comm
  add_assoc := IU821FO.add_assoc
  mul_assoc a b c := (Lottery.Grid.chain a b c).symm
  mul_one := times_one
  mul_comm := times_comm
  one_mul a := (times_comm _ _).trans (times_one a)
  mul_zero := times_zero
  right_distrib := add_times
  left_distrib := times_add
  zero_mul := times0
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := (plus_one (num n)).symm
  nsmul_eq_natCast_mul := natScale

variable {x y z : N M}

theorem mul_rle (h : x ≤ y) (c : N M) : x*c ≤ y*c := by
  obtain ⟨d,rfl⟩ := apart h
  rw [←mul_eq,←mul_eq,add_times]
  exact leP _ _

theorem mul_lle (c : N M) (h : x ≤ y) : c*x ≤ c*y := by
  rw [←mul_eq,←mul_eq,times_comm c,times_comm c]
  exact mul_rle h _

theorem mul_rlt (h : x < y) (k : 0 < z) : x*z < y*z := by
  apply tll _ (mul_rle (Sle.mpr h) z)
  change times x z < times (S x) z
  rw [timesS]
  simpa only [p0] using (strictR (times x z) k)

theorem mul_llt (k : 0 < z) (h : x < y) : z*x < z*y := by
  rw [←mul_eq,←mul_eq,times_comm z,times_comm z]
  exact mul_rlt h k

theorem one_pos : 0 < (1 : N M) := ltS.mpr (refl 0)

scoped instance : Lean.Grind.OrderedRing (N M) where
  zero_lt_one := one_pos
  mul_lt_mul_of_pos_left := fun h k => mul_llt k h
  mul_lt_mul_of_pos_right := mul_rlt

theorem mul_pos (h : 0 < x) (k : 0 < y) : 0 < x*y := by
  have a := mul_rlt h k
  rwa [←mul_eq,times0] at a

theorem dropL (a : 0 < x) (h : x*y ≤ x*z) : y ≤ z :=
  (total y z).resolve_right (fun k => nlt h (mul_llt a k))

theorem dropR (a : 0 < x) (h : y*x ≤ z*x) : y ≤ z :=
  (total y z).resolve_right (fun k => nlt h (mul_rlt k a))

theorem add_bound (h : x ≤ y) {w : N M} (k : z ≤ w) : x + z ≤ y + w :=
  sum_mono h k

theorem pad (a b : N M) (h : x+b = y+a) (k : a ≤ b) : x ≤ y := by
  grind only

theorem slack (z : N M) (e : x + z = y) : x ≤ y := e ▸ leP x z

theorem young (x y : N M) : 2*x*y ≤ x*x + y*y := by
  rcases (total x y) with h|h
  · obtain ⟨z,rfl⟩ := apart h
    rw [plus_eq]
    exact slack (z*z) (by grind)
  · obtain ⟨z,rfl⟩ := apart (le_of_lt h)
    rw [plus_eq]
    exact slack (z*z) (by grind)

end MartinLR.Grid
