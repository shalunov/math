import FirstJump.Transfer.Internal
/-! Scoped arithmetic for finite probability tables. Numerals use repeated
successor only. Multiplication is the published model operation. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

namespace Counting
def literal (M : Model.{u}) (n : Nat) : N M := Nat.rec 0 (fun _ a => S a) n

scoped instance : Mul (N M) := ⟨times⟩
scoped instance : NatCast (N M) := ⟨literal M⟩
scoped instance (priority := low) (n : Nat) : OfNat (N M) n := ⟨literal M n⟩
scoped instance : HPow (N M) Nat (N M) := ⟨fun a n => Nat.rec 1 (fun _ v => v * a) n⟩

theorem mul_eq (a b : N M) : times a b = a * b := rfl

scoped instance : Lean.Grind.CommSemiring (N M) where
  add_zero := p0
  add_comm := comm
  add_assoc := IU821FO.add_assoc
  mul_comm := times_comm
  mul_assoc := mult_assoc
  mul_one a := (times_comm a 1).trans (unit_times a)
  one_mul := unit_times
  left_distrib := times_add
  right_distrib := add_times
  zero_mul a := (times_comm 0 a).trans (times_zero a)
  mul_zero := times_zero
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := succ_add (literal M n)
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul n a := by
    change Nat.rec 0 (fun _ v => plus v a) n = times (literal M n) a
    induction n with
    | zero => exact ((times_comm 0 a).trans (times_zero a)).symm
    | succ n ih =>
      change plus _ _ = times (S (literal M n)) a
      rw [ih,times_comm (S _),times_s,times_comm a]

scoped instance : Lean.Grind.OrderedRing (N M) where
  zero_lt_one := next _
  mul_lt_mul_of_pos_left := by
    intro a b c h v
    change times c a < times c b
    rw [times_comm c,times_comm c]
    exact RR.Internal.Energy.strict_times h v
  mul_lt_mul_of_pos_right h v := RR.Internal.Energy.strict_times h v

theorem nonneg (x : N M) : 0 ≤ x := zle x

theorem monotone {x y : N M} (a : N M) (u : x ≤ y) : a*x ≤ a*y := by
  change times a x ≤ times a y
  rw [times_comm a,times_comm a]
  exact times_mono u _

theorem cancel_pos {t x y : N M} (h : 0 < t) (e : t*x ≤ t*y) : x ≤ y := by
  apply (total _ _).resolve_right
  intro v
  apply nlt e
  change times t y < times t x
  rw [times_comm t,times_comm t]
  exact RR.Internal.Energy.strict_times v h

theorem quarter (a b t : N M) (sum : a+b=t) (lo : t ≤ 4*a) (hi : 2*a ≤ t) :
    3*t*t ≤ 16*a*b := by
  obtain ⟨x,p⟩ := apart lo
  obtain ⟨y,q⟩ := apart hi
  rw [plus_eq] at p q
  have cert : 16*a*b = 3*t*t + x*(x+4*y) := by grind
  rw [cert]; exact leP _ _

end Counting
end MartinLR.Transfer

