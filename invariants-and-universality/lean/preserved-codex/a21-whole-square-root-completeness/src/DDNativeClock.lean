import Lean
set_option warningAsError true
namespace ToralAbC.Nested.DualGauge.Native
/-- Convert the rotated sheet after twisting to the original row clock,
using the exact residue equation supplied by Decoration.residue_spec. -/
theorem old_sheet_clock (l q k p i z t off r : Nat)
    (hres : (p*r)%q = (off+i)%q) :
    let m := i*(k*l*q)+z*(l*q)+t
    (m*p+i+off)%q = (p*(t+r))%q := by
  intro m
  have hm : m % q = t % q := by
    change (i*(k*l*q)+z*(l*q)+t)%q = t%q
    rw [show i*(k*l*q)+z*(l*q)+t = t + (i*(k*l)+z*l)*q by
      simp only [Nat.add_mul, Nat.mul_assoc]; ac_rfl,
      Nat.add_mul_mod_self_right]
  rw [show m*p+i+off = m*p+(off+i) by ac_rfl, Nat.mul_add]
  calc
    _ = (m*p%q + (off+i)%q)%q := Nat.add_mod ..
    _ = (p*t%q+(p*r)%q)%q := by
      rw [← hres, Nat.mul_mod m p, hm, Nat.mul_comm (t%q), ← Nat.mul_mod p t]
    _ = _ := (Nat.add_mod ..).symm
#print axioms old_sheet_clock
end ToralAbC.Nested.DualGauge.Native

