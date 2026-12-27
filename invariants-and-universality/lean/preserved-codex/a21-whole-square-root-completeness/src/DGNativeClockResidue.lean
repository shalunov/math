import NativeClock
import DGNames
namespace ToralAbC.NativeClock
theorem clock_eval (n q i : Nat) :
    clock (2^n*q) q i = (Twist.offset n q (i%(Twist.blocks n q)) + i/(Twist.blocks n q))%q := by
  have hB : Twist.blocks n q = 4*(2^n*q) := by
    unfold Twist.blocks
    rw [Nat.pow_add]
    change (2^n * 4) * q = 4*(2^n*q)
    ac_rfl
  have hM : 2^(n+1)*q = 2*(2^n*q) := by
    rw [Nat.pow_succ]
    ac_rfl
  have hk (i : Nat) : Twist.offset n q i % q = raw (2^n*q) i % q := by
    simp only [Twist.offset, raw, hM]
    repeat' first | split | simp_all
  rw [clock,hB,Nat.add_comm (i / (4*(2^n*q)))]
  rw [← Nat.mod_add_mod (raw (2^n*q) _) _, ← Nat.mod_add_mod (Twist.offset n q _) _, hk]

theorem residue_primitive (n q p c d : Nat) (r : Nat → Nat → Nat)
    (hq : 2 ≤ q) (hc : 0 < c)
    (hSpec : ∀ m j, (p*r m j)%q = (Twist.offset n q j + m)%q)
    (h : ∀ i, r ((i/c)/(Twist.blocks n q)) ((i/c)%(Twist.blocks n q)) =
      r (((i+d)/c)/(Twist.blocks n q)) (((i+d)/c)%(Twist.blocks n q))) :
    (4*(2^n*q)*q*c) ∣ d := by
  have hn : 0 < 2^n := Nat.pow_pos (by decide)
  have hM : 2 ≤ 2^n*q := Nat.le_trans hq (Nat.le_mul_of_pos_left q hn)
  apply repeat_clock_primitive _ _ _ _ hq hM (Nat.dvd_mul_left _ _) hc
  intro i
  simp only [clock_eval,← hSpec,h i]

theorem twist_residue_primitive (n : Nat) (a : Angle) (c d : Nat)
    (hq : 2 ≤ a.q) (hc : 0 < c)
    (h : ∀ i, Symbolic.Decoration.residue n a ((i/c)/(Twist.blocks n a.q)) ((i/c)%(Twist.blocks n a.q)) =
      Symbolic.Decoration.residue n a (((i+d)/c)/(Twist.blocks n a.q)) (((i+d)/c)%(Twist.blocks n a.q))) :
    (4*(2^n*a.q)*a.q*c) ∣ d :=
  residue_primitive n a.q a.p c d (Symbolic.Decoration.residue n a) hq hc
    (Symbolic.Decoration.residue_spec n a) h
end ToralAbC.NativeClock
