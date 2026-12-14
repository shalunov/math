module
public import Steiner.FiniteTest
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Steiner.Arithmetic

def f19 {R : Type*} [CommRing R] (x : R) := x^5 + 9*x^4 + 8*x^3 - 9*x^2 + 7*x - 2

variable {R : Type*} [Field R] (x : R) (hf : f19 x = 0) (hp : (19:R) = 0)

private theorem splitPower {a : R} {n j k : ℕ} (e : n = j+k) : a^n = a^j * a^k := by
  rw [e,pow_add]

include hf hp

set_option maxHeartbeats 1000000

lemma step19_1 : x^(19^1) = 2*x^4 + x^3 + 4*x^2 - 3*x + 3 := by
  unfold f19 at hf
  linear_combination (x^14 - 9*x^13 - 3*x^12 - 6*x^11 + 9*x^10 + 5*x^9 + 3*x^8 - 7*x^7 + 9*x^6 + 4*x^5 + 8*x^4 - 6*x^3 + 6*x^2 - x - 8) * hf + (4*x^17 + 6*x^16 - x^15 - 9*x^13 + 3*x^12 - x^10 - 10*x^9 + 2*x^8 - 3*x^7 + 3*x^6 - 7*x^5 + 10*x^4 - 3*x^2 + 3*x - 1) * hp

lemma exclude19_1 : x^(19^1) ≠ x := by
  intro h
  have he := (step19_1 x hf hp).symm.trans h
  unfold f19 at hf
  apply one_ne_zero (α:=R)
  linear_combination (x^4 - 7*x^3 + 7*x^2 + 3*x + 4) * he + (-2*x^3 - 7*x^2 - 8*x - 4) * hf + (2*x^7 + 4*x^6 + 7*x^5 - x^4 + 2*x^3 - x^2 + x - 1) * hp

lemma step19_2 : x^(19^2) = -7*x^4 - 9*x^3 + 7*x^2 - 9*x + 7 := by
  have he := step19_1 x hf hp
  rw [show (19^2:ℕ) = 19^1*19 by decide, pow_mul, he]
  unfold f19 at hf
  have h2 : (2*x^4 + x^3 + 4*x^2 - 3*x + 3)^2 = -3*x^3 + 7*x^2 - 2*x + 3 := by
    rw [splitPower (show (2:ℕ) = 1+1 by decide), pow_one]
    linear_combination (4*x^3 + 6*x^2 + 7*x - 3) * hf + (-2*x^7 - 4*x^6 - 4*x^5 + x^4 + 2*x^3 - 2*x^2 + x) * hp
  have h4 : (2*x^4 + x^3 + 4*x^2 - 3*x + 3)^4 = -6*x^4 - 7*x^3 - 3*x^2 - 7*x - 9 := by
    rw [splitPower (show (4:ℕ) = 2+2 by decide), h2]
    linear_combination (9*x - 9) * hf + (-6*x^5 + 4*x^4 + 6*x^3 - 5*x^2 + 4*x) * hp
  have h8 : (2*x^4 + x^3 + 4*x^2 - 3*x + 3)^8 = -5*x^4 + 3*x^3 - 4*x^2 + 9*x - 5 := by
    rw [splitPower (show (8:ℕ) = 4+4 by decide), h4]
    linear_combination (-2*x^3 + 7*x^2 - 5) * hf + (2*x^8 + 5*x^7 + 2*x^6 + 3*x^5 + 18*x^4 + 8*x^3 + 4*x^2 + 8*x + 4) * hp
  have h16 : (2*x^4 + x^3 + 4*x^2 - 3*x + 3)^16 = -2*x^4 - 5*x^3 + 6*x^2 - 9*x - 8 := by
    rw [splitPower (show (16:ℕ) = 8+8 by decide), h8]
    linear_combination (6*x^3 - 8*x^2 - 3*x - 7) * hf + (x^8 - 4*x^7 + 4*x^6 + 2*x^5 + 5*x^4 + 3*x^2 - 2*x + 1) * hp
  have h18 : (2*x^4 + x^3 + 4*x^2 - 3*x + 3)^18 = 4*x^3 + 2*x^2 - 3*x - 5 := by
    rw [splitPower (show (18:ℕ) = 16+2 by decide), h16, h2]
    linear_combination (6*x^2 + 4*x) * hf + (-3*x^6 - 7*x^5 + 5*x^4 - 4*x^3 - 2*x^2 - 1) * hp
  rw [splitPower (show (19:ℕ) = 18+1 by decide), h18, pow_one]
  linear_combination (8*x^2 - 7*x - 8) * hf + (-3*x^6 + x^5 + 10*x^4 - 3*x^3 - x^2 + 3*x - 2) * hp

lemma exclude19_2 : x^(19^2) ≠ x := by
  intro h
  have he := (step19_2 x hf hp).symm.trans h
  unfold f19 at hf
  apply one_ne_zero (α:=R)
  linear_combination (7*x^4 - 8*x^3 - 3*x^2 - 3*x - 1) * he + (-8*x^3 + 3*x^2 + 9*x - 4) * hf + (3*x^8 + 4*x^7 - 6*x^6 - 5*x^5 - 5*x^4 + 6*x^3 - 5*x^2 + 3*x) * hp

end Steiner.Arithmetic
