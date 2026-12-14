module
public import Steiner.FiniteTest
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Steiner.Arithmetic

def f11 {R : Type*} [CommRing R] (x : R) := x^8 - x^7 + x^6 + 4*x^5 + 4*x^4 + 2*x^3 + 5*x - 1

variable {R : Type*} [Field R] (x : R) (hf : f11 x = 0) (hp : (11:R) = 0)

private theorem splitPower {a : R} {n j k : ℕ} (e : n = j+k) : a^n = a^j * a^k := by
  rw [e,pow_add]

include hf hp

set_option maxHeartbeats 1000000

lemma step11_1 : x^(11^1) = -2*x^7 - x^6 - 4*x^5 + 4*x^4 - 5*x^3 + x^2 + 3*x - 5 := by
  unfold f11 at hf
  linear_combination (x^3 + x^2 - 5) * hf + (-x^7 + 2*x^5 + x^4 + x^3 + 2*x) * hp

lemma exclude11_1 : x^(11^1) ≠ x := by
  intro h
  have he := (step11_1 x hf hp).symm.trans h
  unfold f11 at hf
  apply one_ne_zero (α:=R)
  linear_combination (-4*x^7 + 4*x^6 + 2*x^5 - x^4 + 5*x^3 - x^2 + 4*x) * he + (3*x^6 - 4*x^5 - 4*x^4 - 2*x^3 - 2*x^2 - 3*x - 1) * hf + (-x^14 + x^13 - x^12 + 2*x^11 - x^10 + 4*x^9 + 7*x^8 - 4*x^7 + 10*x^6 + 2*x^5 + 2*x^4 + 3*x^3 + 2*x) * hp

lemma step11_2 : x^(11^2) = -x^7 + x^6 + 5*x^5 + 2*x^4 + 4*x^3 - 3*x^2 - 4*x + 3 := by
  have he := step11_1 x hf hp
  rw [show (11^2:ℕ) = 11^1*11 by decide, pow_mul, he]
  unfold f11 at hf
  have h2 : (-2*x^7 - x^6 - 4*x^5 + 4*x^4 - 5*x^3 + x^2 + 3*x - 5)^2 = -4*x^7 - 3*x^6 - 4*x^5 - 5*x^3 + 5*x + 4 := by
    rw [splitPower (show (2:ℕ) = 1+1 by decide), pow_one]
    linear_combination (4*x^6 - 3*x^5 - x^4 + 3*x^2 - 4*x + 1) * hf + (x^13 + x^12 - 2*x^11 + 2*x^10 - x^9 + 4*x^8 - 5*x^7 + 4*x^6 + 6*x^5 - 6*x^4 + 4*x^3 + 2*x^2 - 4*x + 2) * hp
  have h4 : (-2*x^7 - x^6 - 4*x^5 + 4*x^4 - 5*x^3 + x^2 + 3*x - 5)^4 = 3*x^6 + 3*x^5 + x^4 - 4*x^3 + 5*x^2 + 4*x := by
    rw [splitPower (show (4:ℕ) = 2+2 by decide), h2]
    linear_combination (5*x^6 - 4*x^5 - x^4 - 4*x^3 + 5*x^2 + 5*x - 5) * hf + (x^14 + 3*x^13 + 3*x^12 + x^11 + 4*x^10 + 4*x^9 + 3*x^8 - 9*x^7 - 4*x^6 - 4*x^5 - 2*x^4 - 5*x^3 + 6*x + 1) * hp
  have h8 : (-2*x^7 - x^6 - 4*x^5 + 4*x^4 - 5*x^3 + x^2 + 3*x - 5)^8 = 3*x^7 - x^6 - 3*x^5 - x^4 - 3*x^3 + 3*x^2 - 3*x + 2 := by
    rw [splitPower (show (8:ℕ) = 4+4 by decide), h4]
    linear_combination (-2*x^4 + 5*x^3 - 4*x + 2) * hf + (x^12 + x^11 + 2*x^10 - x^9 - x^8 + 3*x^7 + 5*x^6 - x^5 - 3*x^4 + 4*x^3 + 3*x^2 - x) * hp
  have h10 : (-2*x^7 - x^6 - 4*x^5 + 4*x^4 - 5*x^3 + x^2 + 3*x - 5)^10 = 2*x^7 - x^6 + 5*x^4 - 2*x^3 - 5*x^2 + 4*x - 1 := by
    rw [splitPower (show (10:ℕ) = 8+2 by decide), h8, h2]
    linear_combination (-x^6 + 5*x^5 - 2*x^4 + 3*x^3 + x^2 + 5*x + 2) * hf + (-x^14 - x^13 + x^12 + x^11 - x^9 + 3*x^8 - x^7 - 5*x^6 - 5*x^5 - 4*x^4 - x^3 - 2*x^2 - x + 1) * hp
  rw [splitPower (show (11:ℕ) = 10+1 by decide), h10, pow_one]
  linear_combination (-4*x^6 - 4*x^5 + 4*x^4 + 4*x^3 - 5*x^2 - 2*x - 2) * hf + (-x^12 + 2*x^11 + 2*x^10 + x^8 - x^7 + 2*x^6 + 5*x^5 - 6*x^4 + 3*x^3 + 4*x^2 - x) * hp

lemma exclude11_2 : x^(11^2) ≠ x := by
  intro h
  have he := (step11_2 x hf hp).symm.trans h
  unfold f11 at hf
  apply one_ne_zero (α:=R)
  linear_combination (-4*x^7 - x^6 - 4*x^5 - x^4 - 2*x^3 - 5*x^2 - x - 1) * he + (-4*x^6 - x^5 - 2*x^4 - 2*x^3 + 2*x^2 + 4*x - 4) * hf + (2*x^12 + 3*x^11 + 5*x^10 + 2*x^9 + 3*x^8 + 4*x^7 - x^6 + 3*x^5 - 2*x^3 - x^2 + 2*x) * hp

lemma step11_3 : x^(11^3) = -x^7 + 3*x^6 - x^5 - 4*x^4 - x^2 + x + 1 := by
  have he := step11_2 x hf hp
  rw [show (11^3:ℕ) = 11^2*11 by decide, pow_mul, he]
  unfold f11 at hf
  have h2 : (-x^7 + x^6 + 5*x^5 + 2*x^4 + 4*x^3 - 3*x^2 - 4*x + 3)^2 = 3*x^7 - 5*x^6 - 2*x^5 + 2*x^4 + 2*x^3 + x^2 - 4*x + 1 := by
    rw [splitPower (show (2:ℕ) = 1+1 by decide), pow_one]
    linear_combination (x^6 - x^5 + 3*x^3 + 2*x^2 + 2*x + 3) * hf + (-x^12 + 2*x^10 + 3*x^9 + 3*x^8 - 5*x^7 - 4*x^6 - 3*x^5 - 4*x^4 + 3*x^3 - x^2 - 3*x + 1) * hp
  have h4 : (-x^7 + x^6 + 5*x^5 + 2*x^4 + 4*x^3 - 3*x^2 - 4*x + 3)^4 = 4*x^7 - 2*x^6 + 5*x^5 + x^4 + 5*x^3 - 5*x^2 + 4*x - 2 := by
    rw [splitPower (show (4:ℕ) = 2+2 by decide), h2]
    linear_combination (-2*x^6 + x^5 + 5*x^4 - 5*x^2 - 3*x - 3) * hf + (x^14 - 3*x^13 + x^12 + 4*x^11 - 4*x^9 - 5*x^8 + 6*x^7 + 4*x^6 - x^5 + x^4 + 2*x^3 + 3*x^2) * hp
  have h8 : (-x^7 + x^6 + 5*x^5 + 2*x^4 + 4*x^3 - 3*x^2 - 4*x + 3)^8 = x^7 + x^6 + 4*x^5 + 4*x^4 + 4*x^3 + 4*x^2 + 3*x - 3 := by
    rw [splitPower (show (8:ℕ) = 4+4 by decide), h4]
    linear_combination (5*x^6 - 5*x^4 - 4*x^3 - 2*x^2 - 5*x + 4) * hf + (x^14 - x^13 + 4*x^12 - 3*x^11 + 4*x^10 - 3*x^9 + 12*x^8 - 5*x^7 + 9*x^6 - 3*x^5 + 6*x^4 - 6*x^3 + 5*x^2 - 4*x + 1) * hp
  have h10 : (-x^7 + x^6 + 5*x^5 + 2*x^4 + 4*x^3 - 3*x^2 - 4*x + 3)^10 = 3*x^7 + 4*x^6 + 2*x^5 - 4*x^4 + 5*x^3 - x^2 - 5*x - 4 := by
    rw [splitPower (show (10:ℕ) = 8+2 by decide), h8, h2]
    linear_combination (3*x^6 + x^5 + 3*x^4 + 4*x^3 - 5*x^2 - 3*x - 1) * hf + (-2*x^11 - 2*x^10 - 3*x^9 - 3*x^8 - 3*x^7 + 3*x^6 + 2*x^5 - x^4 + x^3 + 2*x) * hp
  rw [splitPower (show (11:ℕ) = 10+1 by decide), h10, pow_one]
  linear_combination (-3*x^6 - 4*x^5 + 5*x^4 - 2*x^3 - 2*x^2 - x + 2) * hf + (x^12 + 5*x^11 + 4*x^10 + 3*x^6 - 5*x^5 - 4*x^4 + 2*x^3 + 3*x^2 - x - 1) * hp

lemma exclude11_3 : x^(11^3) ≠ x := by
  intro h
  have he := (step11_3 x hf hp).symm.trans h
  unfold f11 at hf
  apply one_ne_zero (α:=R)
  linear_combination (-2*x^7 - x^6 + 2*x^5 - 3*x^4 + 3*x^2 - 4*x + 5) * he + (-2*x^6 + 3*x^5 - 3*x^4 - 5*x^3 + x^2 + 5*x + 4) * hf + (x^12 - x^11 + x^9 + 5*x^7 - 4*x^6 - 3*x^5 + 2*x^4 - 2*x^3 - 2*x^2 - x) * hp

lemma step11_4 : x^(11^4) = -x^7 + x^6 - 2*x^5 + 3*x^4 - x^3 + 2*x^2 + 4*x - 4 := by
  have he := step11_3 x hf hp
  rw [show (11^4:ℕ) = 11^3*11 by decide, pow_mul, he]
  unfold f11 at hf
  have h2 : (-x^7 + 3*x^6 - x^5 - 4*x^4 - x^2 + x + 1)^2 = -x^5 + 3*x^4 - 5*x^3 + 4*x^2 + 3*x := by
    rw [splitPower (show (2:ℕ) = 1+1 by decide), pow_one]
    linear_combination (x^6 - 5*x^5 + 5*x^4 - 3*x^3 - 4*x^2 - 4*x - 1) * hf + (x^11 - x^10 + x^9 + x^8 + 2*x^7 + 7*x^6 - x^5 + 2*x^4 + 2*x^3 + x^2) * hp
  have h4 : (-x^7 + 3*x^6 - x^5 - 4*x^4 - x^2 + x + 1)^4 = -2*x^7 + 2*x^6 - x^5 - x^4 + 4*x^3 + 2*x^2 - 4*x + 2 := by
    rw [splitPower (show (4:ℕ) = 2+2 by decide), h2]
    linear_combination (x^2 - 5*x + 2) * hf + (x^8 - 3*x^7 + 5*x^6 - x^5 - x^4 + x^3 + 3*x^2 - x) * hp
  have h8 : (-x^7 + 3*x^6 - x^5 - 4*x^4 - x^2 + x + 1)^8 = 2*x^6 + 3*x^4 + 3*x^3 - 2*x^2 - 4*x - 3 := by
    rw [splitPower (show (8:ℕ) = 4+4 by decide), h4]
    linear_combination (4*x^6 - 4*x^5 - x^3 + 2*x^2 - x + 4) * hf + (-x^11 - 2*x^10 + 2*x^9 + 2*x^8 - 5*x^7 + 4*x^6 - 4*x^4 - 2*x^3 + 3*x^2 - 3*x + 1) * hp
  have h10 : (-x^7 + 3*x^6 - x^5 - 4*x^4 - x^2 + x + 1)^10 = x^7 - 2*x^5 + 3*x^4 + 4*x^3 + 4*x^2 - 5*x := by
    rw [splitPower (show (10:ℕ) = 8+2 by decide), h8, h2]
    linear_combination (-2*x^3 + 4*x^2 + 4*x) * hf + (-x^9 + 2*x^8 - x^7 - 3*x^6 + x^4 - 3*x^3 - 4*x^2) * hp
  rw [splitPower (show (11:ℕ) = 10+1 by decide), h10, pow_one]
  linear_combination (-x^6 + 2*x^5 + 4*x^4 + 4*x^3 + 3*x^2 - 4) * hf + (-x^11 - x^9 - 3*x^8 - 6*x^7 - 4*x^6 + x^5 + x^3 + x) * hp

lemma exclude11_4 : x^(11^4) ≠ x := by
  intro h
  have he := (step11_4 x hf hp).symm.trans h
  unfold f11 at hf
  apply one_ne_zero (α:=R)
  linear_combination (-2*x^7 - 3*x^6 + 2*x^5 + 4*x^3 - 3*x^2 - x - 3) * he + (-2*x^6 - 3*x^5 - 2*x^3 - 5*x) * hf + (x^11 + 3*x^10 + x^9 + 3*x^8 + 3*x^6 + x^5 + 2*x^4 + 2*x^3 + 2*x^2 - 1) * hp

end Steiner.Arithmetic
