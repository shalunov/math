import IUExpansion
import IUBranch

/-! Two successive Feldman scales, including an increasing prime factor. -/
noncomputable section
open Function Equiv Filter Topology
namespace ToralAbC.Symbolic.Rule
open Expansion

def margin : ℕ → ℕ
  | 0 => (Nat.exists_infinite_primes 257).choose
  | n+1 => (Nat.exists_infinite_primes (2 * margin n + 1)).choose

theorem margin_prime (n : ℕ) : (margin n).Prime := by
  cases n with
  | zero => exact (Nat.exists_infinite_primes 257).choose_spec.2
  | succ n => exact (Nat.exists_infinite_primes (2 * margin n + 1)).choose_spec.2

theorem margin_pos (n : ℕ) : 0 < margin n := (margin_prime n).pos

theorem margin_double (n : ℕ) : 2*margin n < margin (n+1) :=
  (Nat.exists_infinite_primes (2 * margin n + 1)).choose_spec.1

def shape (n : ℕ) : Sizes :=
  ⟨2^(8+n),2,8,2 * margin (n+1)^2,by have := margin_pos (n+1); positivity,le_trans (by decide : 8 ≤ (2:ℕ)^8)
    (Nat.pow_le_pow_right (by decide) (by omega)),by decide,by decide⟩
theorem alphabet_size (n : ℕ) : letters (shape n) = 2^(12+n) := by
  change 2^(8+n)*(2*8) = _
  rw [show 12+n = 8+n+4 by omega,pow_add _ _ 4]
  rfl

end ToralAbC.Symbolic.Rule
