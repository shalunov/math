module

public import Tests
public import ScoutedLoss

/-! Hankel characters, signed tests, and displacement. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 660000
noncomputable section

namespace Spectral
open Finset AddChar
variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] [DecidableEq K]
variable {n : ℕ} (ψ : AddChar F K) {x₀ : F}

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (S : Submodule K V)

theorem spike_loss {p : ℕ} [CharP F p] (hp : p = 2 ∨ p = 3)
    (hch : (p:K) ≠ 0) (hcard : (Fintype.card F:K) ≠ 0)
    (hx : ψ x₀ ≠ 1) (h : 2*n ≤ Fintype.card F)
    {L : ℕ} (hL : 0 < L) (hc : (Fintype.card (Fin n → F):ℝ)^2 ≤ Real.exp ((L:ℝ)/36))
    (U : Motion (Fin n → F) K V) {Δ : ℝ}
    (hu : ∀ z a, loss S (U.move (spike n z a)).toLinearMap ≤ Δ)
    (A : Fin n → F) :
    loss S (U.move A).toLinearMap ≤ 12 * Real.sqrt L * Δ := by
  apply scouted_loss S (dotPair ψ hx hcard n) U hp hch (ψ x₀) (char_exp ψ _) hx
    (fun _ _ => char_exp ψ _) hL hc (θ:=F × F × Fin 3)
    (spike_test n) (spike_leaf ψ x₀) _ (spike_reliable ψ hp hx h) _ A
  · intro a
    unfold spike_leaf
    rw [← pow_mul,mul_comm,pow_mul,char_exp (p:=p) ψ,one_pow]
  · intro a
    exact hu a.1 a.2.1

end Spectral
