module

public import BellTeleport
public import SeedState
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-! The byproduct formula in the presence of an arbitrary entangled
reference, needed when simulating an interactive quantum transcript. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker
noncomputable section
namespace Marginal.Hash
open Marginal.Seed
variable {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]

def side (X : Type) [DecidableEq X] (K : Op (Word D)) := K ⊗ₖ (1:Op X)

lemma side_unit (X : Type) [Fintype X] [DecidableEq X] (x y : Word D) :
    (side X (pauli x y))ᴴ * side X (pauli x y) = 1 := by
  rw [side,conjTranspose_kronecker,← mul_kronecker_mul,pauli_unit,conjTranspose_one,
    one_mul,one_kronecker_one]

def tele (x y : Word D) (ρ : Op (Word D × X)) :=
  ∑ u, ∑ v, substate (side X (transfer x y u v)) ρ

lemma actual (x y : Word D) (ρ : Op (Word D × X)) :
    tele x y ρ = substate (side X (pauli x y)) ρ := by
  have h (u v : Word D) : substate (side X (transfer x y u v)) ρ =
      ((Fintype.card (Word D):ℂ)^2)⁻¹ • substate (side X (pauli x y)) ρ := by
    unfold substate side
    rw [transfer_exact,smul_kronecker,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul,star_div₀,sign_star,star_natCast,div_mul_div_comm,
      sign_sq,one_div,pow_two]
  unfold tele; simp_rw [h]
  have ht : (Fintype.card (Word D):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [sum_const,card_univ,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,smul_smul,← sq,mul_inv_cancel₀ (pow_ne_zero 2 ht),
    one_smul]

lemma actual_state (x y : Word D) {ρ : Op (Word D × X)} (h : State ρ) :
    State (tele x y ρ) := by
  rw [actual]; refine ⟨substate_nonneg h _,?_⟩
  rw [mass_relation,mul_one,side_unit];exact h.2

lemma exact_clean (ρ : Op (Word D × X)) : tele 0 0 ρ = ρ := by
  rw [actual,pauli_clean,side,one_kronecker_one,substate,one_mul,conjTranspose_one,mul_one]

#print axioms exact_clean
#print axioms actual_state
end Marginal.Hash
end
