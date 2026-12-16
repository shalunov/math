module

public import BellFourier
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-! Teleporting a whole word with a Bell word of arbitrary Pauli label.
The unnormalized local measurement rows have squared norm N, and the
resource ket has squared norm N; the branch amplitude uses 1/N. -/
open Matrix Finset
noncomputable section
namespace Marginal.Hash
variable {D : Type} [Fintype D] [DecidableEq D]

lemma bell_orthogonal (x y u v : Word D) :
    (∑ i, ∑ j, ket x y i j*ket u v i j) =
    if x=u ∧ y=v then (Fintype.card (Word D):ℂ) else 0 := by
  by_cases he : x=u
  · subst u
    simp only [ket,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,walsh_orthogonal,true_and]
  · simp [ket,ite_mul,he,Ne.symm he]

lemma bell_complete (i j a b : Word D) :
    (∑ x, ∑ y, ket x y i j*ket x y a b) =
    if i=a ∧ j=b then (Fintype.card (Word D):ℂ) else 0 := by
  rw [sum_comm]
  simp only [ket_z,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  by_cases he : a+b=i+j
  · have hf : i=a ∧ j=b ↔ i=a := by
      refine ⟨And.left,?_⟩
      intro hz;subst a
      exact ⟨rfl,(add_left_cancel he).symm⟩
    simp only [he,ite_true,hf,dotProduct_comm i,dotProduct_comm a,walsh_orthogonal]
  · have hf : ¬(i=a ∧ j=b) := by rintro ⟨rfl,rfl⟩;exact he rfl
    simp [he,hf]

def transfer (x y u v : Word D) : Matrix (Word D) (Word D) ℂ :=
  Matrix.of fun r a =>
   sign (r ⬝ᵥ v) * (∑ c, ket u v a c * ket x y c (r+u)) / Fintype.card (Word D)

def pauli (x y : Word D) : Matrix (Word D) (Word D) ℂ :=
  Matrix.of fun r a => ket x y a r

lemma transfer_exact (x y u v : Word D) :
    transfer x y u v =
    (sign (x ⬝ᵥ v + u ⬝ᵥ y) / Fintype.card (Word D)) • pauli x y := by
  ext r a
  simp only [transfer,of_apply,pauli,Matrix.smul_apply,smul_eq_mul,ket,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,ite_true]
  have h : r+u=a+u+x ↔ r=a+x := by rw [add_right_comm,add_right_cancel_iff]
  simp only [h]
  split
  · next hr =>
      rw [hr,add_dotProduct,add_dotProduct,sign_add,sign_add,sign_add]
      have hv := sign_sq (a ⬝ᵥ v)
      conv_rhs => rw [← one_mul (_ * _),← hv]
      ring
  · simp

lemma pauli_unit (x y : Word D) :
    (pauli x y)ᴴ * pauli x y = 1 := by
  ext i j
  simp only [pauli,Matrix.mul_apply,conjTranspose_apply,of_apply,ket,apply_ite star,sign_star,
    star_zero,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,add_right_cancel_iff,
    Matrix.one_apply]
  by_cases h : i=j
  · subst j; simp
  simp [h,Ne.symm h]

lemma pauli_clean : pauli (0 : Word D) 0 = 1 := by
  ext r a;simp [pauli,ket,Matrix.one_apply]

lemma byproduct (x y : Word D) (ρ : Matrix (Word D) (Word D) ℂ) :
    (∑ u, ∑ v, transfer x y u v * ρ * (transfer x y u v)ᴴ) =
      pauli x y * ρ * (pauli x y)ᴴ := by
  have h (u v : Word D) : transfer x y u v * ρ * (transfer x y u v)ᴴ =
      ((Fintype.card (Word D):ℂ)^2)⁻¹ • (pauli x y * ρ * (pauli x y)ᴴ) := by
    rw [transfer_exact,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,star_div₀,sign_star,star_natCast,div_mul_div_comm,sign_sq,one_div,pow_two]
  simp_rw [h]
  have ht : (Fintype.card (Word D):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [sum_const,card_univ,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ,
    ← Nat.cast_smul_eq_nsmul ℂ,smul_smul,smul_smul,← sq,mul_inv_cancel₀ (pow_ne_zero 2 ht),
    one_smul]

#print axioms bell_complete
#print axioms byproduct
end Marginal.Hash
end
