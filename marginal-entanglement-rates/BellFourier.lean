module

public import BellTransform
public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Binary characters and the two-sided Walsh measurement of a Bell word.
All amplitudes here are unnormalized: each Walsh matrix has Hilbert
norm scaling √N and the pair of them has scaling N. -/
open Matrix Finset
noncomputable section
namespace Marginal.Hash
variable {D : Type} [Fintype D] [DecidableEq D]

def sign (b : B) : ℂ := if b = 0 then 1 else -1
lemma sign_add (a b : B) : sign (a + b) = sign a * sign b := by
  have ha : a=0 ∨ a=1 := or_iff_not_imp_left.mpr (bit_one a)
  have hb : b=0 ∨ b=1 := or_iff_not_imp_left.mpr (bit_one b)
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [sign,bit_double]

@[simp] lemma sign_zero : sign 0 = 1 := if_pos rfl
@[simp] lemma sign_sq (a : B) : sign a * sign a = 1 := by
  rw [← sign_add,bit_double,sign_zero]
@[simp] lemma sign_star (a : B) : star (sign a) = sign a := by
  unfold sign; split <;> simp

lemma orthogonal (x : Word D) :
    (∑ i : Word D, sign (i ⬝ᵥ x)) = if x = 0 then (Fintype.card (Word D) : ℂ) else 0 := by
  by_cases h : x=0
  · simp [h]
  obtain ⟨j,hj⟩ : ∃ i, x i ≠ 0 := by by_contra! z;exact h (funext z)
  have ht : (∑ i : Word D, sign (i ⬝ᵥ x)) = ∑ i : Word D, -sign (i ⬝ᵥ x) := by
    symm
    refine Fintype.sum_equiv (Equiv.addRight (Pi.single j (1:B))) _ _ ?_
    intro i
    change _ = sign ((i + Pi.single j 1) ⬝ᵥ x)
    rw [add_dotProduct,sign_add,dotProduct_comm (Pi.single j _),dotProduct_single_one]
    simp [sign,hj]
  rw [sum_neg_distrib] at ht
  rw [if_neg h]
  linear_combination ht/2

lemma xor_zero (x y : Word D) : x+y=0 ↔ x=y := by
  constructor
  · intro h
    simpa only [add_assoc,word_double,add_zero,zero_add] using congrArg (fun a => a+y) h
  · rintro rfl;exact word_double _

lemma xor_test (a b x : Word D) : b=a+x ↔ a+b=x := by
  constructor
  · rintro rfl;rw [← add_assoc,word_double,zero_add]
  · rintro rfl;rw [← add_assoc,word_double,zero_add]

lemma walsh_orthogonal (a b : Word D) :
    (∑ t, sign (t ⬝ᵥ a)*sign (t ⬝ᵥ b)) =
    if a=b then (Fintype.card (Word D) : ℂ) else 0 := by
  simp only [← sign_add,← dotProduct_add,orthogonal,xor_zero]

def ket (x y a b : Word D) : ℂ := if b=a+x then sign (a ⬝ᵥ y) else 0

lemma ket_z (x y a b : Word D) :
    ket x y a b = if a+b=x then sign (a ⬝ᵥ y) else 0 := by simp only [ket,xor_test]

lemma ket_x (x y a b : Word D) :
    (∑ u, ∑ v, sign (u ⬝ᵥ a)*sign (v ⬝ᵥ b)*ket x y u v) =
    if a+b = y then sign (x ⬝ᵥ b)*Fintype.card (Word D) else 0 := by
  have row (u : Word D) :
      (∑ v, sign (u ⬝ᵥ a)*sign (v ⬝ᵥ b)*ket x y u v) =
      sign (x ⬝ᵥ b) * sign (u ⬝ᵥ (a+b+y)) := by
    simp only [ket,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,add_dotProduct,dotProduct_add,sign_add]
    ring
  simp_rw [row]
  rw [← Finset.mul_sum,orthogonal]
  simp only [xor_zero,mul_ite,mul_zero]

#print axioms ket_x
end Marginal.Hash
end
