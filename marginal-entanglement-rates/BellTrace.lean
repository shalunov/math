module

public import BellOutcome
public import SeedState

@[expose] public section

/-! Normalization of the Bell-word output and its operational distance.
For every binary measurement, uncorrectable branches contribute at most
their probability. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Hash
open Marginal.Seed
variable {D : Type} [Fintype D] [DecidableEq D]

def density (x y : Word D) : Op (Pair D) := Matrix.of (projector x y)

lemma density_pos (x y : Word D) : 0 ≤ density x y := by
  let M : Matrix (Pair D) Unit ℂ := Matrix.of fun a _ => ket x y a.1 a.2
  have eq : density x y = (1 / (Fintype.card (Word D) : ℝ)) • (M * Mᴴ) := by
    ext a b
    simp [density,projector,outer,Matrix.mul_apply,M,Complex.real_smul,div_eq_mul_inv,mul_comm]
  rw [eq]
  exact ((posSemidef_self_mul_conjTranspose M).smul (by positivity : (0:ℝ)
    ≤ 1 / (Fintype.card (Word D):ℝ))).nonneg

lemma density_diag (x y : Word D) (a b : Word D) :
    density x y (a,b) (a,b) =
    if b = a + x then (1:ℂ)/Fintype.card (Word D) else 0 := by
  simp only [density,of_apply,projector,outer,ket]
  split <;> simp

lemma density_state (x y : Word D) : State (density x y) := by
  refine ⟨density_pos _ _,?_⟩
  rw [p_identity]
  have h : (Fintype.card (Word D):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp [Matrix.trace,Fintype.sum_prod_type,density_diag,h]

variable {A X : Type} [Fintype A] [Fintype X] [DecidableEq X]

lemma prob_mix (p : A → ℝ) (U : A → Op X) (E : Op X) :
    prob (∑ a, p a • U a) E = ∑ a, p a * prob (U a) E := by
  simp only [prob,Finset.sum_mul,Matrix.smul_mul,Matrix.trace_sum,trace_smul,
    Complex.re_sum,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]

lemma mixture_state (p : A → ℝ) (U : A → Op X) (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1)
    (hs : ∀ a, State (U a)) : State (∑ a, p a • U a) := by
  refine ⟨sum_nonneg fun a _ => ((hs a).1.posSemidef.smul (hp a)).nonneg,?_⟩
  rw [prob_mix]
  simp only [fun a => (hs a).2,mul_one,ht]

lemma mixture_close (p : A → ℝ) (U : A → Op X) (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1)
    (hs : ∀ a, State (U a)) {T : Op X} (hT : State T)
    (good : A → Prop) [DecidablePred good] (he : ∀ a, good a → U a = T)
    {ε : ℝ} (htail : (∑ a, if good a then 0 else p a) ≤ ε) :
    close (∑ a, p a • U a) T ε := by
  intro E hE hB
  have hd : (∑ a, p a * prob T E) = prob T E := by rw [← sum_mul,ht,one_mul]
  rw [prob_mix,← hd,← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine le_trans (sum_le_sum ?_) htail
  intro a _
  by_cases h : good a
  · simp [h,he a h]
  rw [if_neg h,← mul_sub,abs_mul,abs_of_nonneg (hp a)]
  have hu := prob_bound (hs a) hB
  have hv := prob_nonneg (hs a).1 hE
  have ht0 := prob_nonneg hT.1 hE
  have ht1 := prob_bound hT hB
  apply mul_le_of_le_one_right (hp a)
  rw [abs_le];constructor <;> linarith

#print axioms mixture_close
end Marginal.Hash
end
