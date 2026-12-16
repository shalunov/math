module

public import RepairProgram
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section


/-! Arbitrary one-site pure targets. The whole-block basis matrix is a
change of coordinates for verification only, not a physical operation.
The primitive gates below act on just one addressed site. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal
namespace Physical
variable {A H : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]

def copies (A : Type) [Fintype A] (W : A → Matrix H H ℂ) :
    Matrix (A → H) (A → H) ℂ := Matrix.of fun y x => ∏ i, W i (y i) (x i)

lemma copies_mul (W V : A → Matrix H H ℂ) :
    copies A W * copies A V = copies A (fun i => W i * V i) := by
  ext y x
  simp only [copies,of_apply,mul_apply,Finset.prod_mul_distrib,Fintype.prod_sum]

lemma copies_star (W : A → Matrix H H ℂ) : (copies A W)ᴴ = copies A (fun i => (W i)ᴴ) := by
  ext y x
  simp [copies]

lemma copies_one : copies A (fun _ => (1 : Matrix H H ℂ)) = 1 := by
  ext y x
  simp only [copies,of_apply,one_apply,Fintype.prod_ite_zero,Finset.prod_const_one]
  simp only [funext_iff]

lemma left_basis {W : A → Matrix H H ℂ} (hW : ∀ i, (W i)ᴴ * W i = 1) :
    (copies A W)ᴴ * copies A W = 1 := by
  simp only [copies_star,copies_mul,hW,copies_one]

lemma right_basis {W : A → Matrix H H ℂ} (hW : ∀ i, (W i)ᴴ * W i = 1) :
    copies A W * (copies A W)ᴴ = 1 := mul_eq_one_comm.mp (left_basis hW)

lemma copies_update (W : A → Matrix H H ℂ) (y x : A → H) (i : A) (a : H) :
    copies A W (Function.update y i a) x =
      W i a (x i) * ∏ j ∈ univ.erase i, W j (y j) (x j) := by
  simp only [copies,Matrix.of_apply]
  rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  congr 1
  apply prod_congr rfl; intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

def atSite (i : A) (T : Matrix H H ℂ) (v : (A → H) → ℂ) (y : A → H) : ℂ :=
  ∑ a, T (y i) a * v (Function.update y i a)

lemma action (i : A) (W : A → Matrix H H ℂ) (T : Matrix H H ℂ) (x y : A → H) :
    atSite i T (fun a => copies A W a x) y =
      (T * W i) (y i) (x i) * ∏ j ∈ univ.erase i, W j (y j) (x j) := by
  simp only [atSite,copies_update,Matrix.mul_apply,Finset.sum_mul,mul_assoc]

variable [Zero H]

/-- Reflection about the target column. -/
def test (W : Matrix H H ℂ) : Matrix H H ℂ :=
  W * Matrix.diagonal (fun h => if h=0 then 1 else -1) * Wᴴ

/-- Replace by the target, recording the discarded vector's basis label. -/
def resetGate (W : Matrix H H ℂ) (h : H) : Matrix H H ℂ :=
  W * Matrix.single 0 h 1 * Wᴴ

lemma test_columns {W : Matrix H H ℂ} (hW : Wᴴ * W = 1) (y x : H) :
    (test W * W) y x = if x ≠ 0 then -W y x else W y x := by
  rw [test,mul_assoc _ Wᴴ W,hW,mul_one,mul_diagonal]
  by_cases hx : x=0 <;> simp [hx]

lemma test_unit {W : Matrix H H ℂ} (hW : Wᴴ * W = 1) :
    (test W)ᴴ * test W = 1 := by
  let T : Matrix H H ℂ := Matrix.diagonal (fun h => if h=0 then 1 else -1)
  have ht : Tᴴ * T = 1 := by
    unfold T
    rw [diagonal_conjTranspose,diagonal_mul_diagonal]
    ext x y
    by_cases h : x=y
    · subst y;by_cases hx : x=0 <;> simp [hx]
    · simp [diagonal_apply_ne _ h,Matrix.one_apply,h]
  change (W * T * Wᴴ)ᴴ * (W * T * Wᴴ) = 1
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
  calc
    _ = W * Tᴴ * (Wᴴ * W) * T * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = W * (Tᴴ * T) * Wᴴ := by rw [hW]; simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = 1 := by rw [ht,mul_one];exact mul_eq_one_comm.mp hW

lemma reset_columns {W : Matrix H H ℂ} (hW : Wᴴ * W = 1) (h y x : H) :
    (resetGate W h * W) y x = if h=x then W y 0 else 0 := by
  rw [resetGate,mul_assoc _ Wᴴ W,hW,mul_one]
  by_cases he : h=x
  · subst x; simp
  · rw [mul_single_apply_of_ne _ _ _ _ _ (Ne.symm he),if_neg he]

lemma full_phase {W : A → Matrix H H ℂ} (hW : ∀ i, (W i)ᴴ * W i = 1) (i : A) (x y : A → H) :
    atSite i (test (W i)) (fun a => copies A W a x) y =
      if x i ≠ 0 then -copies A W y x else copies A W y x := by
  rw [action,test_columns (hW i),ite_mul,neg_mul,← copies_update,Function.update_eq_self]

lemma full_reset {W : A → Matrix H H ℂ} (hW : ∀ i, (W i)ᴴ * W i = 1)
    (i : A) (h : H) (x y : A → H) :
    atSite i (resetGate (W i) h) (fun a => copies A W a x) y =
      if h=x i then copies A W y (Function.update x i 0) else 0 := by
  rw [action,reset_columns (hW i),ite_mul,zero_mul]
  by_cases he : h=x i
  · rw [if_pos he,if_pos he]
    simp only [copies,Matrix.of_apply]
    rw [← mul_prod_erase _ (fun j => W j (y j) (Function.update x i 0 j)) (mem_univ i),
      Function.update_self]
    congr 1
    apply prod_congr rfl;intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  · simp [he]

#print axioms full_phase
#print axioms full_reset
end Physical
end Marginal
end
