module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases

@[expose] public section

open Finset
namespace Inhomogeneous
noncomputable section

variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Vec (n : ℕ) := Fin n → ℝ
def Hit (A : Mat n) (c : Vec n) : Prop :=
  ∃ x : Fin n → ℤ, ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ n

/-- A logarithmic AM-GM bound, including the equality case. -/
lemma log_prod_le_sum_sub {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hpos : ∀ i ∈ s, 0 < g i) :
    Real.log (∏ i ∈ s, g i) ≤ ∑ i ∈ s, (g i - 1) := by
  rw [Real.log_prod (fun i hi => (hpos i hi).ne')]
  exact sum_le_sum (fun i hi => Real.log_le_sub_one_of_pos (hpos i hi))

lemma amgm_rigid {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ g i) (hp : 1 ≤ ∏ i ∈ s, g i)
    (hs : ∑ i ∈ s, g i ≤ (s.card : ℝ)) : ∀ i ∈ s, g i = 1 := by
  have hp' : 0 < ∏ i ∈ s, g i := lt_of_lt_of_le zero_lt_one hp
  have hpos : ∀ i ∈ s, 0 < g i := by
    intro i hi
    exact lt_of_le_of_ne (hn i hi) (fun h => hp'.ne' (prod_eq_zero hi h.symm))
  have hl := Real.log_nonneg hp
  rw [Real.log_prod (fun i hi => (hpos i hi).ne')] at hl
  intro i hi
  by_contra hx
  have hlt := sum_lt_sum (s := s)
    (f := fun j => Real.log (g j)) (g := fun j => g j - 1)
    (fun j hj => Real.log_le_sub_one_of_pos (hpos j hj))
    ⟨i, hi, Real.log_lt_sub_one_of_pos (hpos i hi) hx⟩
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at hlt
  linarith

lemma prod_sq_scaled (x : Vec n) :
    (∏ i, (4*x i ^ 2)) = ((2:ℝ)^n * ∏ i, |x i|)^2 := by
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_pow, ← prod_pow]
  simp only [sq_abs]
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

lemma closest_rigid (x : Vec n) (h : ∑ i, x i ^ 2 ≤ (n : ℝ)/4)
    (hp : (1:ℝ)/2^n ≤ ∏ i, |x i|) : ∀ i, |x i| = 1/2 := by
  have hp1 : 1 ≤ (2:ℝ)^n * ∏ i, |x i| := by
    rw [mul_comm]; exact (div_le_iff₀ (by positivity : (0:ℝ)<2^n)).mp hp
  have hu : 1 ≤ ∏ i, (4*x i ^ 2) := by
    rw [prod_sq_scaled]
    nlinarith
  have hs : (∑ i, 4*x i ^ 2) ≤ ((univ : Finset (Fin n)).card : ℝ) := by
    rw [← mul_sum, card_univ, Fintype.card_fin]
    linarith
  intro i
  have h4 := amgm_rigid univ (fun i => 4*x i ^ 2) (by intros; positivity) hu hs i (mem_univ i)
  nlinarith [sq_abs (x i), abs_nonneg (x i)]

lemma product_lt_of_sq_lt (x : Vec n) (h : ∑ i, x i ^ 2 < (n : ℝ)/4) :
    ∏ i, |x i| < (1:ℝ)/2^n := by
  by_contra! hp
  have hrig := closest_rigid x h.le hp
  have hs : ∑ i, x i ^ 2 = (n:ℝ)/4 := by
    have hh : ∀ i, x i ^ 2 = (1/2 : ℝ)^2 := fun i => by rw [← sq_abs (x i), hrig i]
    simp only [hh, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  exact h.ne hs

lemma diagonal_hit (d c : Vec n) (hd : ∀ i, d i ≠ 0) :
    Hit (Matrix.diagonal d) c := by
  refine ⟨fun i => round (c i / d i), ?_⟩
  have h2 : (2:ℝ)^n = (∏ _ : Fin n, (2:ℝ)) := by simp
  rw [Matrix.det_diagonal, Finset.abs_prod, h2, ← prod_div_distrib]
  apply prod_le_prod₀ (fun i _ => abs_nonneg _)
  intro i _
  simp only [Matrix.diagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  rw [show d i * ↑(round (c i / d i)) - c i =
          d i * ((round (c i / d i) : ℝ) - c i / d i) by
       rw [mul_sub, mul_div_cancel₀ _ (hd i)], abs_mul, abs_sub_comm]
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left
    (abs_sub_round (c i / d i)) (abs_nonneg (d i))

end
end Inhomogeneous
