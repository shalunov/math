module

public import BellHash
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-! A convenient (deliberately low-rate) Hamming ball estimate without
asymptotic typicality: at length 96k the list of patterns of weight ≤ k
has square-cardinality strictly below 2^(32k). -/
open Finset
noncomputable section
namespace Marginal.Hash
variable {I : Type} [Fintype I] [DecidableEq I]

def wt (x : Word I) := ∑ i, if x i = 0 then (0:ℕ) else 1
def ball (I : Type) [Fintype I] [DecidableEq I] (k : ℕ) := univ.filter fun x : Word I => wt x ≤ k
def weighted (x : Word I) := ∏ i, if x i = 0 then (16:ℕ) else 1

lemma two_values : (univ : Finset B) = {0,1} := by decide

lemma weighted_full (x : Word I) : 16^(wt x) * weighted x = 16 ^ Fintype.card I := by
  unfold wt weighted
  rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  calc
    _ = ∏ _i : I, (16:ℕ) := by
      apply prod_congr rfl;intro i _
      by_cases h : x i=0 <;> simp [h]
    _ = _ := by simp

lemma weight_sum (I : Type) [Fintype I] [DecidableEq I] :
    ∑ x : Word I, weighted x = 17 ^ Fintype.card I := by
  have h := Fintype.prod_sum (κ:=fun _ : I => B)
    (fun _i (b:B) => if b=0 then (16:ℕ) else 1)
  unfold weighted Word
  rw [← h,two_values]
  norm_num

lemma weight_bound (I : Type) [Fintype I] [DecidableEq I] (k : ℕ) :
    (ball I k).card * 16 ^ Fintype.card I ≤ 16^k * 17^Fintype.card I := by
  calc
    _ = ∑ _x ∈ ball I k, 16 ^ Fintype.card I := by simp
    _ ≤ ∑ x ∈ ball I k, 16^k * weighted x := by
      refine sum_le_sum fun x hx => ?_
      rw [← weighted_full x]
      have wx : wt x ≤ k := by simpa [ball] using hx
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) wx)
    _ ≤ ∑ x : Word I, 16^k * weighted x :=
      sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [← mul_sum,weight_sum]

lemma ball_bound (I : Type) [Fintype I] [DecidableEq I] {k : ℕ}
    (hk : 0 < k) (hi : Fintype.card I = 96*k) :
    (ball I k).card^2 < 2^(32*k) := by
  have h := weight_bound I k
  rw [hi,pow_mul,pow_mul,← mul_pow] at h
  suffices z : (ball I k).card^2 * ((16^96)^k)^2 < 2^(32*k) * ((16^96)^k)^2 by
    exact Nat.lt_of_mul_lt_mul_right z
  rw [← mul_pow]
  refine (Nat.pow_le_pow_left h 2).trans_lt ?_
  have hnum : (16 * 17^96)^2 < 2^32 * (16^96)^2 := by norm_num
  rw [← pow_mul,Nat.mul_comm k 2,pow_mul,pow_mul 2 32,← pow_mul (16^96),
    Nat.mul_comm k 2,pow_mul,← mul_pow]
  exact Nat.pow_lt_pow_left hnum hk.ne'

#print axioms ball_bound
end Marginal.Hash
end
