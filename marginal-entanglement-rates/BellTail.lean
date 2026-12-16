module

public import BellCode
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Basic.Real.Basic

@[expose] public section


/-! A uniform tail estimate for independent noisy pairs, including
unheralded failures; no Bell-label probability need be known to a party. -/
open Finset
noncomputable section
namespace Marginal.Hash
abbrev Label := B × B
variable {I : Type} [Fintype I] [DecidableEq I]
def count (a : I → Label) := ∑ i, if a i = 0 then (0:ℕ) else 1
def weight (p : Label → ℝ) (a : I → Label) := ∏ i, p (a i)
def gain (z : Label) : ℝ := if z = 0 then 1 else 2

lemma count_proj (f : Label → B) (h : f 0 = 0) (a : I → Label) :
    wt (f ∘ a) ≤ count a := by
  refine sum_le_sum fun i _ => ?_
  by_cases e : a i=0 <;> simp [e,h]
  split <;> decide

lemma bump {p : Label → ℝ} (ht : ∑ z, p z = 1) :
    (∑ z, p z * gain z) = 2-p 0 := by
  have h (z : Label) : p z * gain z = p z * 2 - (if z=0 then p 0 else 0) := by
    by_cases e : z=0 <;> simp [gain,e] <;> ring
  simp_rw [h]
  rw [sum_sub_distrib,← Finset.sum_mul,ht]
  simp

lemma mass (I : Type) [Fintype I] [DecidableEq I] {p : Label → ℝ} (ht : ∑ z, p z = 1) :
    ∑ a : I → Label, weight p a = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (κ:=fun _ : I => Label) (fun _ z => p z)]
  simp [ht]

lemma exponential (I : Type) [Fintype I] [DecidableEq I] {p : Label → ℝ}
    (ht : ∑ z, p z = 1) :
    (∑ a : I → Label, weight p a * 2 ^ count a) = (2-p 0) ^ Fintype.card I := by
  have e (a : I → Label) : weight p a * 2 ^ count a = ∏ i, p (a i)*gain (a i) := by
    unfold weight count
    rw [← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
    apply prod_congr rfl;intro i _
    by_cases h : a i = 0 <;> simp [gain,h]
  simp_rw [e]
  rw [← Fintype.prod_sum (κ:=fun _ : I => Label) (fun _ z => p z*gain z)]
  simp [bump ht]

theorem tail (I : Type) [Fintype I] [DecidableEq I] {k : ℕ} (hi : Fintype.card I=96*k)
    {p : Label → ℝ} (hp : ∀ z, 0 ≤ p z) (ht : ∑ z, p z = 1) (hq : 999/1000 ≤ p 0) :
    (∑ a : I → Label, if count a ≤ k then 0 else weight p a) ≤ (3/4:ℝ)^k := by
  have h0 : p 0 ≤ 1 := (single_le_sum (f:=p) (fun a _ => hp a) (mem_univ _)).trans_eq ht
  apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^k by positivity)
  calc
    _ ≤ ∑ a : I → Label, weight p a * 2 ^ count a := by
      rw [Finset.sum_mul]
      apply sum_le_sum; intro a _
      have ha : 0 ≤ weight p a := prod_nonneg fun i _ => hp _
      split
      · rw [zero_mul];positivity
      · next h =>
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (le_of_not_ge h)) ha
    _ = ((2-p 0)^96)^k := by rw [exponential _ ht,hi,pow_mul]
    _ ≤ ((1001/1000:ℝ)^96)^k := by
      have hz : 0 ≤ 2-p 0 := by linarith
      exact pow_le_pow_left₀ (pow_nonneg hz _) (pow_le_pow_left₀ hz (by linarith) _) _
    _ ≤ ((3/4:ℝ)*2)^k := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ = _ := by rw [mul_pow]

#print axioms tail
end Marginal.Hash
end
