import IU1077FiniteClass
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

variable {p δ : ℕ} (ax : PrimeAxes L p) (odd : Odd p)
    (hh : (metric L).FourPoint δ)
include ax odd hh

/-- A stage with one true infinite-order element and one genuine
prime-order torsion element has infinite nontrivial conjugacy classes. -/
theorem mixed_icc {u v : L.Q} (nu : u ≠ 1) (fu : IsOfFinOrder u)
    (nv : ¬ IsOfFinOrder v) : icc L.Q := by
  intro x nx c
  have inf : ¬ IsOfFinOrder x := by
    intro fx
    obtain ⟨i,hi,m⟩ := trapped_power c v
    exact inf_zpower nv hi (prime_commute ax nx fx
      (show Commute (v^i) x from mem_centralizer_singleton_iff.mp m).symm)
  obtain ⟨i,j,hi,s⟩ := trapped_axis c hh inf u
  have loop (k : ℕ) : ((MulAut.conj u)^k) (x^(i^k)) = x^(j^k) := by
    induction k with
    | zero => rw [pow_zero,pow_zero,pow_zero]; rfl
    | succ k ih =>
      rw [pow_succ',MulAut.mul_apply,pow_succ i,zpow_mul,map_zpow,ih,
        ← zpow_mul,mul_comm (j^k),zpow_mul,map_zpow,s,← zpow_mul,pow_succ' j]
  have t := loop p
  have up : u^p = 1 := by rw [← (ax u nu fu).1,pow_orderOf_eq_one]
  rw [← map_pow,up,map_one] at t
  have ji : i = j := odd.pow_injective (injective_zpow_iff_not_isOfFinOrder.mpr inf t)
  rw [← ji,MulAut.conj_apply] at s
  exact inf_zpower inf hi (prime_commute ax nu fu (mul_inv_eq_iff_eq_mul.mp s))

end
end IU1077.Cap.Filling
