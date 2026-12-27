import GroupUniversality
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Defs

/-! The elementary abelian groups in a nontrivial group variety. -/

namespace FixedCardinal

open InvariantsUniversality.LeftCompletion
open InvariantsUniversality.ModelHistory

universe u

variable {n : ℕ}

/-- Signed number of occurrences of one variable in a group word. -/
private def exponentAt (i : Fin n) : GroupWord (Fin n) → ℤ
  | .letter j => if j = i then 1 else 0
  | .one => 0
  | .inv w => -exponentAt i w
  | .mul w v => exponentAt i w + exponentAt i v

/-- Test a word in an arbitrary group by assigning one element to one
variable and the identity to all others. -/
private theorem eval_at_one_variable {X : Type u} [Group X]
    (x : X) (i : Fin n) (w : GroupWord (Fin n)) :
    w.eval (fun j => if j = i then x else 1) = x ^ exponentAt i w := by
  induction w with
  | letter j => by_cases hj : j = i <;> simp [GroupWord.eval, exponentAt, hj]
  | one => simp [GroupWord.eval, exponentAt]
  | inv w hw => simp only [GroupWord.eval, exponentAt, hw, zpow_neg]
  | mul w v hw hv => simp only [GroupWord.eval, exponentAt, hw, hv, zpow_add]

/-- In a commutative group the individual variable tests determine evaluation. -/
private theorem eval_as_product {G : Type u} [CommGroup G]
    (a : Fin n → G) (w : GroupWord (Fin n)) :
    w.eval a = ∏ i, a i ^ exponentAt i w := by
  induction w with
  | letter j =>
    rw [Finset.prod_eq_single j]
    · simp [GroupWord.eval, exponentAt]
    · intro i _ hij
      simp [exponentAt, Ne.symm hij]
    · simp
  | one => simp [GroupWord.eval, exponentAt]
  | inv w hw => simp only [GroupWord.eval, exponentAt, hw, zpow_neg, Finset.prod_inv_distrib]
  | mul w v hw hv =>
    simp only [GroupWord.eval, exponentAt, hw, hv, zpow_add, Finset.prod_mul_distrib]

/-- Every nontrivial variety contains all elementary abelian groups at one
fixed prime. If the chosen nonidentity element has infinite order, its
`orderOf` is zero and every prime divides it. -/
theorem variety_prime (T : Set GroupIdentity)
    (hT : ∃ (X : Type u) (_ : Group X), Nontrivial X ∧ SatisfiesGroupIdentities X T) :
    ∃ p : ℕ, Nat.Prime p ∧ ∀ (G : Type u) [Group G],
      (∀ x y : G, x * y = y * x) → (∀ x : G, x ^ p = 1) → SatisfiesGroupIdentities G T := by
  obtain ⟨X, gX, hX, laws⟩ := hT
  obtain ⟨x, hx⟩ := exists_ne (1 : X)
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hx)
  refine ⟨p, hp, ?_⟩
  intro G gG hcomm hexp w hw a
  let _ : CommGroup G := { gG with mul_comm := hcomm }
  rw [eval_as_product, eval_as_product]
  apply Finset.prod_congr rfl
  intro i _
  have h := laws w hw (fun j => if j = i then x else 1)
  rw [eval_at_one_variable, eval_at_one_variable] at h
  apply orderOf_dvd_sub_iff_zpow_eq_zpow.mp
  have hai : orderOf (a i) ∣ p := orderOf_dvd_iff_pow_eq_one.mpr (hexp (a i))
  exact (Int.natCast_dvd_natCast.mpr (hai.trans hpx)).trans
    (orderOf_dvd_sub_iff_zpow_eq_zpow.mpr h)

end FixedCardinal
