import IU1635Iteration
import IU1636Cardinal
import Mathlib.SetTheory.Cardinal.Continuum

/-! Numerical specialization for §16.3.6. GCH and its two consequences
in this file concern the ground universe. The two powers in the positive
extension occur in the owner's Boolean-valued conclusion. -/
namespace IU.Model1636
open Cardinal

theorem ground_continuum
    (gch : ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (2 : Cardinal) ^ κ = Order.succ κ) :
    Cardinal.continuum.{0} = ℵ_ 1 :=
  two_power_aleph0.symm.trans ((gch ℵ₀ le_rfl).trans succ_aleph0)

theorem ground_lambda_power
    (gch : ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (2 : Cardinal) ^ κ = Order.succ κ) :
    (2 : Cardinal.{0}) ^ (ℵ_ 2) = ℵ_ 3 := by
  rw [gch _ (aleph0_le_aleph 2), succ_aleph]
  have eq : (2 : Ordinal.{0}) + 1 = 3 := by
    change (↑(2 : ℕ) : Ordinal.{0}) + 1 = ↑(3 : ℕ)
    exact (Nat.cast_succ 2).symm
  rw [eq]

theorem locked_hyp
    (gch : ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (2 : Cardinal) ^ κ = Order.succ κ) :
    IU1635.Hyp (ℵ_ 2 : Cardinal.{0}) (ℵ_ 3) (ℵ_ 1) := by
  have hp := ground_lambda_power gch
  refine ⟨gch, isRegular_aleph_one, ?_, (cantor (ℵ_ 2)).trans_eq hp, theta_power hp⟩
  rw [succ_aleph, one_add_one_eq_two]

/-- Conditional input to the square decoder construction. No claim
is made here that the locked-row producer has been supplied. -/
theorem specialize_locked
    (gch : ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (2 : Cardinal) ^ κ = Order.succ κ)
    (producer : ∀ {Λ θ ν : Cardinal.{0}}, IU1635.Hyp Λ θ ν → IU1635.LockedBlock Λ θ ν) :
    IU1635.Positive (ℵ_ 3 : Cardinal.{0}) (ℵ_ 1) ∧
    Cardinal.continuum.{0} = ℵ_ 1 ∧ (2 : Cardinal.{0}) ^ (ℵ_ 2) = ℵ_ 3 :=
  ⟨(producer (locked_hyp gch)).2.2, ground_continuum gch, ground_lambda_power gch⟩

#print axioms ground_continuum
#print axioms ground_lambda_power
#print axioms locked_hyp
#print axioms specialize_locked
end IU.Model1636
