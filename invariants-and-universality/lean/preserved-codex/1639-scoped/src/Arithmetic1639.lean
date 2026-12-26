module
public import SmallCovers
public import Mathlib.SetTheory.Cardinal.Regular

/-! Ground-model powers used in the Cohen step of §16.3.9. -/

@[expose] public section
open Cardinal
universe u
namespace IU1639

/-- Countable sequences in a regular successor have bounded range, so
the predecessor bound from the preparation suffices to count them. -/
theorem successor_power {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) (h : κ ^ ℵ₀ = κ) :
    (Order.succ κ) ^ ℵ₀ = Order.succ κ :=
  le_antisymm
    (IU.Root.successor_power_le_of_predecessor le_rfl hk (h.trans_le (Order.le_succ κ)))
    (self_le_power _ one_le_aleph0)

/-- The bound needed for names for subsets of κ. -/
theorem theta_power {κ θ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) (hθ : 2 ^ κ = θ) :
    θ ^ κ = θ := by
  rw [← hθ, ← power_mul, mul_eq_self hk]

/-- Apply the successor calculation to the continuum in the preparation. -/
theorem ch_power (ch : (2 : Cardinal.{u}) ^ ℵ₀ = ℵ₁) :
    (ℵ_ 2 : Cardinal.{u}) ^ ℵ₀ = ℵ_ 2 := by
  have h := successor_power aleph0_lt_aleph_one.le (theta_power le_rfl ch)
  rw [succ_aleph, one_add_one_eq_two] at h
  exact h

end IU1639
