import ExactTransfer1631

/-! §17.9.4. Internal bijections between the checked ordinal q and
the entire power set of the checked ordinal κ. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Power
open Cardinal IU1631 EastonBV EastonBV.Name
universe u

structure Enumeration (B : Type u) [CompleteBooleanAlgebra B] (κ q : Cardinal.{u}) where
  val : Color q → Name B
  typed : ∀ j, sub (val j) (check (ordPreset κ.ord)) = ⊤
  distinct : ∀ j k, j ≠ k → beq (val j) (val k) = ⊥
  covers : ∀ x, sub x (check (ordPreset κ.ord)) ≤ ⨆ j, beq x (val j)

end IU1794.Power
end
