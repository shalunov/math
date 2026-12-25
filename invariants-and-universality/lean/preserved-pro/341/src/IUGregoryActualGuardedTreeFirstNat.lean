import Mathlib.Data.Nat.Find

namespace InvariantsUniversality.OpenJoining1042.GuardedTrees
open Set
open scoped Classical

noncomputable def firstNat (P : ℕ → Prop) : ℕ :=
  if h : ∃ i, P i then Nat.find h else 0

theorem firstNat_spec {P : ℕ → Prop} (h : ∃ i, P i) : P (firstNat P) := by
  rw [firstNat, dite_eq_left h]
  exact Nat.find_spec h

theorem firstNat_eq_iff (P : ℕ → Prop) (j : ℕ) :
    firstNat P = j ↔ (P j ∧ ∀ k < j, ¬ P k) ∨ ((∀ k, ¬ P k) ∧ j = 0) := by
  by_cases h : ∃ i, P i
  · rw [firstNat,dite_eq_left h,Nat.find_eq_iff]
    have hn : ¬ ∀ k, ¬ P k := fun hc => (not_exists.mpr hc) h
    simp [hn]
  · have hn : ∀ k, ¬ P k := not_exists.mp h
    rw [firstNat,dite_eq_right h]
    simp [hn,eq_comm]

end InvariantsUniversality.OpenJoining1042.GuardedTrees
