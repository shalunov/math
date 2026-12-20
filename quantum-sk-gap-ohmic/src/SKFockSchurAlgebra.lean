module

public import Mathlib.Tactic

@[expose] public section

namespace SKFock

open scoped BigOperators

variable {L 𝕜 : Type*} [Fintype L] [Field 𝕜]

def bathLoading (A c : L → 𝕜) : 𝕜 := ∑ j, c j ^ 2 / A j

def coupledSpin (M : Option L → Option L → 𝕜) : 𝕜 := M none none

def bathDenominator (A c : L → 𝕜) (M : Option L → Option L → 𝕜) : 𝕜 :=
  1 + coupledSpin M * bathLoading A c

def properResponse (A c : L → 𝕜) (M : Option L → Option L → 𝕜) : 𝕜 :=
  coupledSpin M / bathDenominator A c M

omit [Fintype L] in
theorem row_spin_entry (A c : L → 𝕜) (M : Option L → Option L → 𝕜)
    (hA : ∀ j, A j ≠ 0)
    (h : ∀ j, A j * M (some j) none = c j * M none none) (j : L) :
    M (some j) none = c j / A j * coupledSpin M := by
  apply (mul_left_cancel₀ (hA j) : A j * _ = A j * _ → _)
  rw [h, coupledSpin]
  field_simp [hA j]

theorem contracted_spin_row (A c : L → 𝕜) (M : Option L → Option L → 𝕜)
    (hA : ∀ j, A j ≠ 0) (hs : ∀ r s, M r s = M s r)
    (h : ∀ j, A j * M (some j) none = c j * M none none) :
    (∑ j, c j * M none (some j)) = coupledSpin M * bathLoading A c := by
  rw [bathLoading, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hs none (some j), row_spin_entry A c M hA h]
  ring

variable [DecidableEq L]

theorem contracted_bath_row (A c : L → 𝕜) (M : Option L → Option L → 𝕜)
    (hA : ∀ j, A j ≠ 0) (hs : ∀ r s, M r s = M s r)
    (h : ∀ j r, A j * M (some j) r = c j * M none r + (if r = some j then 1 else 0))
    (j : L) :
    (∑ k, c k * M (some j) (some k)) = c j / A j * bathDenominator A c M := by
  classical
  apply (mul_left_cancel₀ (hA j) : A j * _ = A j * _ → _)
  have hspin : ∀ j, A j * M (some j) none = c j * M none none := by
    intro j
    simpa using h j none
  have ht : A j * (∑ k, c k * M (some j) (some k)) =
      c j * (∑ k, c k * M none (some k)) + c j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← show (∑ k : L, if k = j then c k else 0) = c j by
      simp [eq_comm], ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_left_comm (A j), h]
    by_cases hj : k = j <;> simp [hj, mul_add, mul_left_comm]
  rw [ht, contracted_spin_row A c M hA hs hspin, bathDenominator]
  field_simp [hA j]
  ring

theorem axis_schur_row_cancel (A c : L → 𝕜) (M : Option L → Option L → 𝕜)
    (hA : ∀ j, A j ≠ 0) (hs : ∀ r s, M r s = M s r)
    (h : ∀ j r, A j * M (some j) r = c j * M none r + (if r = some j then 1 else 0))
    (hD : bathDenominator A c M ≠ 0) (j : L) :
    M (some j) none + (-(properResponse A c M)) *
      (∑ k, c k * M (some j) (some k)) = 0 := by
  have hspin : ∀ j, A j * M (some j) none = c j * M none none := by
    intro j
    simpa using h j none
  rw [row_spin_entry A c M hA hspin, contracted_bath_row A c M hA hs h, properResponse]
  field_simp [hA j, hD]
  ring

omit [DecidableEq L] in
theorem axis_schur_spin_output (A c : L → 𝕜) (M : Option L → Option L → 𝕜)
    (hA : ∀ j, A j ≠ 0) (hs : ∀ r s, M r s = M s r)
    (h : ∀ j, A j * M (some j) none = c j * M none none)
    (hD : bathDenominator A c M ≠ 0) :
    M none none + (-(properResponse A c M)) * (∑ k, c k * M none (some k)) =
      properResponse A c M := by
  rw [contracted_spin_row A c M hA hs h, properResponse]
  have hD' := hD
  unfold bathDenominator at hD' ⊢
  unfold coupledSpin at hD' ⊢
  field_simp
  ring

end SKFock

#print axioms SKFock.contracted_bath_row
#print axioms SKFock.axis_schur_row_cancel
#print axioms SKFock.axis_schur_spin_output
