import Solution.Normal

/-! ## Dimensions of the normalized feasibility problem -/
open Finset
namespace Cube.Fit.Norm
variable {I : Type} [Fintype I]

theorem dim_bound (V : Type) [Fintype V] (t : I → ℚ) :
    Fintype.card (X V t) ≤ 2*Fintype.card I*Fintype.card V+(Fintype.card I)^3 := by
  have hs : Fintype.card (S t) ≤ Fintype.card I := by
    unfold S
    rw [Fintype.card_coe]
    exact (card_image_le (s := univ) (f := t)).trans (card_univ.le)
  unfold X
  simp only [Fintype.card_sum, Fintype.card_prod]
  have h₁ := Nat.mul_le_mul_right (Fintype.card V) hs
  have h₂ := Nat.mul_le_mul_right (Fintype.card I * Fintype.card I) hs
  linarith only [h₁,h₂]

private lemma flat_bound {U W : Type} (xs : List U) (f : U → List W) (m : ℕ)
    (h : ∀ i, (f i).length ≤ m) : (xs.flatMap f).length ≤ xs.length*m := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (h i)

variable {V : Type} [Fintype V] [DecidableEq V]

theorem rows_bound [DecidableEq I] (vs : List V) (js : List I) (A : I → Finset V)
    (v t q : I → ℚ) :
    (facets vs js A v t q).length ≤ 1 + js.length*(2+vs.length+js.length) +
      js.length^3 * vs.length := by
  rw [facets,List.length_cons,List.length_append]
  rw [show 1 + js.length*(2+vs.length+js.length) + js.length^3 * vs.length =
      js.length*(2+vs.length+js.length) +
        js.length*(js.length*(js.length*vs.length)) + 1 by ring]
  apply Nat.succ_le_succ
  apply Nat.add_le_add
  · apply flat_bound
    intro j
    simp only [List.length_cons,List.length_append,List.length_map]
    omega
  · apply flat_bound
    intro j
    apply flat_bound
    intro b
    apply flat_bound
    intro c
    rw [List.length_map]
    exact List.length_filter_le _ _

end Cube.Fit.Norm

