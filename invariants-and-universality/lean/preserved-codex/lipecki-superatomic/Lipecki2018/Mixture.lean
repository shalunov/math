import Lipecki2018.Rows

/-! A single finite positive charge controlling the entire family of partial rows. -/
noncomputable section
open Set MeasureTheory
namespace Lipecki2018
variable {Ω : Type*} {M N : Set (Set Ω)} {μ : Set Ω → ℝ}

theorem control_rows (m : IsSetAlgebra M) (h : Charge M μ)
    (hc : Countable (StonePoint N)) :
    ∃ τ, Charge (joinAlg M N) τ ∧ ∀ u : StonePoint N, AC (joinAlg M N) (row M μ u) τ := by
  obtain ⟨e,he⟩ := Countable.exists_injective_nat (StonePoint N)
  let w (u : StonePoint N) := (1/2 : ℝ) ^ (e u)
  have wp : ∀ u, 0 < w u := fun _ => pow_pos (half_pos one_pos) _
  have ws : Summable w :=
    (summable_geometric_of_lt_one (by linarith : (0:ℝ) ≤ 1/2) (by linarith)).comp_injective he
  let z (A : Set Ω) (u : StonePoint N) := w u * row M μ u A
  have zp : ∀ A u, 0 ≤ z A u := fun A u => mul_nonneg (wp u).le (row_nonneg h u A)
  have zs : ∀ A, Summable (z A) := fun A =>
    Summable.of_nonneg_of_le (zp A) (fun u =>
      mul_le_mul_of_nonneg_left (row_bound m h u A) (wp u).le) (ws.mul_right (μ univ))
  refine ⟨fun A => ∑' u, z A u, ⟨fun A _ => tsum_nonneg (zp A), ?_⟩, ?_⟩
  · intro A B a b d
    rw [← (zs A).tsum_add (zs B)]
    apply tsum_congr
    intro u
    unfold z
    rw [(row_charge m h u).add a b d, mul_add]
  · intro u ε ep
    refine ⟨w u * ε,mul_pos (wp u) ep,?_⟩
    intro A _ ha
    exact lt_of_mul_lt_mul_left (((zs A).le_tsum u (fun i _ => zp A i)).trans_lt ha) (wp u).le

end Lipecki2018
