module

public import Paper3.Occupation
public import Paper3.Blocks
public import Paper3.Classical
@[expose] public section

noncomputable section
open Filter Topology
namespace Paper3

theorem normalization (β Γ : ℝ) (hΓ : 0 < Γ) (hβ : 0 < β) :
    let b := β / Real.sqrt 2
    let g := Real.sqrt 2 * Γ
    let c := Real.sqrt 2 * a
    b*g = β*Γ ∧ (b < c ↔ β < 2*a) ∧ (b > c ↔ β > 2*a) ∧
    b / (2*g*Real.tanh (b*g)) = quantum1 β Γ ∧
    g^2/2 = Γ^2 ∧ b*g^2/(2*c) = frozen1 β Γ := by
  have hs : 0 < Real.sqrt 2 := by positivity
  have ha := a_pos
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have he : β / Real.sqrt 2 * (Real.sqrt 2 * Γ) = β * Γ := by field_simp
  have hf : Real.sqrt 2 * a * Real.sqrt 2 = 2*a := by
    rw [mul_right_comm,← sq,h2]
  dsimp only
  rw [he]
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · rw [div_lt_iff₀ hs,hf]
  · change Real.sqrt 2 * a < β / Real.sqrt 2 ↔ _
    rw [lt_div_iff₀ hs,hf]
  · have ht : 0 < Real.tanh (β*Γ) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) (Real.cosh_pos _)
    unfold quantum1 kappa
    field_simp
    nlinarith
  · rw [mul_pow,h2]; ring
  · unfold frozen1
    rw [mul_pow,h2]
    field_simp
    nlinarith

end Paper3
