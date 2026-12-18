module

public import Paper3.Occupation
public import Paper3.Blocks
public import Paper3.Classical
@[expose] public section

noncomputable section
open Filter Topology
namespace Paper3

def free (β Γ : ℝ) := Real.log (Real.cosh (β*Γ))
def kappa (β Γ : ℝ) := Γ * Real.tanh (β*Γ)
def quantum1 (β Γ : ℝ) := β / (4 * kappa β Γ)
def quantum2 (β Γ : ℝ) :=
  β * (Γ^2 - kappa β Γ ^ 2) / (4 * kappa β Γ ^ 3) +
  ((β*Γ) * Real.tanh (β*Γ) + (β*Γ)^2 / Real.cosh (β*Γ)^2) / (32 * kappa β Γ ^ 4)
def frozen1 (β Γ : ℝ) := β * Γ^2 / (2*a)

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

def volumeLimit (β Γ : ℝ) (p : ℕ) :=
  ∃ z : ℝ, Tendsto (fun n : ℕ => pressure n p β Γ) atTop (𝓝 z)
def lower (β Γ : ℝ) (p : ℕ) := liminf (fun n : ℕ => pressure n p β Γ) atTop
def upper (β Γ : ℝ) (p : ℕ) := limsup (fun n : ℕ => pressure n p β Γ) atTop

/-- Full mathematical target, a proposition definition. No proof is claimed. -/
def StrictThermalPressure : Prop :=
  ∀ β Γ : ℝ, 0 < β → 0 < Γ →
  (∀ p : ℕ, 2 ≤ p → BddAbove (Set.range (fun n => pressure n p β Γ)) ∧
                       BddBelow (Set.range (fun n => pressure n p β Γ))) ∧
  (∀ p : ℕ, 2 ≤ p → Even p → volumeLimit β Γ p) ∧
  ((free β Γ > rem β ∨ (free β Γ < rem β ∧ β < 2*a)) →
    ∀ᶠ p in atTop, volumeLimit β Γ p) ∧
  ∀ Φ : ℕ → ℝ, (∀ p, Φ p = lower β Γ p ∨ Φ p = upper β Γ p) →
  (free β Γ > rem β →
    Tendsto (fun p : ℕ => (p:ℝ)^2 * (Φ p - free β Γ - quantum1 β Γ / p))
      atTop (𝓝 (quantum2 β Γ))) ∧
  (free β Γ < rem β → β < 2*a →
    Tendsto (fun p : ℕ => (p:ℝ) * (Φ p - β^2/4)) atTop (𝓝 (Γ^2))) ∧
  (free β Γ < rem β → β > 2*a →
    Tendsto (fun p : ℕ => (p:ℝ) * (Φ p - (β*a-Real.log 2))) atTop (𝓝 (frozen1 β Γ)))
end Paper3
