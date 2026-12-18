module

public import Paper3.Limit
@[expose] public section

noncomputable section
open MeasureTheory Finset
namespace Paper3
variable {n p : ℕ}
def feature (p : ℕ) (L : ℝ) (ω : Paths n) : Couplings n p :=
  fun w => ∑ x, occupation L ω x * coeff x w

def actionCov (p : ℕ) (L : ℝ) (ω τ : Paths n) :=
  ∑ w, feature p L ω w * feature p L τ w
theorem cov_overlap (p : ℕ) (L : ℝ) (ω τ : Paths n) :
    actionCov p L ω τ = (n:ℝ)/2 * ∑ x, ∑ y,
      occupation L ω x * occupation L τ y * overlap x y ^ p := by
  unfold actionCov feature
  conv_rhs => arg 2; rw [sum_comm]
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← mul_assoc,mul_comm ((n:ℝ)/2),mul_assoc,← gram,mul_sum]
  apply sum_congr rfl
  intro w _
  ring

theorem action_linear (g : Couplings n p) (L : ℝ) (ω : Paths n) :
    action L g ω = ∑ w, feature p L ω w * g w := by
  rw [action_visits]
  simp only [feature,U,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem cov_half (p : ℕ) (L : ℝ) (ω : Paths n) :
    (∫ g, Real.exp (action L g ω) ∂disorder n p) = Real.exp (actionCov p L ω ω / 2) := by
  simp_rw [action_linear]
  rw [gaussianLaplace]
  simp [actionCov,sq]

theorem cov_bounds (p : ℕ) {L : ℝ} (hL : 0 ≤ L) (ω : Paths n) :
    0 ≤ actionCov p L ω ω ∧ actionCov p L ω ω / 2 ≤ (n:ℝ)/4 * L^2 := by
  refine ⟨sum_nonneg (fun _ _ => mul_self_nonneg _),?_⟩
  have h := action_laplace_bound hL 1 ω p
  simp only [one_mul,one_pow,mul_one,cov_half,Real.exp_le_exp] at h
  exact h

theorem replica_mgf (p : ℕ) (L s t : ℝ) (ω τ : Paths n) :
    (∫ g, Real.exp (s*action L g ω + t*action L g τ) ∂disorder n p) =
    Real.exp ((s^2*actionCov p L ω ω + 2*s*t*actionCov p L ω τ + t^2*actionCov p L τ τ)/2) := by
  let c := fun w => s*feature p L ω w + t*feature p L τ w
  have h (g : Couplings n p) :
      s*action L g ω + t*action L g τ = ∑ w, c w * g w := by
    simp only [action_linear,c,mul_sum,add_mul,mul_assoc,sum_add_distrib]
  simp_rw [h]
  rw [gaussianLaplace]
  simp only [actionCov,mul_sum,← sum_add_distrib]
  congr 2
  apply sum_congr rfl
  intro w _; unfold c; ring
end Paper3
