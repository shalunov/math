module

public import RateState

@[expose] public section

/-! Passing a single pure target projector with probability ≥ 1−t²
implies distance at most 2t in every binary test. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder
noncomputable section
namespace Marginal.Seed
variable {X : Type} [Fintype X] [DecidableEq X]

lemma fail_prob {v : X → ℂ} (h : UnitVec v) {ρ : Op X} (hρ : State ρ) :
    prob (substate (1-pure v) ρ) 1 = 1-prob ρ (pure v) := by
  have c : (1-pure v)ᴴ * (1-pure v) = 1-pure v := by
    rw [conjTranspose_sub,conjTranspose_one,pure_herm,sub_mul,one_mul,mul_sub,mul_one,
      pure_square h,sub_self,sub_zero]
  rw [mass_relation,mul_one,c,← hρ.2]
  simp only [prob,mul_sub,trace_sub,Complex.sub_re]

lemma one_sided {v : X → ℂ} (h : UnitVec v) {ρ : Op X} (hρ : State ρ)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hf : 1-prob ρ (pure v) ≤ t^2)
    (E : Op X) (hE : 0 ≤ E) (hB : E ≤ 1) : prob ρ E - prob (pure v) E ≤ 2*t := by
  obtain ⟨hs,hb⟩ := pure_valid h
  have hn := prob_nonneg (substate_nonneg hρ (pure v+(t-1) • (1:Op X))) hE
  rw [prob_quadratic] at hn
  have hlow : prob (substate (pure v) ρ) E ≤ prob (pure v) E := by
    rw [project_eq h hρ]
    have hmul : ∀ p : ℝ, prob (p • pure v) E = p * prob (pure v) E := by
      intro p;simp [prob,Matrix.smul_mul,trace_smul]
    rw [hmul]
    exact mul_le_of_le_one_left (prob_nonneg hs.1 hE) (prob_bound hρ hb)
  have q := prob_mono (substate_nonneg hρ (1-pure v)) hB
  rw [fail_prob h hρ] at q
  have hq := mul_le_of_le_one_left
    (prob_nonneg (substate_nonneg hρ (1-pure v)) hE) (show 1-t ≤ 1 by linarith)
  have hh := mul_le_mul_of_nonneg_left hlow ht.le
  have hm := mul_le_mul_of_nonneg_left (prob_bound hρ hB) (sq_nonneg t)
  apply le_of_mul_le_mul_left _ ht
  linarith

lemma complement {ρ : Op X} (hρ : State ρ) (E : Op X) : prob ρ (1-E) = 1-prob ρ E := by
  conv_rhs => lhs;rw [← hρ.2]
  simp only [prob,mul_sub,trace_sub,Complex.sub_re]

theorem close_of_infidelity {v : X → ℂ} (h : UnitVec v) {ρ : Op X} (hρ : State ρ)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hf : 1-prob ρ (pure v) ≤ t^2) :
    close ρ (pure v) (2*t) := by
  intro E he hb
  have hu := one_sided h hρ ht ht1 hf
  refine abs_le.mpr ⟨?_,hu E he hb⟩
  have hm := hu (1-E) (sub_nonneg.mpr hb) (sub_le_self _ he)
  rw [complement hρ,complement (pure_valid h).1] at hm
  linarith

lemma infidelity_of_close {v : X → ℂ} (h : UnitVec v) {ρ : Op X} {ε : ℝ}
    (he : close ρ (pure v) ε) : 1-prob ρ (pure v) ≤ ε := by
  obtain ⟨hs,hb⟩ := pure_valid h
  have hv := (abs_le.mp (he _ hs.1 hb)).1
  have heq : prob (pure v) (pure v) = 1 := by rw [prob,pure_square h];exact (p_identity _).symm.trans hs.2
  rw [heq] at hv
  linarith

#print axioms close_of_infidelity
#print axioms infidelity_of_close
end Marginal.Seed
end
