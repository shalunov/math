module
public import SKCloneActualTerminalTest

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Finset Micro
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {I : Type} [Fintype I] {Γ β : ℝ}

/-- The actual terminal loop test meets the vector competitor's
measurability and linear growth requirements. No decoupling of
the test across replicas is assumed. -/
theorem clone_actual_terminal_test_control (hΓ : 0≤Γ) (hβ : 0<β)
    (X : Kern) (T θ : ℝ) {B : (I→History 1)→ℝ} (hB : Measurable B) (hcap : ∀ p,|B p|≤1) :
    Measurable (cloneActualTerminalLog Γ β X T θ B) ∧
    ∃ C,∀ y,|cloneActualTerminalLog Γ β X T θ B y|≤(∑ i,|y i|)+C := by
  have := free_prob hΓ hβ 1
  obtain ⟨C,hC⟩ := (local_tilt_tame β X 1).2
  constructor
  · have hA : Measurable (fun z : (I→ℝ)×(I→History 1)=>cloneActualTerminalScore β X T z.1 z.2) := by
      unfold cloneActualTerminalScore
      apply Finset.measurable_fun_sum
      intro a _
      have hm : Measurable (fun z : (I→ℝ)×(I→History 1)=>(z.1 a,z.2 a)) :=
        ((measurable_pi_apply a).comp measurable_fst).prodMk ((measurable_pi_apply a).comp measurable_snd)
      exact (ScalarCascade.clone_terminal_action_meas (mean_tame β (0:Fin 1)).1
        (local_tilt_tame β X 1).1 (β^2*T)).comp hm
    exact (((hA.add (measurable_const.mul (hB.comp measurable_snd))).exp.stronglyMeasurable.integral_prod_right).measurable).log
  · refine ⟨(Fintype.card I:ℝ)*(C+|β^2*T|/2)+|θ|,fun y=>?_⟩
    unfold cloneActualTerminalLog
    have hb := tame_mul (tame_const θ) (show Tame B from ⟨hB,1,hcap⟩)
    have hA := clone_actual_terminal_score_tame β X T y
    apply log_expo_bound (tame_add hA hb)
    intro p
    refine (abs_add_le ..).trans ?_
    have ht (a : I) : |ScalarCascade.cloneTerminalAction (timeMean β (0:Fin 1))
          (localMark β X) (β^2*T) (y a) (p a)|≤|y a|+(C+|β^2*T|/2) := by
      let z := timeMean β (0:Fin 1) (p a)
      have hz : |z|≤1 := mean_abs β (0:Fin 1) (p a)
      have hz₂ : z^2≤1 := by
        have hh := pow_le_pow_left₀ (abs_nonneg z) hz 2
        rwa [sq_abs,one_pow] at hh
      change |y a*z+localMark β X (p a)-β^2*T*z^2/2|≤_
      rw [sub_eq_add_neg]
      refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) (le_refl _)).trans ?_)
      rw [abs_neg,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num),abs_mul,abs_mul,
        abs_of_nonneg (sq_nonneg z)]
      have e := mul_le_mul_of_nonneg_left hz (abs_nonneg (y a))
      rw [mul_one] at e
      have g := mul_le_mul_of_nonneg_left hz₂ (abs_nonneg (β^2*T))
      rw [mul_one] at g
      linarith only [e,g,hC (p a)]
    have hS : |cloneActualTerminalScore β X T y p|≤
        (∑ i,|y i|)+(Fintype.card I:ℝ)*(C+|β^2*T|/2) := by
      unfold cloneActualTerminalScore
      refine (Finset.abs_sum_le_sum_abs ..).trans ?_
      exact (Finset.sum_le_sum (fun i _=>ht i)).trans_eq (by
        rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ])
    have hθ : |θ * B p|≤|θ| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hcap p)
    linarith only [hS,hθ]

end SK
end
end
#print axioms SK.clone_actual_terminal_test_control
