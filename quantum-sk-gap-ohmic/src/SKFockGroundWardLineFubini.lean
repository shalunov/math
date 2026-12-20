module

public import SKFockGroundForcePole
public import SKFockCutoffThirdMoment

@[expose] public section

namespace SKFock

open Filter MeasureTheory Set
open scoped InnerProductSpace BigOperators

/-- Direct conversion of the frequency resolvent into the exact unweighted
two-sided line interaction integral, with no model matching assumption. -/
theorem ward_free_mul_line_integral (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hn : ∀ᵐ w ∂ν, 0≤w) {Ω : ℝ} (hΩ : 0<Ω) :
    Integrable (fun t => Transfer.free Ω t * Passive.line ν t) ∧
      (∫ t, Transfer.free Ω t * Passive.line ν t)=
        2*∫ w, (Ω+max w 0)⁻¹ ∂ν := by
  let f (w t : ℝ) := Transfer.free (Ω+max w 0) t
  have hfreq (w : ℝ) : 0<Ω+max w 0 := add_pos_of_pos_of_nonneg hΩ (le_max_right _ _)
  have hF : Integrable (Function.uncurry f) (ν.prod volume) := by
    apply (integrable_prod_iff (by unfold Function.uncurry f Transfer.free; fun_prop)).mpr
    constructor
    · exact Eventually.of_forall (fun w => (Transfer.free_integral _ (hfreq w)).1)
    · have hT : (fun w => ∫ t, ‖Function.uncurry f (w,t)‖) =
          (fun w => 2/(Ω+max w 0)) := by
        funext w
        have hn' (t : ℝ) : ‖f w t‖=f w t :=
          Real.norm_of_nonneg (Real.exp_nonneg _)
        change (∫ t, ‖f w t‖)=_
        simp_rw [hn']
        exact (Transfer.free_integral _ (hfreq w)).2
      rw [hT]
      have hC : Continuous (fun w : ℝ => 2/(Ω+max w 0)) :=
        continuous_const.div (continuous_const.add (continuous_id.max continuous_const))
          (fun w => (hfreq w).ne')
      refine (integrable_const (2/Ω)).mono' hC.measurable.aestronglyMeasurable ?_
      exact Eventually.of_forall (fun w => by
        rw [Real.norm_of_nonneg (div_nonneg (by norm_num) (hfreq w).le)]
        exact div_le_div_of_nonneg_left (by norm_num) hΩ (le_add_of_nonneg_right (le_max_right _ _)))
  have hInside (t : ℝ) : Transfer.free Ω t*Passive.line ν t=∫ w, f w t ∂ν := by
    rw [Passive.line,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hn] with w hw
    unfold f Transfer.free
    rw [max_eq_left hw,←Real.exp_add]
    congr 1
    ring
  constructor
  · exact hF.integral_prod_right.congr (Eventually.of_forall fun t => (hInside t).symm)
  · simp_rw [hInside]
    rw [←integral_integral_swap hF,←integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall (fun w => by
      change (∫ t, Transfer.free (Ω+max w 0) t)=2*(Ω+max w 0)⁻¹
      exact (Transfer.free_integral _ (hfreq w)).2.trans (div_eq_mul_inv ..))

variable {I L : Type*} [Fintype L] [DecidableEq L]

theorem actual_groundMixture_positive_resolvent (Ω : L → ℝ) (hΩ : ∀ j,0<Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (E : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L)=b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i)=E i • b i) (i₀ : I) (hm : ∀ j, E i₀≤E j)
    {q : ℝ} (hq : 0<q) :
    let a := fockEntry Ω hΩ b u none
    (∫ w, (q+max w 0)⁻¹ ∂actualGroundSpinMeasure E i₀ a) =
      (∑' i : GroundLabels E i₀, ∑' j, (a i.1 j)^2/(q+(E j-E i₀)))/groundMultiplicity E i₀ := by
  intro a
  have : Countable I := occupation_hilbert_basis_countable b
  have hS := original_gibbs_summable Ω hΩ Γ g b E (fun i => ⟨u i,hu i,he i⟩) 1 zero_lt_one
  have hS' : Summable (fun i => Real.exp (-E i)) := by simpa only [neg_one_mul] using hS
  have := groundLabels_finite E i₀ hS'
  rw [actualGroundSpinMeasure_apply_test E i₀ a (fun i => (fockEntry_l2 Ω hΩ b u none i).1)
    (fun w => (q+max w 0)⁻¹) q⁻¹
    (fun j => by
      have hw := sub_nonneg.mpr (hm j)
      rw [max_eq_left hw,Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact inv_anti₀ hq (le_add_of_nonneg_right hw))]
  congr 1
  apply tsum_congr
  intro i
  apply tsum_congr
  intro j
  rw [max_eq_left (sub_nonneg.mpr (hm j)),div_eq_mul_inv]

end SKFock

#print axioms SKFock.ward_free_mul_line_integral
#print axioms SKFock.actual_groundMixture_positive_resolvent
