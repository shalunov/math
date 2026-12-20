module
public import SKOriginalPinModulus

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical
namespace SK
variable {n : ℕ}

/-- Tunable original Gibbs jump-window tail. Its exponential
    parameter can be chosen before the physical window is shrunk,
    and the estimate is independent of the actual diagonal disorder. -/
theorem original_pin_window_tail (d : Cube n→ℝ) {Γ β ell u B : ℝ} {I : Set ℝ}
    (hΓ : 0≤Γ) (hβ : 0<β) (hI : PhysicalArc β I ell) (hu : 0≤u) :
    (gibbsLoops d Γ β).real {p | B<(Jumps I p:ℝ)} ≤
      Real.exp (1-u*B + n*Γ*ell*(Real.exp (u+1)-1)) := by
  let μ := gibbsLoops d Γ β
  let E : Set (History n) := {p | B < (Jumps I p:ℝ)}
  have : IsProbabilityMeasure μ := gibbs_probability d hΓ hβ.le
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const ((measurable_of_countable (fun k : ℕ=>(k:ℝ))).comp (jumps_meas hI.1))
  have hi := (interval_mgf d hΓ hI u).1
  have h0 := exp_tail d hΓ hβ hI hu (-1)
  have hs : {p : History n | (-1:ℝ)<(Jumps I p:ℝ)}=univ :=
    eq_univ_of_forall fun p=>(show (-1:ℝ)<(Jumps I p:ℝ) from neg_one_lt_zero.trans_le (Nat.cast_nonneg _))
  rw [hs, setIntegral_univ, neg_neg] at h0
  have hcmp : (∫ _ in E, Real.exp (u*B) ∂μ) ≤
      ∫ p in E, Real.exp (u*(Jumps I p:ℝ)) ∂μ := by
    apply integral_mono_ae (integrable_const _) hi.integrableOn
    apply ae_restrict_of_forall_mem hE
    intro p hp
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (show B<(Jumps I p:ℝ) from hp).le hu)
  rw [setIntegral_const,smul_eq_mul] at hcmp
  have hx := hcmp.trans ((setIntegral_le_integral hi (Eventually.of_forall fun p=>(Real.exp_pos _).le)).trans h0)
  apply (le_div_iff₀ (Real.exp_pos (u*B))).2 at hx
  rw [← Real.exp_add,← Real.exp_sub] at hx
  exact hx.trans_eq (by congr 1; ring)

/-- Density distortion exp(n C) under an actual marked law does
    not invalidate short-window concentration: choose u large
    enough first, and then shrink the time aperture. -/
theorem original_pin_window_tail_under_domination (d : Cube n→ℝ) {Γ β ell u B C : ℝ} {I : Set ℝ}
    (hΓ : 0≤Γ) (hβ : 0<β) (hI : PhysicalArc β I ell) (hu : 0≤u)
    {ν : Measure (History n)}
    (hν : ν ≤ ENNReal.ofReal (Real.exp (n*C)) • gibbsLoops d Γ β) :
    ν.real {p | B<(Jumps I p:ℝ)} ≤
      Real.exp (1-u*B + n*(C+Γ*ell*(Real.exp (u+1)-1))) := by
  have : IsProbabilityMeasure (gibbsLoops d Γ β) := gibbs_probability d hΓ hβ.le
  have h := ENNReal.toReal_mono (by rw [Measure.smul_apply,smul_eq_mul]; finiteness)
    (hν {p | B<(Jumps I p:ℝ)})
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
  apply h.trans
  refine (mul_le_mul_of_nonneg_left (original_pin_window_tail d hΓ hβ hI hu) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end SK
end
end
#print axioms SK.original_pin_window_tail
#print axioms SK.original_pin_window_tail_under_domination
