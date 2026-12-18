module

public import FrozenFeatureTrace

@[expose] public section

noncomputable section
open MeasureTheory Finset Filter ProbabilityTheory
open scoped Classical

namespace Paper3.FrozenUpper

variable {n p k : ℕ}

theorem finiteFeaturePower_int (R : ℕ) (s t : ℝ) {θ : ℝ} (hθ : 0<θ) (hθ' : θ≤1) :
    Integrable (fun g : Couplings n p => finiteFeatureSum p k R s t g ^ θ) (disorder n p) := by
  let F (g : Couplings n p) : ℝ :=
    ∑ y : Spin n, ∑ xs ∈ capCandidates p k y R s, Real.exp ((θ*t) * tupleEnergy g xs)
  have hpt (g : Couplings n p) : finiteFeatureSum p k R s t g ^ θ ≤ F g := by
    unfold finiteFeatureSum F
    refine (subpower univ _ (fun _ => sum_nonneg (fun _ _ => (Real.exp_pos _).le)) hθ hθ').trans ?_
    apply sum_le_sum
    intro y _
    refine (subpower (capCandidates p k y R s) _ (fun _ => (Real.exp_pos _).le) hθ hθ').trans_eq ?_
    apply sum_congr rfl
    intro xs _
    rw [← Real.exp_mul]
    ring
  have hi (xs : Fin k → Spin n) : Integrable
      (fun g => Real.exp ((θ*t)*tupleEnergy g xs)) (disorder n p) := by
    have he (g : Couplings n p) : (θ*t)*tupleEnergy g xs =
        ∑ j, ((θ*t)*(k:ℝ)⁻¹)*U g (xs j) := by unfold tupleEnergy; rw [← mul_sum]; ring
    simp_rw [he]
    apply Integrable.of_integral_ne_zero
    rw [visitsLaplace]
    positivity
  have hfi : Integrable F (disorder n p) :=
    integrable_finsetSum univ (fun _ _ => integrable_finsetSum _ (fun xs _ => hi xs))
  have hmE (t : ℝ) (xs : Fin k → Spin n) : Measurable (fun g : Couplings n p =>
      Real.exp (t*tupleEnergy g xs)) :=
    (measurable_const.mul ((Finset.measurable_sum univ (fun i _ => ((continuous_apply (xs i)).comp
      continuous_U).measurable)).const_mul _)).exp
  have hmF : Measurable (finiteFeatureSum (n:=n) p k R s t) :=
    Finset.measurable_sum univ (fun _ _ => Finset.measurable_sum _ (fun xs _ => hmE t xs))
  apply hfi.mono'
  · exact ((Real.continuous_rpow_const hθ.le).measurable.comp hmF).aestronglyMeasurable
  · apply Eventually.of_forall
    intro g
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (finiteFeatureSum_nonneg p k R s t g) _)]
    exact hpt g

theorem defective_tail (hn : 0<n) (hk : 0<k)
    {L Γ A s u θ B : ℝ} (hL : 0<L) (hΓ : 0≤Γ) (hA : 0<A) (hs : 0≤s) (hu : 0≤u)
    (hθ : 0<θ) (hθ' : θ≤1) (R : ℕ) (x : ℝ)
    (hB : ∀ y : Spin n, ((hammingBall y R).card : ℝ)^k ≤ B) :
    let z := s+2/Real.sqrt k
    let D := Real.exp (2*L*A/Real.sqrt k+u*R)*(activeMass L Γ u/2)^n
    (disorder n p).real {g | (∀ y, |U g y|≤A) ∧ D*Real.exp x ≤ Cut.piece L Γ g (defective p L R s)} ≤
      (2:ℝ)^n * B * Real.exp ((n:ℝ)*(θ*L)^2*z^2/4-θ*x) := by
  dsimp only
  let z := s+2/Real.sqrt k
  let D := Real.exp (2*L*A/Real.sqrt k+u*R)*(activeMass L Γ u/2)^n
  have ha : 0 < activeMass L Γ u := by
    unfold activeMass
    have hn := Real.one_le_cosh (L*Γ)
    positivity
  have hD : 0<D := by positivity
  have hp (g : Couplings n p) : 0 ≤ finiteFeatureSum p k R z L g ^ θ :=
    Real.rpow_nonneg (finiteFeatureSum_nonneg p k R z L g) _
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hp)
    (finiteFeaturePower_int (n:=n) (p:=p) (k:=k) R z L hθ hθ') (Real.exp (θ*x))
  have hd : (disorder n p).real
      {g | (∀ y, |U g y|≤A) ∧ D*Real.exp x ≤ Cut.piece L Γ g (defective p L R s)} ≤
       (disorder n p).real {g | Real.exp (θ*x) ≤ finiteFeatureSum p k R z L g ^ θ} := by
    apply measureReal_mono
    · intro g hg
      have hg' : (∀ y, |U g y|≤A) ∧ D*Real.exp x ≤ Cut.piece L Γ g (defective p L R s) := hg
      have hq : Real.exp x ≤ finiteFeatureSum p k R z L g :=
        le_of_mul_le_mul_left (hg'.2.trans (defective_trace_sampled hn hk hL hΓ hA hu g hg'.1 R)) hD
      change Real.exp (θ*x) ≤ _
      rw [mul_comm θ x, Real.exp_mul]
      exact Real.rpow_le_rpow (Real.exp_pos _).le hq hθ.le
    · have : IsProbabilityMeasure (disorder n p) := by unfold disorder; infer_instance
      exact measure_ne_top _ _
  have hi : (∫ g, finiteFeatureSum p k R z L g ^ θ ∂disorder n p) ≤
      (2:ℝ)^n * B * Real.exp ((n:ℝ)*(θ*L)^2*z^2/4) :=
    fractional_finite_sum hn (by dsimp [z]; positivity) hθ hθ' hB
  have he := (mul_le_mul_of_nonneg_left hd (Real.exp_pos (θ*x)).le).trans (hmark.trans hi)
  have hf : (disorder n p).real
      {g | (∀ y, |U g y|≤A) ∧ D*Real.exp x ≤ Cut.piece L Γ g (defective p L R s)} ≤
       ((2:ℝ)^n * B * Real.exp ((n:ℝ)*(θ*L)^2*z^2/4))/Real.exp (θ*x) :=
    (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [mul_comm] using he)
  rw [mul_div_assoc,← Real.exp_sub] at hf
  exact hf

end Paper3.FrozenUpper
#print axioms Paper3.FrozenUpper.defective_tail
