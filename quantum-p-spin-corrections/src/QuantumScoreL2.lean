module

public import QuantumScoreLimit

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory InformationTheory
open scoped Topology ENNReal InnerProductSpace
namespace FiniteOrderHelper.QuantumScore
open FreeQuantum JumpVariance

noncomputable def target (β Γ : ℝ) (w : Paper3.Loop) : ℝ :=
  (-1/(4*κ β Γ^2))*J w

lemma target_memLp {β Γ : ℝ} (hβ : 0≤β) (hΓ : 0≤Γ) :
    MemLp (target β Γ) 2 (μ β Γ) := (count_L2 hβ hΓ).const_mul _

theorem physical_score_L2 {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ) :
    Tendsto (fun p : ℕ => (scaled_score_memLp hβ hΓ p).toLp
        (fun w => (p:ℝ)*score β Γ p w)) atTop
      (𝓝 ((target_memLp hβ.le hΓ.le).toLp (target β Γ))) := by
  let m := μ β Γ
  let X (p : ℕ) (w : Paper3.Loop) := (p:ℝ)*score β Γ p w
  let Y := target β Γ
  let Z (p : ℕ) := (scaled_score_memLp hβ hΓ p).toLp (X p)
  let ζ := (target_memLp hβ.le hΓ.le).toLp Y
  let A := 1/(kzero β Γ)^2 + 1/(4*κ β Γ^2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hY : Measurable Y := J_meas.const_mul _
  have hX (p : ℕ) : Measurable (X p) := (score_meas β Γ p).const_mul _
  have hJ2 : Integrable (fun w => (J w)^2) m :=
    (memLp_two_iff_integrable_sq J_meas.aestronglyMeasurable).1 (count_L2 hβ.le hΓ.le)
  have hh : Tendsto (fun p : ℕ => ∫ w, (X p w-Y w)^2 ∂m) atTop (𝓝 0) := by
    have hi := tendsto_integral_filter_of_dominated_convergence
      (μ:=m) (F := fun p : ℕ => fun w => (X p w-Y w)^2)
      (f := fun _ => (0:ℝ)) (fun w => A^2*(J w)^2)
      (Eventually.of_forall fun p => (((hX p).sub hY).pow_const 2).aestronglyMeasurable)
      ((eventually_ge_atTop 2).mono fun p hp => (score_scaled_dom hβ hΓ hp).mono fun w H => by
        have hJ : 0≤J w := by unfold J; positivity
        have hy : |Y w| = (1/(4*κ β Γ^2))*J w := by
          unfold Y target
          rw [abs_mul,abs_of_nonneg hJ,show (-1:ℝ)/(4*κ β Γ^2)=-(1/(4*κ β Γ^2)) by ring,
            abs_neg,abs_of_nonneg (by positivity)]
        have hab : |X p w-Y w|≤A*J w := by
          have hv := (abs_sub _ _).trans (add_le_add H hy.le)
          simpa only [A,add_mul,X] using hv
        have h1 := pow_le_pow_left₀ (abs_nonneg _) hab 2
        simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (X p w-Y w)),sq_abs,mul_pow] using h1)
      (hJ2.const_mul _)
      ((score_limit_ae hβ hΓ).mono fun w H => by
        have hrew : -J w/(4*κ β Γ^2)=Y w := by unfold Y target; ring
        rw [hrew] at H
        simpa only [X,sub_self,zero_pow (by decide : (2:ℕ)≠0)] using (H.sub_const (Y w)).pow 2)
    simpa using hi
  have hnorm (p : ℕ) : ‖Z p-ζ‖^2 = ∫ w, (X p w-Y w)^2 ∂m := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (Z p) ζ, (scaled_score_memLp hβ hΓ p).coeFn_toLp,
      (target_memLp hβ.le hΓ.le).coeFn_toLp] with w H HX HY
    change Z p w = X p w at HX
    change ζ w=Y w at HY
    simp only [H,Pi.sub_apply,HX,HY,Real.inner_apply,pow_two,mul_comm]
  have hs : Tendsto (fun p : ℕ => Real.sqrt (∫ w, (X p w-Y w)^2 ∂m)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hh.sqrt
  have hs' : Tendsto (fun p : ℕ => ‖Z p-ζ‖) atTop (𝓝 0) := by
    simpa only [←hnorm,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] using hs
  exact tendsto_iff_norm_sub_tendsto_zero.2 hs'

/-- The log-cumulant increment of the exact source score, with all the
previously open score domination and L² hypotheses discharged. -/
theorem exact_score_cumulant {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ) :
    Tendsto (fun p : ℕ => (p:ℝ)^2 *
       (Real.log (∫ w, Real.exp (score β Γ p w) ∂(μ β Γ)) -
          ∫ w, score β Γ p w ∂(μ β Γ))) atTop
      (𝓝 (variance J (μ β Γ)/(32*κ β Γ^4))) := by
  let C := 1/(kzero β Γ)^2+β^2/2
  have hC : 0≤C := by dsimp [C]; positivity
  have hD (p : ℕ) (hp : 1≤p) : ∀ᵐ w ∂(μ β Γ), |(p:ℝ)*score β Γ p w|≤C*J w := by
    by_cases H : 2≤p
    · filter_upwards [score_scaled_dom hβ hΓ H] with w hw
      have hJ : 0≤J w := by unfold J; positivity
      exact hw.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; exact le_add_of_nonneg_right (by positivity)) hJ)
    · have He : p=1 := by omega
      subst p
      filter_upwards [score_early_bound hβ hΓ 1] with w hw
      have hJ : 0≤J w := by unfold J; positivity
      have hcoeff : β^2/2≤C := by
        dsimp [C]
        have h : 0≤1/(kzero β Γ)^2 := by positivity
        linarith
      simpa only [Nat.cast_one,one_mul] using hw.trans
        (mul_le_mul_of_nonneg_right (by simpa using hcoeff) hJ)
  exact (QuantumLocal.physical_cumulant_from_L2 hβ.le hΓ.le (kappa_pos hβ hΓ)
    hC (score β Γ) (score_meas β Γ) (score_integrable hβ hΓ) hD
    (scaled_score_memLp hβ hΓ) (target_memLp hβ.le hΓ.le) (physical_score_L2 hβ hΓ)).1

end FiniteOrderHelper.QuantumScore
#print axioms FiniteOrderHelper.QuantumScore.physical_score_L2
#print axioms FiniteOrderHelper.QuantumScore.exact_score_cumulant
