module

public import QuantumScoreGibbs
public import QuantumScaledRemainder
public import QuantumTiltAdmissible

@[expose] public section

open MeasureTheory Filter InformationTheory ProbabilityTheory
open scoped ENNReal Topology
namespace FiniteOrderHelper.QuantumScore
open JumpVariance FreeQuantum Paper3.Lap Paper3.Cut

noncomputable def approxLoss (p : ℕ) : ℝ := 1/((p:ℝ)+1)^3

theorem approxLoss_pos (p : ℕ) : 0<approxLoss p := by unfold approxLoss; positivity

theorem scaled_approxLoss_bound (p : ℕ) : (p:ℝ)^2*approxLoss p ≤ 1/((p:ℝ)+1) := by
  have hp := Nat.cast_nonneg (α:=ℝ) p
  have hq := pow_le_pow_left₀ hp (show (p:ℝ)≤(p:ℝ)+1 by linarith) 2
  calc
    _ ≤ ((p:ℝ)+1)^2*approxLoss p := mul_le_mul_of_nonneg_right hq (approxLoss_pos p).le
    _ = _ := by unfold approxLoss; field_simp <;> ring

theorem approxLoss_tendsto : Tendsto approxLoss atTop (𝓝 0) := by
  change Tendsto (fun p : ℕ => 1/((p:ℝ)+1)^3) atTop (𝓝 0)
  simpa only [one_div, inv_pow, zero_pow (by decide : (3:ℕ) ≠ 0)] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 3

theorem scaled_approxLoss : Tendsto (fun p : ℕ => (p:ℝ)^2*approxLoss p) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    (Eventually.of_forall fun p => mul_nonneg (sq_nonneg _) (approxLoss_pos p).le)
    (Eventually.of_forall scaled_approxLoss_bound)

theorem exact_near_entropy_rate {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ)
    {b : ℕ → ℝ} (hb : Shrinks b) {H : ℕ → Paper3.Loop → ℝ}
    (hH : ∀ p, Density (μ β Γ) (H p) ∧ Fits (μ β Γ) (changeLaw (μ β Γ) (H p)) (b p) ∧
      best (μ β Γ) p β (b p) ≤ energyP p β (changeLaw (μ β Γ) (H p)) -
        entropy (μ β Γ) (H p) + approxLoss p) :
    ∃ K : ℝ, 0≤K ∧ ∀ᶠ p in atTop, (klDiv (changeLaw (μ β Γ) (H p)) (μ β Γ)).toReal≤K/(p:ℝ)^2 := by
  let m := μ β Γ
  let ν (p : ℕ) := changeLaw m (H p)
  let C := 16*variationConstant β Γ/(kzero β Γ)^2
  letI := free_prob hβ.le hΓ.le
  have hm := mu_eq_unitLaw hβ.le hΓ.le
  have hm' : Tendsto (fun p => entropy m (H p)) atTop (𝓝 0) := by
    change Tendsto (fun p => entropy (μ β Γ) (H p)) atTop (𝓝 0)
    rw [hm]
    apply near_entropy hβ hΓ hb approxLoss_tendsto
    simpa only [←hm] using (Eventually.of_forall hH)
  have hKL : Tendsto (fun p => (klDiv (ν p) m).toReal) atTop (𝓝 0) :=
    hm'.congr fun p => (density_kl (hH p).1).2.symm
  have hA : Tendsto (fun p => C*Real.sqrt ((klDiv (ν p) m).toReal)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero] using hKL.sqrt.const_mul C
  refine ⟨2*(C^2+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 2,hKL.eventually_lt_const (by norm_num : (0:ℝ)<1),
    hA.eventually_lt_const (by norm_num : (0:ℝ)<1/4)] with p hp hD hsmall
  haveI := (hH p).1.prob
  have hfin := (density_kl (hH p).1).1
  have he : approxLoss p ≤ 1/(p:ℝ)^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos (by exact_mod_cast (show 0<p by omega)))).2
    rw [mul_comm]
    exact (scaled_approxLoss_bound p).trans (by
      apply div_le_one_of_le₀ <;> linarith [Nat.cast_nonneg (α:=ℝ) p])
  have hnear := (free_le_best (m:=m) p β (hb.2.2 p).1).trans (hH p).2.2
  rw [←action_eq_energy,←(density_kl (hH p).1).2] at hnear
  exact physical_nearmaximizer_entropy hβ hΓ (ν p) hfin hD.le p hp zero_le_one he hnear hsmall.le

noncomputable def gain (β Γ : ℝ) (p : ℕ) : ℝ :=
  Real.log (∫ w, Real.exp (score β Γ p w) ∂(μ β Γ)) -
    ∫ w, score β Γ p w ∂(μ β Γ)

theorem density_linear_le_gain {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ)
    (p : ℕ) {h : Paper3.Loop → ℝ} (a : Density (μ β Γ) h) :
    linearScore β Γ p (changeLaw (μ β Γ) h) -
      (klDiv (changeLaw (μ β Γ) h) (μ β Γ)).toReal ≤ gain β Γ p := by
  let m := μ β Γ
  let ν := changeLaw m h
  letI := free_prob hβ.le hΓ.le
  letI := a.prob
  have ha : ν ≪ m := withDensity_absolutelyContinuous _ _
  have hab := (klDiv_ne_top_iff).mp (density_kl a).1
  have he := exp_score_integrable_any hβ hΓ p m
  have H := QuantumLocal.gibbs_upper ha hab.2 (score_integrable_any hβ hΓ p ν) he
    (integral_exp_pos he)
  unfold linearScore gain
  linarith only [H]

theorem tilt_linear_eq_gain {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ)
    (p : ℕ) {h : Paper3.Loop → ℝ} (a : Density (μ β Γ) h)
    (heq : changeLaw (μ β Γ) h = (μ β Γ).tilted (centeredScore β Γ p)) :
    linearScore β Γ p (changeLaw (μ β Γ) h) -
      (klDiv (changeLaw (μ β Γ) h) (μ β Γ)).toReal = gain β Γ p := by
  let m := μ β Γ
  letI := free_prob hβ.le hΓ.le
  letI := a.prob
  change changeLaw (μ β Γ) h = (μ β Γ).tilted
    (fun w => score β Γ p w - ∫ u, score β Γ p u ∂(μ β Γ)) at heq
  rw [tilt_sub_const] at heq
  have hi := score_integrable_any hβ hΓ p (changeLaw m h)
  rw [heq] at hi
  have H := (QuantumLocal.gibbs_tilt_attains (exp_score_integrable_any hβ hΓ p m) hi).2
  unfold linearScore gain
  rw [heq]
  linarith only [H]

/-- Exact §5 optimizer sandwich on the original unmodified shrinking ball
from Pass5, using its vanishing-entropy theorem and an admissible true tilt. -/
theorem original_variational_increment {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ)
    {b : ℕ → ℝ} (hb : Shrinks b) :
    Tendsto (fun p : ℕ => (p:ℝ)^2*(best (μ β Γ) p β (b p)-lawAction β p (μ β Γ)))
      atTop (𝓝 (variance J (μ β Γ)/(32*κ β Γ^4))) := by
  let m := μ β Γ
  letI := free_prob hβ.le hΓ.le
  obtain ⟨H,hH⟩ := approximate_best (m:=m) (β:=β) (fun p => (hb.2.2 p).1) approxLoss approxLoss_pos
  obtain ⟨K,hK,hEK⟩ := exact_near_entropy_rate hβ hΓ hb hH
  obtain ⟨T,Kt,hKt,hT⟩ := exact_tilt_fits hβ hΓ hb
  let ν (p : ℕ) := changeLaw m (H p)
  let τ (p : ℕ) := changeLaw m (T p)
  have hRK := scaled_action_error hβ hΓ ν K hK (hEK.mono fun p hp =>
    ⟨(hH p).1.prob,(density_kl (hH p).1).1,hp⟩)
  have hRt := scaled_action_error hβ hΓ τ Kt hKt (hT.mono fun p hp =>
    ⟨hp.1.prob,(density_kl hp.1).1,(density_kl hp.1).2.trans_le hp.2.2.2⟩)
  have hG : Tendsto (fun p : ℕ => (p:ℝ)^2*gain β Γ p) atTop
      (𝓝 (variance J m/(32*κ β Γ^4))) := exact_score_cumulant hβ hΓ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [add_zero] using hG.add hRt)
    (by simpa only [add_zero] using (hG.add hRK).add scaled_approxLoss)
  · filter_upwards [hT] with p hp
    have hf := trial_le_best p β (b p) hp.1 hp.2.1
    have hg := tilt_linear_eq_gain hβ hΓ p hp.1 hp.2.2.1
    have hF := mul_le_mul_of_nonneg_left hf (sq_nonneg (p:ℝ))
    have hG := congrArg (fun x : ℝ => (p:ℝ)^2*x) hg
    change _ ≤ (p:ℝ)^2*(best m p β (b p)-lawAction β p m)
    dsimp [actionError] at *
    nlinarith only [hF,hG]
  · filter_upwards [] with p
    have hf := (hH p).2.2
    rw [←action_eq_energy,←(density_kl (hH p).1).2] at hf
    have hg := density_linear_le_gain hβ hΓ p (hH p).1
    have hF := mul_le_mul_of_nonneg_left hf (sq_nonneg (p:ℝ))
    have hG := mul_le_mul_of_nonneg_left hg (sq_nonneg (p:ℝ))
    change (p:ℝ)^2*(best m p β (b p)-lawAction β p m) ≤ _
    dsimp [actionError] at *
    nlinarith only [hF,hG]

end FiniteOrderHelper.QuantumScore
#print axioms FiniteOrderHelper.QuantumScore.exact_near_entropy_rate
#print axioms FiniteOrderHelper.QuantumScore.original_variational_increment
