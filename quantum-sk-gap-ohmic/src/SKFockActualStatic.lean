module

public import SKFockActualStieltjes
public import SKFockStieltjesStatic
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

namespace SKFock

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal

variable {I : Type*}

theorem axisCross_tends_static (w a b : I → ℝ) (d : ℝ)
    (hd : 0 < d) (hw : ∀ i, 0 ≤ w i) (hgap : ∀ i, 0 < w i → d ≤ w i)
    (h : Summable (fun i => w i * |a i * b i|)) :
    Tendsto (fun n => axisCross w a b (zeroClock n)) atTop (𝓝 (axisCross w a b 0)) := by
  have hsum : Summable (fun i => 2*(w i*|a i*b i|)/d^2) := (h.mul_left 2).div_const _
  have hab (i : I) : Tendsto (fun n => 2*w i*a i*b i / ((w i)^2+zeroClock n))
      atTop (𝓝 (2*w i*a i*b i / ((w i)^2+0))) := by
    by_cases hwz : w i = 0
    · simpa only [hwz, mul_zero, zero_mul, zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · have hh : (w i)^2 + 0 ≠ 0 := by simp [hwz]
      exact tendsto_const_nhds.div (tendsto_const_nhds.add zeroClock_tendsto) hh
  have hb : ∀ᶠ n in atTop, ∀ i, ‖2*w i*a i*b i / ((w i)^2+zeroClock n)‖ ≤ 2*(w i*|a i*b i|)/d^2 := by
    apply Eventually.of_forall
    intro n i
    by_cases hwz : w i = 0
    · simp [hwz]
    · have hp : 0 < w i := lt_of_le_of_ne (hw i) (Ne.symm hwz)
      have h₀ : 0 < zeroClock n := zeroClock_pos n
      have hDen : 0 < (w i)^2+zeroClock n := add_pos_of_nonneg_of_pos (sq_nonneg _) h₀
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hDen, mul_assoc (2*w i),
        abs_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hw i)), mul_assoc]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by linarith [(sq_le_sq₀ hd.le hp.le).2 (hgap i hp)])
  exact tendsto_tsum_of_dominated_convergence hsum hab hb

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- Complete finite-cutoff Stieltjes identity, including the static argument x=0.
The ground-space gap used to pass to zero is the actual finite-mode energy
gap above the whole minimizing subspace, not any infinite-volume gap claim. -/
theorem actual_original_ground_stieltjes_static (Ω : L → ℝ) (hΩ : ∀ j, 0 < Ω j)
    (Γ : ℝ) (g : L → ℝ) (b : HilbertBasis I ℝ (Fock L)) (ell : I → ℝ)
    (u : I → bathDomain Ω) (hu : ∀ i, (u i : Fock L) = b i)
    (he : ∀ i, coupled Ω hΩ Γ g (u i) = ell i • b i) (i₀ : I)
    (hmin : ∀ i, ell i₀ ≤ ell i) :
    ∃ σ : Measure ℝ, IsFiniteMeasure σ ∧ (∀ᵐ t ∂σ, 0 < t) ∧
      ∀ x : ℝ, 0 ≤ x →
        let S := axisCross (fun i => ell i - ell i₀)
          (fun i => fockEntry Ω hΩ b u none i₀ i) (fun i => fockEntry Ω hΩ b u none i₀ i) x
        S / (1 + S * (∑ j, 2 * Ω j * (g j)^2 / ((Ω j)^2+x))) =
          ∫ t, t^2/(t^2+x) ∂σ := by
  classical
  obtain ⟨σ, hσ, hσpos, hrep⟩ :=
    actual_original_finite_ground_stieltjes Ω hΩ Γ g b ell u hu he i₀ hmin
  have := hσ
  let w (i : I) := ell i-ell i₀
  let a (i : I) := fockEntry Ω hΩ b u none i₀ i
  let S (x : ℝ) := axisCross w a a x
  let K (x : ℝ) := ∑ j, 2 * Ω j * (g j)^2 / ((Ω j)^2+x)
  let F (x : ℝ) := S x / (1 + S x * K x)
  have hβ := original_gibbs_summable Ω hΩ Γ g b ell (fun i => ⟨u i, hu i, he i⟩)
    1 (zero_lt_one : (0 : ℝ) < 1)
  have hβ₁ : Summable (fun i => Real.exp (-ell i)) := by simpa using hβ
  obtain ⟨d, hd, hg⟩ := isolated_above_energy_minimum ell hβ₁ i₀ hmin
  have hS : Tendsto (fun n => S (zeroClock n)) atTop (𝓝 (S 0)) :=
    axisCross_tends_static w a a d hd (fun i => sub_nonneg.mpr (hmin i))
      (fun i hp => hg i (sub_pos.mp hp))
      (original_observed_weighted_entry_abs Ω hΩ Γ g b ell u hu he i₀ hmin none none)
  have hK : Tendsto (fun n => K (zeroClock n)) atTop (𝓝 (K 0)) := by
    apply tendsto_finsetSum
    intro j _
    have h₁ : (Ω j)^2 + 0 ≠ 0 := by simp [(hΩ j).ne']
    exact tendsto_const_nhds.div (tendsto_const_nhds.add zeroClock_tendsto) h₁
  have hS0 : 0 ≤ S 0 := by
    apply tsum_nonneg
    intro i
    have hw : 0 ≤ w i := sub_nonneg.mpr (hmin i)
    rw [mul_assoc (2*w i), ← pow_two]
    positivity
  have hK0 : 0 ≤ K 0 := Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hΩ j).le) (sq_nonneg _)) (by positivity)
  have hD : 1 + S 0 * K 0 ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hS0 hK0)).ne'
  have hF : Tendsto (fun n => F (zeroClock n)) atTop (𝓝 (F 0)) :=
    hS.div (tendsto_const_nhds.add (hS.mul hK)) hD
  exact ⟨σ, hσ, hσpos, extend_stieltjes_at_zero σ hσpos F hrep hF⟩

end SKFock

#print axioms SKFock.axisCross_tends_static
#print axioms SKFock.actual_original_ground_stieltjes_static
