module

public import QuantumCumulantEnvelope
public import CountVariance
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open MeasureTheory Filter Set InformationTheory ProbabilityTheory
open scoped Topology ENNReal
namespace FiniteOrderHelper.QuantumLocal
open JumpVariance

/-- All real exponential tilts of the original normalized jump count have
integrable density, by the already verified exact count MGF. -/
lemma count_exp_integrable {β Γ : ℝ} (hβ : 0≤β) (hΓ : 0≤Γ) (v : ℝ) :
    Integrable (fun w => Real.exp (v*J w)) (μ β Γ) := by
  letI := free_prob hβ hΓ
  apply mgf_pos_iff.mp
  rw [count_mgf hβ hΓ]
  exact div_pos (Real.cosh_pos _) (Real.cosh_pos _)

lemma count_integrable {β Γ : ℝ} (hβ : 0≤β) (hΓ : 0≤Γ) :
    Integrable J (μ β Γ) := by
  have h : integrableExpSet J (μ β Γ) = univ :=
    eq_univ_of_forall (count_exp_integrable hβ hΓ)
  exact integrable_of_mem_interior_integrableExpSet (by simp [h])

/-- FiniteOrder §5 lines 435–452, assuming the physical score's own L²
convergence and jump domination. The normalized source law and jump
variance are those of the checked original Pass4 loop representation. -/
theorem physical_cumulant_from_L2 {β Γ κ C : ℝ} (hβ : 0≤β) (hΓ : 0≤Γ)
    (hκ : 0<κ) (hC : 0≤C) (G : ℕ → Paper3.Loop → ℝ)
    (hGm : ∀ p, Measurable (G p)) (hGi : ∀ p, Integrable (G p) (μ β Γ))
    (hdom : ∀ p : ℕ, 1≤p → ∀ᵐ w ∂(μ β Γ), |(p:ℝ)*G p w| ≤ C*J w)
    (hX : ∀ p : ℕ, MemLp (fun w => (p:ℝ)*G p w) 2 (μ β Γ))
    (hY : MemLp (fun w => (-1/(4*κ^2))*J w) 2 (μ β Γ))
    (hlim : Tendsto (fun p : ℕ => (hX p).toLp (fun w => (p:ℝ)*G p w)) atTop
      (𝓝 (hY.toLp (fun w => (-1/(4*κ^2))*J w)))) :
    Tendsto (fun p : ℕ => (p:ℝ)^2 *
      (Real.log (∫ w, Real.exp (G p w) ∂(μ β Γ)) - ∫ w, G p w ∂(μ β Γ)))
        atTop (𝓝 (variance J (μ β Γ)/(32*κ^4))) ∧
      ∀ᶠ p : ℕ in atTop,
        klDiv ((μ β Γ).tilted (fun w => G p w - ∫ u, G p u ∂(μ β Γ))) (μ β Γ) ≠ ⊤ ∧
        (klDiv ((μ β Γ).tilted (fun w => G p w - ∫ u, G p u ∂(μ β Γ))) (μ β Γ)).toReal ≤
        (∫ w, (C*(J w+∫ u, J u ∂(μ β Γ)))^2 * Real.exp (C*(J w+∫ u, J u ∂(μ β Γ)))
          ∂(μ β Γ))/(p:ℝ)^2 := by
  let m := μ β Γ
  letI := free_prob hβ hΓ
  let EJ := ∫ w, J w ∂m
  let B := fun w => C*(J w+EJ)
  let g := fun p w => G p w - ∫ u, G p u ∂m
  let Y := fun w => (-1/(4*κ^2))*J w
  have hJn (w : Paper3.Loop) : 0 ≤ J w := by unfold J; positivity
  have hEJ : 0≤EJ := integral_nonneg hJn
  have hBm : Measurable B := (J_meas.add_const _).const_mul C
  have hBn (w : Paper3.Loop) : 0≤B w := mul_nonneg hC (add_nonneg (hJn _) hEJ)
  have hBe : Integrable (fun w => Real.exp (2*B w)) m := by
    refine ((count_exp_integrable hβ hΓ (2*C)).const_mul (Real.exp (2*C*EJ))).congr
      (ae_of_all _ fun w => ?_)
    have h : 2*B w=2*C*EJ+(2*C)*J w := by dsimp [B]; ring
    change Real.exp (2*C*EJ)*Real.exp ((2*C)*J w) = Real.exp (2*B w)
    rw [h,Real.exp_add]
  have hgM (p : ℕ) : Measurable (g p) := (hGm p).sub measurable_const
  have hgI (p : ℕ) : Integrable (g p) m := (hGi p).sub (integrable_const _)
  have hgC (p : ℕ) : (∫ w, g p w ∂m)=0 := by
    unfold g
    rw [integral_sub (hGi p) (integrable_const _),integral_const,
      probReal_univ,smul_eq_mul,one_mul,sub_self]
  have hgd (p : ℕ) (hp : 1≤p) : ∀ᵐ w ∂m, |g p w| ≤ B w/(p:ℝ) := by
    have hp' : 0<(p:ℝ) := by exact_mod_cast (by omega : 0<p)
    have hM : |(p:ℝ)*(∫ w, G p w ∂m)|≤C*EJ := by
      rw [← integral_const_mul,←integral_const_mul]
      exact abs_integral_le_integral_abs.trans (integral_mono_ae
        ((hGi p).const_mul _).abs ((count_integrable hβ hΓ).const_mul C) (hdom p hp))
    filter_upwards [hdom p hp] with w hw
    apply (le_div_iff₀ hp').mpr
    rw [mul_comm,← abs_of_pos hp', ← abs_mul]
    have hrew : (p:ℝ)*g p w = (p:ℝ)*G p w-(p:ℝ)*(∫ u, G p u ∂m) := by
      unfold g
      ring
    rw [hrew]
    exact (abs_sub _ _).trans (by
      have H := add_le_add hw hM
      simpa only [B,mul_add] using H)
  have hVarL : Tendsto (fun p : ℕ => variance (fun w => (p:ℝ)*G p w) m) atTop
      (𝓝 (variance Y m)) := by
    have h := (L2_moments hlim).2.2
    have hr (p : ℕ) := variance_congr (hX p).coeFn_toLp
    have hy0 := variance_congr hY.coeFn_toLp
    simpa only [hr,hy0,Y] using h
  have hvEq (p : ℕ) : (∫ w, ((p:ℝ)*g p w)^2 ∂m) =
      variance (fun w => (p:ℝ)*G p w) m := by
    rw [variance_eq_integral (((hGm p).const_mul _).aemeasurable), integral_const_mul]
    simp_rw [g,mul_sub]
  have hvl : Tendsto (fun p : ℕ => ∫ w, ((p:ℝ)*g p w)^2 ∂m) atTop
      (𝓝 (variance Y m)) := by simpa only [hvEq] using hVarL
  obtain ⟨hL,hT⟩ := centered_envelope_cumulant g B hgM hgI hBm hBn hBe hgC hgd _ hvl
  refine ⟨?_,hT⟩
  have hvC : variance Y m/2 = variance J m/(32*κ^4) := by
    unfold Y
    rw [variance_const_mul]
    field_simp [hκ.ne']
    <;> ring
  rw [hvC] at hL
  apply hL.congr'
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp' : 0<(p:ℝ) := by exact_mod_cast (by omega : 0<p)
  have hEI : Integrable (fun w => Real.exp (G p w)) m := by
    have hJ := count_exp_integrable hβ hΓ C
    refine hJ.mono' (Real.continuous_exp.measurable.comp (hGm p)).aestronglyMeasurable ?_
    filter_upwards [hdom p hp] with w hw
    have hp1 : 1≤(p:ℝ) := by exact_mod_cast hp
    have H : G p w ≤ C*J w := by
      have h := (abs_le.mp hw).2
      exact (le_div_iff₀ hp').2 (by linarith only [h]) |>.trans
        (div_le_self (mul_nonneg hC (hJn _)) hp1)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 H
  have hz0 : 0 < ∫ w, Real.exp (G p w) ∂m := integral_exp_pos hEI
  have hrw : (∫ w, Real.exp (g p w) ∂m) =
      Real.exp (-(∫ w, G p w ∂m))*(∫ w, Real.exp (G p w) ∂m) := by
    simp_rw [g,sub_eq_neg_add,Real.exp_add,integral_const_mul]
  simp_rw [hrw,Real.log_mul (Real.exp_ne_zero _) hz0.ne',Real.log_exp]
  ring

end FiniteOrderHelper.QuantumLocal
#print axioms FiniteOrderHelper.QuantumLocal.physical_cumulant_from_L2
