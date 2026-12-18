module

public import QuantumCenteredTilt
public import QuantumCumulantLimit
public import QuantumL2

@[expose] public section

open MeasureTheory Filter Set ProbabilityTheory InformationTheory
open scoped Topology ENNReal
namespace FiniteOrderHelper.QuantumLocal

private theorem exp_moment_from_double {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : Ω → ℝ} (hB : Measurable B) (hn : ∀ w, 0≤B w)
    (he : Integrable (fun w => Real.exp (2*B w)) μ) (m : ℕ) :
    Integrable (fun w => (B w)^m*Real.exp (B w)) μ := by
  refine (he.const_mul (m.factorial:ℝ)).mono'
    ((hB.pow_const _).mul (Real.continuous_exp.measurable.comp hB)).aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (hn w) _) (Real.exp_pos _).le)]
  have h := (div_le_iff₀ (show 0 < (m.factorial:ℝ) from by exact_mod_cast Nat.factorial_pos m)).mp
    (Real.pow_div_factorial_le_exp (B w) (hn w) m)
  have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (B w)).le
  rw [show 2*B w=B w+B w by ring,Real.exp_add]
  simpa only [mul_comm (Real.exp (B w)) (m.factorial:ℝ),mul_assoc] using h'

/-- Dominating exp(2B) and a.e. |p*g_p|≤B supply all moments for
the centered cgf and the matching tilt entropy. V is the second moment of
the scaled centered score p*g_p. -/
theorem centered_envelope_cumulant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (g : ℕ → Ω → ℝ) (B : Ω → ℝ)
    (hg : ∀ p, Measurable (g p)) (hgi : ∀ p, Integrable (g p) μ)
    (hB : Measurable B) (hBn : ∀ w, 0≤B w)
    (heB : Integrable (fun w => Real.exp (2*B w)) μ)
    (hc : ∀ p, (∫ w, g p w ∂μ)=0)
    (hdom : ∀ p : ℕ, 1≤p → ∀ᵐ w ∂μ, |g p w|≤B w/(p:ℝ))
    (v : ℝ)
    (hv : Tendsto (fun p : ℕ => ∫ w, ((p:ℝ)*g p w)^2 ∂μ) atTop (𝓝 v)) :
    Tendsto (fun p : ℕ => (p:ℝ)^2*Real.log (∫ w, Real.exp (g p w) ∂μ)) atTop (𝓝 (v/2)) ∧
      ∀ᶠ p : ℕ in atTop, klDiv (μ.tilted (g p)) μ ≠ ⊤ ∧
         (klDiv (μ.tilted (g p)) μ).toReal ≤ (∫ w, (B w)^2*Real.exp (B w) ∂μ)/(p:ℝ)^2 := by
  let Z (p : ℕ) := ∫ w, Real.exp (g p w) ∂μ
  let V (p : ℕ) := ∫ w, ((p:ℝ)*g p w)^2 ∂μ
  let M (k : ℕ) := ∫ w, (B w)^k*Real.exp (B w) ∂μ
  have hM (k : ℕ) : 0≤M k := integral_nonneg fun w => by
    have h := hBn w
    positivity
  have hbase (p : ℕ) (hp : 1≤p) (k : ℕ) :
      Integrable (fun w => |g p w|^k*Real.exp |g p w|) μ ∧
      (∫ w, |g p w|^k*Real.exp |g p w| ∂μ) ≤ M k/(p:ℝ)^k := by
    have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
    have hp0 : 0 < (p:ℝ) := by linarith
    have hMB := (exp_moment_from_double hB hBn heB k).div_const ((p:ℝ)^k)
    have H : ∀ᵐ w ∂μ, |g p w|^k*Real.exp |g p w| ≤ (B w)^k*Real.exp (B w)/(p:ℝ)^k := by
      filter_upwards [hdom p hp] with w hw
      have hl : |g p w| ≤ B w :=
        hw.trans (div_le_self (hBn w) hp')
      have h := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hw k)
        (Real.exp_le_exp.2 hl) (Real.exp_pos _).le (pow_nonneg (div_nonneg (hBn w) hp0.le) _)
      rwa [div_pow,div_mul_eq_mul_div] at h
    have hgm : Measurable (fun w => |g p w|) := continuous_abs.measurable.comp (hg p)
    have hi : Integrable (fun w => |g p w|^k*Real.exp |g p w|) μ := hMB.mono' ((hgm.pow_const _).mul (Real.continuous_exp.measurable.comp hgm)).aestronglyMeasurable
      (H.mono fun w hw => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)]
        exact hw)
    refine ⟨hi,(integral_mono_ae hi hMB H).trans_eq ?_⟩
    exact integral_div _ _
  have hgood (p : ℕ) (hp : 1≤p) :
      1≤Z p ∧ 0≤V p ∧ V p≤M 2 ∧ |Z p-1-V p/(2*(p:ℝ)^2)| ≤ M 3/(p:ℝ)^3 ∧
      klDiv (μ.tilted (g p)) μ ≠ ⊤ ∧ (klDiv (μ.tilted (g p)) μ).toReal ≤ M 2/(p:ℝ)^2 := by
    have hp' : 1≤(p:ℝ) := by exact_mod_cast hp
    have hp0 : 0<(p:ℝ) := by linarith
    obtain ⟨h0,_⟩ := hbase p hp 0
    obtain ⟨h2,h2b⟩ := hbase p hp 2
    obtain ⟨h3,h3b⟩ := hbase p hp 3
    have he : Integrable (fun w => Real.exp (g p w)) μ := by
      simp only [pow_zero,one_mul] at h0
      exact h0.mono' (Real.continuous_exp.measurable.comp (hg p)).aestronglyMeasurable
        (ae_of_all _ fun w => by
          rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.2 (le_abs_self _))
    have h₂ : Integrable (fun w => (g p w)^2) μ :=
      h2.mono' ((hg p).pow_const 2).aestronglyMeasurable (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq_abs]
        exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (abs_nonneg _)))
    have h21 : (∫ w, (g p w)^2 ∂μ) ≤ M 2/(p:ℝ)^2 :=
      (integral_mono h₂ h2 (fun w => by
        rw [sq_abs]
        exact le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (abs_nonneg _)))).trans h2b
    have hVrw : V p=(p:ℝ)^2*(∫ w, (g p w)^2 ∂μ) := by simp_rw [V,mul_pow,integral_const_mul]
    have hV₂ : V p≤M 2 := by
      rw [hVrw,mul_comm]
      exact (le_div_iff₀ (sq_pos_of_pos hp0)).1 h21
    obtain ⟨hz,hErr⟩ := centered_exp_second (hgi p) h₂ he h3 (hc p)
    have hs : (∫ w, (g p w)^2 ∂μ)/2 = V p/(2*(p:ℝ)^2) := by
      rw [hVrw]
      field_simp [hp0.ne']
    rw [hs] at hErr
    have ht := centered_tilt_entropy_bound he (hgi p)
        (by simpa only [sq_abs] using h2) (hg p) (hc p)
    exact ⟨hz,integral_nonneg (fun _ => sq_nonneg _),hV₂,hErr.trans h3b,
      ht.1,ht.2.trans (by simpa only [sq_abs] using h2b)⟩
  have h := (eventually_ge_atTop 1).mono fun p hp => hgood p hp
  exact ⟨centered_log_limit Z V (hM 3) (hM 2) hv
    (h.mono fun _ hh => ⟨hh.1,hh.2.1,hh.2.2.1⟩) (h.mono fun _ hh => hh.2.2.2.1),
    h.mono fun _ hh => hh.2.2.2.2⟩
end FiniteOrderHelper.QuantumLocal
#print axioms FiniteOrderHelper.QuantumLocal.centered_envelope_cumulant
