module

public import QuantumScoreDefinition
public import QuantumPhysicalCumulant
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Interval ENNReal InnerProductSpace
namespace FiniteOrderHelper.QuantumScore
open FreeQuantum JumpVariance
open Paper3.FreePair.Circle

private lemma J_nonneg (w : Paper3.Loop) : 0≤J w := by unfold J; positivity

private lemma all_loops_arc {β Γ : ℝ} (hβ : 0<β) :
    ∀ᵐ w ∂(μ β Γ), (∀ r∈Icc 0 β, F β r w ≤ r*J w) ∧
        Tendsto (fun r => F β r w/r) (𝓝[>] (0:ℝ)) (𝓝 (J w)) :=
  upper_and_ratio_ae hβ

private lemma moment_dom {a : ℝ} (ha : 0<a) (j : ℝ) :
    Integrable (fun x : ℝ => x*Real.exp (-(a*x))*j) (volume.restrict (Ioi 0)) := by
  refine ((QuantumLocal.integer_moment_integrable ha 1).const_mul j).congr
    (ae_of_all _ fun r => by simp only [pow_one]; ring)

private lemma exact_moment {a : ℝ} (ha : 0<a) (j : ℝ) :
    (∫ x : ℝ in Ioi 0, x*Real.exp (-(a*x))*j) = j/a^2 := by
  have h := QuantumLocal.integer_moment ha 1
  simp only [pow_one,Nat.factorial_one,Nat.cast_one,mul_one] at h
  rw [integral_mul_const,h]
  ring

/-- Actual unscaled score is measurable, and on every finite order its
absolute value is integrable under the original loop law. -/
theorem score_early_bound {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ) (p : ℕ) :
    ∀ᵐ w ∂(μ β Γ), |score β Γ p w| ≤ (p:ℝ)*(β^2/2)*J w := by
  filter_upwards [all_loops_arc (Γ:=Γ) hβ] with w hw
  have hI : (∫ r in Ioc (0:ℝ) (β/2), (c β Γ r)^(p-1)*F β r w) ≤
      ∫ r in Ioc (0:ℝ) (β/2), β*J w := by
    refine integral_mono_of_nonneg (ae_of_all _ fun r =>
      mul_nonneg (pow_nonneg (c_pos β Γ r).le _) (F_nonneg β r w)) (integrable_const _)
        ((ae_restrict_mem measurableSet_Ioc).mono ?_)
    intro r hr
    have hr1 : r ∈ Icc 0 (β/2) := Ioc_subset_Icc_self hr
    have hce := c_exp_upper hβ hΓ hr1
    have hc : c β Γ r ≤ 1 := hce.trans (Real.exp_le_one_iff.2
      (neg_nonpos.2 (mul_nonneg (mul_nonneg (by norm_num) (kzero_pos hβ hΓ).le) hr1.1)))
    have hcp : (c β Γ r)^(p-1)≤1 := by simpa using pow_le_pow_left₀ (c_pos β Γ r).le hc (p-1)
    have hf : F β r w ≤ β*J w :=
      (hw.1 r ⟨hr1.1,hr1.2.trans (by linarith)⟩).trans
        (mul_le_mul_of_nonneg_right (hr1.2.trans (by linarith)) (J_nonneg w))
    simpa only [one_mul] using mul_le_mul hcp hf (F_nonneg β r w) (show 0≤(1:ℝ) by norm_num)
  have hIntN : 0≤(∫ r in Ioc (0:ℝ) (β/2), (c β Γ r)^(p-1)*F β r w) :=
    integral_nonneg (fun r => mul_nonneg (pow_nonneg (c_pos β Γ r).le _) (F_nonneg β r w))
  unfold score
  rw [intervalIntegral.integral_of_le (by positivity : 0≤β/2),abs_mul,abs_neg,
    abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg hIntN]
  have hnorm : (∫ r in Ioc (0:ℝ) (β/2), β*J w) = β^2/2*J w := by
    rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le (by positivity : 0≤β/2),sub_zero]
    ring
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hI.trans_eq hnorm) (Nat.cast_nonneg (α:=ℝ) p)

lemma count_L2 {β Γ : ℝ} (hβ : 0≤β) (hΓ : 0≤Γ) : MemLp J 2 (μ β Γ) := by
  have h : integrableExpSet J (μ β Γ) = univ := eq_univ_of_forall (QuantumLocal.count_exp_integrable hβ hΓ)
  exact memLp_of_mem_interior_integrableExpSet (p:=2) (by simp [h])

theorem score_integrable {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ) (p : ℕ) :
    Integrable (score β Γ p) (μ β Γ) :=
  ((QuantumLocal.count_integrable hβ.le hΓ.le).const_mul ((p:ℝ)*(β^2/2))).mono'
    (score_meas β Γ p).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using score_early_bound hβ hΓ p)

theorem scaled_score_memLp {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ) (p : ℕ) :
    MemLp (fun w => (p:ℝ)*score β Γ p w) 2 (μ β Γ) := by
  have H := (count_L2 hβ.le hΓ.le).const_mul ((p:ℝ)^2*(β^2/2))
  refine H.mono ((score_meas β Γ p).const_mul _).aestronglyMeasurable ?_
  filter_upwards [score_early_bound hβ hΓ p] with w hw
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p),
    abs_of_nonneg (show 0≤(p:ℝ)^2*(β^2/2) by positivity),abs_of_nonneg (J_nonneg w)]
  calc
    _ ≤ (p:ℝ)*((p:ℝ)*(β^2/2)*J w) := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
    _ = _ := by ring

/-- Correctly normalized uniform physical jump domination for all p≥2. -/
theorem score_scaled_dom {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ) {p : ℕ} (hp : 2≤p) :
    ∀ᵐ w ∂(μ β Γ), |(p:ℝ)*score β Γ p w| ≤ (1/(kzero β Γ)^2)*J w := by
  filter_upwards [all_loops_arc (Γ:=Γ) hβ] with w hw
  rw [score_scaled_eq Γ hβ.le (by omega : 0<p),abs_neg]
  have hInt : Integrable (fun x : ℝ => x*Real.exp (-(kzero β Γ*x))*J w)
      (volume.restrict (Ioi 0)) := moment_dom (kzero_pos hβ hΓ) _
  have hb : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0),
      |scaledKernel β Γ p w x| ≤ x*Real.exp (-(kzero β Γ*x))*J w :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun x hx => scaledKernel_bound hβ hΓ hp w hw.1 hx)
  have hh := abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (ae_of_all _ (fun _ => abs_nonneg _)) hInt hb)
  rw [exact_moment (kzero_pos hβ hΓ)] at hh
  simpa only [div_eq_mul_inv,one_mul,mul_comm] using hh

/-- Almost-everywhere physical score limit with the exact coefficient. -/
theorem score_limit_ae {β Γ : ℝ} (hβ : 0<β) (hΓ : 0<Γ) :
    ∀ᵐ w ∂(μ β Γ), Tendsto (fun p : ℕ => (p:ℝ)*score β Γ p w) atTop
      (𝓝 (-J w/(4*κ β Γ^2))) := by
  filter_upwards [all_loops_arc (Γ:=Γ) hβ] with w hw
  have hk := kzero_pos hβ hΓ
  have hκ := kappa_pos hβ hΓ
  have H := tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi 0))
    (fun x : ℝ => x*Real.exp (-(kzero β Γ*x))*J w)
    (F := fun p : ℕ => scaledKernel β Γ p w)
    (f := fun x : ℝ => x*Real.exp (-(2*κ β Γ*x))*J w)
    (Eventually.of_forall fun p => (scaledKernel_meas β Γ p w).aestronglyMeasurable)
    ((eventually_ge_atTop 2).mono fun p hp => (ae_restrict_mem measurableSet_Ioi).mono
      (fun x hx => by simpa only [Real.norm_eq_abs] using scaledKernel_bound hβ hΓ hp w hw.1 hx))
    (moment_dom hk _)
    ((ae_restrict_mem measurableSet_Ioi).mono (fun x hx => scaledKernel_limit_point hβ w hw.2 hx))
  rw [exact_moment (show 0<2*κ β Γ by positivity)] at H
  have h' := H.neg
  have he : -(J w/(2*κ β Γ)^2) = -J w/(4*κ β Γ^2) := by ring
  rw [he] at h'
  refine h'.congr' ((eventually_ge_atTop 1).mono fun p hp => ?_)
  exact (score_scaled_eq Γ hβ.le (by omega : 0<p) w).symm
end FiniteOrderHelper.QuantumScore
#print axioms FiniteOrderHelper.QuantumScore.score_scaled_dom
#print axioms FiniteOrderHelper.QuantumScore.score_limit_ae
