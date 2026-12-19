module
public import Obstructions
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

open scoped ComplexConjugate
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def energy (x : ι → ℂ) := ∑ i, ‖x i‖^2

theorem energy_nonneg (x : ι → ℂ) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_pos {x : ι → ℂ} (hx : x ≠ 0) : 0 < energy x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)⟩

theorem energy_smul (x : ι → ℂ) (a : ℂ) :
    energy (a • x) = ‖a‖^2 * energy x := by
  simp [energy,Finset.mul_sum,mul_pow]

def crossTerm (f : ℂ → ι → ℂ) (z : ℂ) := ∑ i, (f z i - f 0 i) * conj (f 0 i)

theorem expand_energy (f : ℂ → ι → ℂ) (z : ℂ) :
    energy (f z) = energy (f 0) + 2 * (crossTerm f z).re + energy (f z - f 0) := by
  simp only [energy,crossTerm,Complex.re_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    Pi.sub_apply,← Complex.normSq_eq_norm_sq]
  apply Finset.sum_congr rfl
  intro i _
  have h := Complex.normSq_add (f z i - f 0 i) (f 0 i)
  rw [sub_add_cancel] at h
  rw [h]
  ring

theorem cross_diff (f : ℂ → ι → ℂ) {z : ℂ} (h : DifferentiableAt ℂ f z) :
    DifferentiableAt ℂ (crossTerm f) z := by
  exact DifferentiableAt.fun_sum fun i _ =>
    (((differentiableAt_apply i _).comp z h).sub_const (f 0 i)).mul_const _

theorem energy_limit {f : ℂ → ι → ℂ} {a : ι → ℂ} (h : HasDerivAt f a 0) :
    Tendsto (fun z => ‖z‖⁻¹ ^ 2 * energy (f z - f 0)) (𝓝[≠] (0:ℂ)) (𝓝 (energy a)) := by
  have hc : Continuous (energy (ι := ι)) := by unfold energy; fun_prop
  have hh := hc.continuousAt.tendsto.comp h.tendsto_slope_zero
  simpa only [Function.comp_def,zero_add,energy_smul,norm_inv] using hh

/-- A one-variable Levi-form inequality proved by removing a holomorphic
cross term and applying the maximum modulus principle. -/
theorem energy_peak {f : ℂ → ι → ℂ} {g : ℂ → κ → ℂ} {a : κ → ℂ}
    {C : ℝ} (hf : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ f z)
    (hg : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ g z)
    (hf0 : HasDerivAt f 0 0) (hg0 : HasDerivAt g a 0)
    (he : energy (g 0) = C * energy (f 0))
    (hm : ∀ᶠ z in 𝓝 (0:ℂ), energy (g z) ≤ C * energy (f z)) : a = 0 := by
  by_contra ha
  have lt := energy_pos ha
  have H := (energy_limit hf0).const_mul C
  rw [show energy (0:ι → ℂ) = 0 by simp [energy],mul_zero] at H
  have hlt : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      C*energy (f z - f 0) < energy (g z - g 0) := by
    filter_upwards [H.eventually_lt (energy_limit hg0) lt] with z hz
    rw [mul_left_comm C] at hz
    exact lt_of_mul_lt_mul_left hz (sq_nonneg _)
  let u := fun z => Complex.exp (crossTerm g z - (C:ℂ) * crossTerm f z)
  have hu : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ u z := by
    filter_upwards [hf,hg] with z hz hz'
    exact ((cross_diff g hz').sub ((cross_diff f hz).const_mul _)).cexp
  have hs : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ‖u z‖ < ‖u 0‖ := by
    filter_upwards [hlt,hm.filter_mono nhdsWithin_le_nhds] with z hz h
    rw [expand_energy g z,expand_energy f z,he] at h
    dsimp [u]
    rw [Complex.norm_exp,Complex.norm_exp,Real.exp_lt_exp,Complex.sub_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,show crossTerm f 0 = 0 by simp [crossTerm],
      show crossTerm g 0 = 0 by simp [crossTerm],mul_zero,sub_zero,Complex.zero_re]
    linarith
  have hmax : IsLocalMax (norm ∘ u) 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp hs] with z hz
    by_cases h0 : z = 0
    · subst z; exact le_rfl
    · exact (hz h0).le
  obtain ⟨z,hz,heq⟩ := (hs.and ((Complex.eventually_eq_of_isLocalMax_norm hu hmax).filter_mono
    nhdsWithin_le_nhds)).exists
  exact hz.ne (congrArg norm heq)
end EAC.ResultI
end
