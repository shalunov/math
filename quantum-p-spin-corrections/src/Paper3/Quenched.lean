module

public import Paper3.SelfAverage
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology
namespace Paper3
open Thermo
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p : ℕ} {L Γ : ℝ} {g : (n : ℕ) → Ω → Couplings n p}

theorem quenched_centering (hL : 0 < L) (hΓ : 0 ≤ Γ)
    (hg : ∀ n, MeasurePreserving (g n) μ (disorder n p)) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => Real.log (Z L Γ (g n x)) / n - pressure n p L Γ)
      atTop (𝓝 0) := by
  have := bare_fin hL.le hΓ
  let F (n : ℕ) := logTrace (p:=p) (Interp.law (bare L Γ) n) L
  let X (n : ℕ) (x : Ω) := F n (g n x) - ∫ y, F n y ∂disorder n p
  have hb : Bound μ L X := by
    intro n hn s
    let G (y : Couplings n p) := Real.exp (s*(F n y - ∫ z, F n z ∂disorder n p))
    obtain ⟨hi,hu⟩ := restricted_mgf _ (Interp.law_pos _ (bare_pos hL.le hΓ) n) hn p hL.le s
    have hm : Measurable G :=
      (measurable_const.mul ((logTrace_meas _ _ _).sub measurable_const)).exp
    refine ⟨(hg n).integrable_comp_of_integrable (g:=G) hi,?_⟩
    have he := integral_map (μ:=μ) (hg n).measurable.aemeasurable hm.aestronglyMeasurable
    rw [(hg n).map_eq] at he
    exact he.symm.trans_le hu
  have hh := self_average hL hb
  have he (n : ℕ) (y : Couplings n p) : F n y = Real.log (Z L Γ y) := by
    rw [feynman_kac y hL.le hΓ]; rfl
  simpa only [X,he,sub_div,pressure] using hh

theorem volumeLimit_even_ae (hL : 0 < L) (hΓ : 0 ≤ Γ) (hp : 2 ≤ p) (he : Even p)
    (hg : ∀ n, MeasurePreserving (g n) μ (disorder n p)) :
    ∃ b : ℝ, Tendsto (fun n : ℕ => pressure n p L Γ) atTop (𝓝 b) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => Real.log (Z L Γ (g n x)) / n) atTop (𝓝 b) := by
  obtain ⟨b,hb⟩ := volumeLimit_even hL hΓ hp he
  refine ⟨b,hb,?_⟩
  filter_upwards [quenched_centering hL hΓ hg] with x hx
  simpa only [sub_add_cancel,zero_add] using hx.add hb

theorem fixed_even_envelopes (hL : 0 < L) (hΓ : 0 ≤ Γ) (hp : 2 ≤ p) (he : Even p) :
    lower L Γ p = upper L Γ p := by
  obtain ⟨_,h⟩ := volumeLimit_even hL hΓ hp he
  exact h.liminf_eq.trans h.limsup_eq.symm
end Paper3
