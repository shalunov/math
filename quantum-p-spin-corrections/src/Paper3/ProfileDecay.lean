module

public import Paper3.TimeGap
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {μ ν : Measure Loop} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {h f : Loop → ℝ} {δ ε r : ℝ}

theorem times_ae (β : ℝ) : ∀ᵐ z ∂area β,
    (z.1 ∈ Set.Ico (0:ℝ) β ∧ z.2 ∈ Set.Ico (0:ℝ) β ∧ z.1 ≠ z.2) := by
  have hh (x : ℝ) : ∀ᵐ y ∂clock β, y ≠ x := by
    rw [ae_iff]; simp
  have ht : ∀ᵐ s ∂clock β, s ∈ Set.Ico (0:ℝ) β := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=β)),hh β] with s hs h
    exact ⟨hs.1,hs.2.lt_of_ne h⟩
  apply (Measure.ae_prod_iff_ae_ae ((measurableSet_Ico.preimage measurable_fst).inter
    ((measurableSet_Ico.preimage measurable_snd).inter
      (measurableSet_eq_fun measurable_fst measurable_snd).compl))).mpr
  filter_upwards [ht] with s hs
  filter_upwards [ht,hh s] with t ht h
  exact ⟨hs,ht,h.symm⟩

theorem time_gap_ae (hβ : 0 < β) (hΓ : 0 < Γ) : ∀ᵐ z ∂area β,
    ∃ c : ℝ, c ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ r : ℝ, r < c → ∀ n : ℕ, 0 < n →
      ∀ w ∈ blBall (bare β Γ) code r n, |q w z| ≤ 1-c := by
  filter_upwards [times_ae β] with z hz
  rcases lt_or_gt_of_ne hz.2.2 with h|h
  · exact ordered_gap hβ hΓ hz.1.1 h hz.2.1.2
  obtain ⟨c,hc,hh⟩ := ordered_gap hβ hΓ hz.2.1.1 h hz.1.2
  refine ⟨c,hc,?_⟩
  intro r hr n hn w hw
  have he : q w z = q w (z.2,z.1) := by
    unfold q total
    simp only [pair,mul_comm]
  rw [he]
  exact hh r hr n hn w hw

theorem sequence_decay (hβ : 0 < β) (hΓ : 0 < Γ)
    {N P : ℕ → ℕ} {R : ℕ → ℝ} (w : ∀ j, Paths (N j)) (hn : ∀ j, 0 < N j)
    (hp : Tendsto P atTop atTop) (hr : Tendsto R atTop (𝓝 0))
    (hw : ∀ j, w j ∈ blBall (bare β Γ) code (R j) (N j)) :
    Tendsto (fun j => ∫ z, |q (w j) z| ^ (P j) ∂area β) atTop (𝓝 0) := by
  have hh : ∀ᵐ z ∂area β, Tendsto (fun j => |q (w j) z| ^ (P j)) atTop (𝓝 0) := by
    filter_upwards [time_gap_ae hβ hΓ] with z hz
    obtain ⟨c,hc,hh⟩ := hz
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hc.2.le)
        (sub_lt_self _ hc.1)).comp hp)
    · exact Eventually.of_forall fun _ => by positivity
    filter_upwards [hr.eventually_lt_const hc.1] with j hj
    exact pow_le_pow_left₀ (abs_nonneg _) (hh _ hj _ (hn j) _ (hw j)) _
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (μ:=area β) (F:=fun j z => |q (w j) z| ^ (P j)) (f:=fun _ => 0) (fun _ => (1:ℝ))
    (fun j => ((q_meas (w j)).norm.pow_const _).aestronglyMeasurable)
    (integrable_const _) (fun j => ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ (abs_nonneg _) (q_bd _ _)) hh

theorem uniform_self (hβ : 0 < β) (hΓ : 0 < Γ) {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (he : 0 < ε) :
    ∀ᶠ p in atTop, ∀ n : ℕ, 0 < n → ∀ w ∈ blBall (bare β Γ) code (b p) n,
      (∫ z, |q w z| ^ p ∂area β) < ε := by
  by_contra h
  rw [not_eventually,frequently_atTop] at h
  push Not at h
  choose P hP N hn w hw hh using h
  have hp : Tendsto P atTop atTop := tendsto_atTop_mono hP tendsto_id
  obtain ⟨j,hj⟩ := ((sequence_decay hβ hΓ w hn hp (hb.comp hp) hw).eventually_lt_const he).exists
  exact hj.not_ge (hh j)
end Paper3.Lap
