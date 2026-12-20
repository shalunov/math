module

public import SKFockFoldedOscillatorBath

@[expose] public section

namespace SKFock

open Filter MeasureTheory Set
open scoped Topology

/-- On the growing centered physical circle, a fixed positive mode’s
actual wrapped covariance is dominated by a fixed integrable multiple
of its own line kernel. No zero-frequency cutoff is removed here. -/
theorem periodicOsc_centered_cubic_domination {Ω β : ℝ} (hΩ : 0<Ω) (hβ : 1≤β)
    (t : ℝ) (ht : |t|≤β/2) :
    periodicOsc Ω β t≤(2/(1-Real.exp (-Ω)))*Real.exp (-Ω*|t|) := by
  have hb : 0<β := by linarith
  have he : periodicOsc Ω β t=periodicOsc Ω β |t| := by
    rcases le_or_gt 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,periodicOsc_even Ω β hb t]
  rw [he,periodicOsc_agree Ω β |t| hb ⟨abs_nonneg _,by linarith⟩]
  have hn : Real.exp (-Ω*(β-|t|))≤Real.exp (-Ω*|t|) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (by linarith) (neg_nonpos.mpr hΩ.le)
  have hD : 1-Real.exp (-Ω)≤1-Real.exp (-Ω*β) := by
    apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ -Ω*1 := mul_le_mul_of_nonpos_left hβ (neg_nonpos.mpr hΩ.le)
      _ = _ := mul_one _
  have h1 : 0<1-Real.exp (-Ω) := by
    simpa only [mul_one] using foldedOsc_denom_pos hΩ Real.zero_lt_one
  unfold foldedOsc
  calc
    _ ≤ (2*Real.exp (-Ω*|t|))/(1-Real.exp (-Ω*β)) := div_le_div_of_nonneg_right
      (by linarith only [hn]) (foldedOsc_denom_pos hΩ hb).le
    _ ≤ (2*Real.exp (-Ω*|t|))/(1-Real.exp (-Ω)) :=
      div_le_div_of_nonneg_left (by positivity) h1 hD
    _ = _ := by ring

/-- This exact Gibbs-to-ground scalar limit is pointwise in a fixed
finite-mode frequency and a signed, fixed unscaled physical lag. -/
theorem periodicOsc_tendsto_line {Ω : ℝ} (hΩ : 0<Ω) (t : ℝ) :
    Tendsto (fun β : ℝ=>periodicOsc Ω β t) atTop
      (𝓝 (Real.exp (-Ω*|t|))) := by
  have hM : Tendsto (fun β : ℝ=>Ω*β) atTop atTop := by
    simpa only [mul_comm Ω] using ((tendsto_mul_const_atTop_of_pos hΩ).mpr tendsto_id :
      Tendsto (fun β : ℝ=>β*Ω) atTop atTop)
  have hE : Tendsto (fun β : ℝ=>Real.exp (-Ω*β)) atTop (𝓝 0) := by
    have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hM)
    exact he.congr (fun β=>by
      change Real.exp (-(Ω*β))=Real.exp (-Ω*β)
      rw [neg_mul])
  have hE₂ : Tendsto (fun β : ℝ=>Real.exp (-Ω*(β-|t|))) atTop (𝓝 0) := by
    have he := hE.mul_const (Real.exp (Ω*|t|))
    rw [zero_mul] at he
    refine he.congr (fun β=>?_ )
    rw [←Real.exp_add]
    congr 1
    ring
  have h₁ : Tendsto (fun β : ℝ=>Real.exp (-Ω*|t|)+Real.exp (-Ω*(β-|t|))) atTop
      (𝓝 (Real.exp (-Ω*|t|)+0)) := tendsto_const_nhds.add hE₂
  have h₂ : Tendsto (fun β : ℝ=>1-Real.exp (-Ω*β)) atTop (𝓝 ((1:ℝ)-0)) :=
    tendsto_const_nhds.sub hE
  have h := h₁.div h₂ (by norm_num : (1:ℝ)-0≠0)
  change Tendsto (fun β : ℝ=>foldedOsc Ω β |t|) atTop
    (𝓝 ((Real.exp (-Ω*|t|)+0)/(1-0))) at h
  rw [add_zero,sub_zero,div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (|t|+1)] with β hβ
  have hb : 0<β := by linarith [abs_nonneg t]
  have he : periodicOsc Ω β t=periodicOsc Ω β |t| := by
    rcases le_or_gt 0 t with ht|ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht,periodicOsc_even Ω β hb t]
  exact (he.trans (periodicOsc_agree Ω β |t| hb ⟨abs_nonneg _,by linarith⟩)).symm

end SKFock

#print axioms SKFock.periodicOsc_centered_cubic_domination
#print axioms SKFock.periodicOsc_tendsto_line
