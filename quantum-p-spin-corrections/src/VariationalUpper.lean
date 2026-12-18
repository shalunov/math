module

public import DensityBridge

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Paper3.UnfrozenUpper
namespace LoopDensity
variable {L Γ : ℝ}

/-- Unit static mass and small activity suffice for the one-sided
    entropy input. No binary log endpoint or finite-volume limit. -/
theorem entropy_eventually_le (hL : 0≤L) (hΓ : 0≤Γ) (f : ℕ → LoopDensity L Γ)
    (hα : Tendsto (fun p=>actProb (f p).law) atTop (𝓝 0)) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ p : ℕ in atTop, -logEntropy (Paper3.bare L Γ) (f p).val ≤ ε := by
  let m := Real.cosh (L*Γ)-1
  have hm : 0≤m := sub_nonneg.mpr (Real.one_le_cosh _)
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul m
  simp only [mul_zero] at ht
  obtain ⟨T,hT,hsmall⟩ :=
    ((eventually_ge_atTop (0:ℝ)).and (ht.eventually_lt_const (show 0<ε/2 by positivity))).exists
  have hw := hα.const_mul T
  simp only [mul_zero] at hw
  have hlog : Real.log (1+m*Real.exp (-T))≤m*Real.exp (-T) := by
    linarith [Real.log_le_sub_one_of_pos
      (show 0<1+m*Real.exp (-T) by positivity)]
  filter_upwards [hw.eventually_lt_const (show 0<ε/2 by positivity)] with p hp
  have hf := active_entropy_bound hL hΓ hT (Eventually.of_forall (f p).nonneg)
    (f p).int (f p).norm (f p).ent_int
  change -logEntropy (Paper3.bare L Γ) (f p).val ≤
    Real.log (1+m*Real.exp (-T)) + T*(∫ w,(f p).val w*activeLoop w ∂Paper3.bare L Γ) at hf
  rw [← (f p).expect] at hf
  change -logEntropy (Paper3.bare L Γ) (f p).val ≤
    Real.log (1+m*Real.exp (-T)) + T*actProb (f p).law at hf
  linarith

/-- Actual near maximizers with shrinking activity have vanishing loss.
    The static competitor is supplied only as the near-max score floor. -/
theorem nearmax_loss_tendsto (hL : 0<L) (hΓ : 0≤Γ) (f : ℕ → LoopDensity L Γ)
    (hα : Tendsto (fun p=>actProb (f p).law) atTop (𝓝 0))
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hne : ∀ᶠ p : ℕ in atTop, -(e p)≤(f p).score p) :
    Tendsto (fun p=>fullLoss L p (f p).law) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro u hu
    filter_upwards [hα.eventually_lt_const (show 0<(1:ℝ)/2 by norm_num)] with p hp
    exact hu.trans_le (fullLoss_nonneg hL p (f p).law hp.le)
  · intro u hu
    have hE := entropy_eventually_le hL.le hΓ f hα (u/3) (by positivity)
    filter_upwards [hE,he.eventually_lt_const (show 0<u/3 by positivity),hne] with p hp hp' hs
    unfold score at hs
    linarith

theorem nearmax_width_tendsto (hL : 0<L) (hΓ : 0≤Γ) {τ : ℝ} (hτ : 0<τ) (hτ' : τ<1/4)
    (f : ℕ → LoopDensity L Γ) (hα : Tendsto (fun p=>actProb (f p).law) atTop (𝓝 0))
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hne : ∀ᶠ p : ℕ in atTop, -(e p)≤(f p).score p) :
    Tendsto (fun p=>volume.real (deletion L p τ (f p).law)) atTop (𝓝 0) := by
  let c := rowCharge L τ
  have hc := rowCharge_pos hL hτ
  have h := (nearmax_loss_tendsto hL hΓ f hα e he hne).div_const c
  simp only [zero_div] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun _=>measureReal_nonneg
  · filter_upwards [hα.eventually_lt_const (show 0<(1:ℝ)/2 by norm_num),
      eventually_ge_atTop (1:ℕ)] with p hpα hp
    have hL' := deleted_loss_bound hL hτ' (show 0<p by omega) (f p).law hpα.le
    let C := Icc (0:ℝ) L \ deletion L p τ (f p).law
    have hh : 0≤∫ w,occFold C w*(volume.real C-occFold C w) ∂(f p).law := by
      apply integral_nonneg
      intro w
      have hx := occFold_bounds (L:=L) (C:=C) sdiff_subset w
      have hell : 0≤volume.real C := measureReal_nonneg
      exact mul_nonneg hx.1 (by linarith [hx.2])
    have hn : 0≤(p:ℝ)*(1-4*τ) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    dsimp only at hL'
    exact (le_div_iff₀ hc).mpr (by nlinarith [mul_nonneg hn hh])

/-- Complete physical law/entropy upper from any actual density
    sequence with near-maximizer floor and shrinking activity.
    Apply to density pullbacks from the restricted Laplace interface. -/
theorem nearmax_upper_coefficient (hL : 0<L) (hΓ : 0≤Γ) (f : ℕ → LoopDensity L Γ)
    (hα : Tendsto (fun p=>actProb (f p).law) atTop (𝓝 0))
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hne : ∀ᶠ p : ℕ in atTop, -(e p)≤(f p).score p) :
    ∀ eps : ℝ, 0<eps → ∀ᶠ p : ℕ in atTop, (p:ℝ)*(f p).score p≤Γ^2+eps := by
  apply strict_unfrozen_upper_coefficient hL hΓ (fun p=>(f p).score p)
  intro a ha ha'
  let τ := (1-a)/4
  have ht : 0<τ := by dsimp [τ]; linarith
  have ht' : τ<1/4 := by dsimp [τ]; linarith
  let B := fun p=>deletion L p τ (f p).law
  refine ⟨rowCharge L τ,rowCharge_pos hL ht,B,
    fun p=>deletion_meas L p τ (f p).law,fun _=>inter_subset_left,
    nearmax_width_tendsto hL hΓ ht ht' f hα e he hne,?_⟩
  filter_upwards [hα.eventually_lt_const (show 0<(1:ℝ)/2 by norm_num),
      eventually_ge_atTop (1:ℕ)] with p hpα hp
  have hh := (f p).physical_nearmax_inequality hL hΓ (show 0<p by omega) ht' hpα.le
  dsimp only at hh
  rw [show 1-4*τ=a by dsimp [τ]; ring] at hh
  exact hh

end LoopDensity
end Paper3.UnfrozenUpper
