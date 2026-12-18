module

public import FrozenWarmLimits
public import UnfrozenPowerRow

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Classical Topology

namespace Paper3.FrozenShort
open Paper3.UnfrozenUpper

/-- Arbitrary order-by-order eligible physical laws, not a near-maximizer assumption.
    The only extra analytic input is the shared single-row inequality. -/
theorem strict_frozen_variational {L Γ θ : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    (hθ : 1/2<θ) (hθ' : θ≤1)
    (ν : ℕ → Measure Paper3.Loop) [∀ p, IsProbabilityMeasure (ν p)]
    (density : ℕ → Paper3.Loop → ℝ)
    (hd0 : ∀ p w, 0≤density p w)
    (hdi : ∀ p, Integrable (density p) (Paper3.bare L Γ))
    (hdnorm : ∀ p, (∫ w,density p w ∂Paper3.bare L Γ)=1)
    (hde : ∀ p, Integrable (fun w=>density p w*Real.log (density p w)) (Paper3.bare L Γ))
    (he : ∀ p (h : Paper3.Loop → ℝ), (∫ w,h w ∂ν p)=∫ w,density p w*h w ∂Paper3.bare L Γ)
    (hα : ∀ᶠ p in atTop, actProb (ν p)≤1/2)
    (hS : Tendsto (fun p=>warmDefect L p (ν p)) atTop (𝓝 0)) :
    ∀ eps : ℝ, 0<eps → ∀ᶠ p : ℕ in atTop,
      (p:ℝ)*frozenScore L Γ p θ (ν p) (density p)≤Γ^2/θ+eps := by
  apply strict_short_coefficient hL hΓ hθ hθ'
  intro lam hlam hlam'
  have hθ0 : 0<θ := by linarith
  let τ := (θ*L-lam)/(8*(θ*L))
  have ht : 0<τ := div_pos (sub_pos.mpr hlam') (by positivity)
  have ht' : τ<1/4 := by
    apply (div_lt_iff₀ (by positivity : 0<8*(θ*L))).mpr
    have hh : 0<lam := (half_pos hL).trans hlam
    nlinarith [mul_pos hθ0 hL]
  have hcoeff : lam<θ*L*(1-4*τ) := by
    have hx : θ*L*(1-4*τ) = (θ*L+lam)/2 := by
      dsimp [τ]
      field_simp [hθ0.ne',hL.ne']
      <;> ring
    rw [hx]
    linarith
  let c := warmCharge L θ τ
  have hc : 0<c := warmCharge_pos hL hθ0 ht
  let B p := deleteClock L p τ (ν p)
  have hrow : ∀ᶠ p in atTop, ∀ t,
      (L/2)*powerLoss p (mprob L (ν p) t)≤∫ s,powerLoss p (dprob (ν p) s t) ∂clockMeasure L :=
    hα.mono (fun p ha t => probability_row_lower hL p (ν p) ha t)
  obtain ⟨hw,hm⟩ := warm_deleted_limits hL ht ht' ν hα hS hrow
  have hw' : ∀ᶠ p in atTop, volume.real (B p) ≤ θ*L/2 :=
    hw.eventually_le_const (by positivity)
  have hl : Tendsto (fun p=>(θ*L-2*volume.real (B p))*(1-4*τ)-
      (p:ℝ)*keptMean L p τ (ν p)) atTop (𝓝 (θ*L*(1-4*τ))) := by
    have hz := (((hw.const_mul (2:ℝ)).const_sub (θ*L)).mul_const (1-4*τ)).sub hm
    simpa [B] using hz
  refine ⟨c,hc,B,(fun p=>deleteClock_meas L p τ (ν p)),
    (fun p=>inter_subset_left),hw,?_⟩
  filter_upwards [hα,hw',hl.eventually_const_le hcoeff,eventually_gt_atTop 0] with p ha hb hcp hp
  exact finite_entropy_step hL hΓ hθ0 hθ' ht.le hlam.le hp (ν p) ha
    (density p) (hd0 p) (hdi p) (hdnorm p) (hde p) (he p) hb hcp

/-- Only the N-first fractional pressure-to-eligible-score bridge is external here.
    The scaled near-maximizer slack may be any o(1). No phase hypothesis at L is used. -/
theorem shorter_circle_pressure_from_physical_variational {L Γ : ℝ} (hL : 2*a<L) (hL' : L<4*a)
    (hΓ : 0≤Γ) (W err : ℕ → ℝ)
    (ν : ℕ → Measure Paper3.Loop) [∀ p, IsProbabilityMeasure (ν p)]
    (density : ℕ → Paper3.Loop → ℝ)
    (hd0 : ∀ p w, 0≤density p w)
    (hdi : ∀ p, Integrable (density p) (Paper3.bare L Γ))
    (hdnorm : ∀ p, (∫ w,density p w ∂Paper3.bare L Γ)=1)
    (hde : ∀ p, Integrable (fun w=>density p w*Real.log (density p w)) (Paper3.bare L Γ))
    (he : ∀ p (h : Paper3.Loop → ℝ), (∫ w,h w ∂ν p)=∫ w,density p w*h w ∂Paper3.bare L Γ)
    (hα : ∀ᶠ p in atTop, actProb (ν p)≤1/2)
    (hS : Tendsto (fun p=>warmDefect L p (ν p)) atTop (𝓝 0))
    (herr : Tendsto (fun p : ℕ => (p:ℝ)*err p) atTop (𝓝 0))
    (hfrac : ∀ᶠ p in atTop, W p ≤ (L*a-Real.log 2) +
        frozenScore L Γ p (2*a/L) (ν p) (density p) + err p) :
    ∀ eps : ℝ, 0<eps → ∀ᶠ p : ℕ in atTop, (p:ℝ)*(W p-(L*a-Real.log 2))≤frozen1 L Γ+eps := by
  intro eps heps
  have hL0 : 0<L := by linarith [a_pos]
  let θ := 2*a/L
  have hθ : 1/2<θ := (lt_div_iff₀ hL0).mpr (by linarith)
  have hθ' : θ≤1 := (div_le_one hL0).mpr hL.le
  have hc : Γ^2/θ=frozen1 L Γ := by unfold θ frozen1; field_simp [a_pos.ne',hL0.ne']
  have hv := strict_frozen_variational hL0 hΓ hθ hθ' ν density hd0 hdi hdnorm hde he hα hS
    (eps/2) (half_pos heps)
  filter_upwards [hfrac,hv,herr.eventually_lt_const (half_pos heps)] with p hw hh he'
  have hk : (p:ℝ)*(W p-(L*a-Real.log 2)) ≤
      (p:ℝ)*(frozenScore L Γ p θ (ν p) (density p)+err p) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p)
    change W p≤L*a-Real.log 2+frozenScore L Γ p θ (ν p) (density p)+err p at hw
    linarith
  rw [mul_add] at hk
  nlinarith only [hk,hh,he',hc]

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.strict_frozen_variational
#print axioms Paper3.FrozenShort.shorter_circle_pressure_from_physical_variational
