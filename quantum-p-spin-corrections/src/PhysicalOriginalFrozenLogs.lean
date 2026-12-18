module

public import PhysicalOriginalFrozen
@[expose] public section

set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Filter Topology
namespace Paper3.OpenGlue
open Paper3.PhysicalGlue Paper3.Cut
variable {n : ℕ}

def originalCropMass (p : ℕ) (T Γ α e : ℝ) (V : Spin n → ℝ) : ℝ :=
  ∫ ω in warmFeatureCrop p T α e, Real.exp (actionV T V ω) ∂bareN n T Γ

/-- The exact physical comparison passes through averaged logs with the lone factor
    (2) becoming (log 2/n). No exchange of the disorder and path averages occurs. -/
theorem original_crop_averaged_logs {D : Type} [MeasurableSpace D] {μ : Measure D}
    [IsProbabilityMeasure μ] (hn : 0<n) (p m : ℕ) {Γ δ : ℝ}
    (hΓ : 0≤Γ) (hδ : 0<δ) (hm : 2≤m+1) {α e : ℝ}
    (he : 0<e) (hehalf : ((m+1:ℕ):ℝ)*Real.sqrt e≤1/2) (heta : frozenEta (m+1) e≤1)
    (V : D → Spin n → ℝ) :
    let f := fun g => originalCropMass p (((m:ℝ)+1)*δ) Γ α e (V g)
    let w := fun g => originalCropMass p (2*δ) Γ (2*α)
      (2*frozenEta (m+1) e-(frozenEta (m+1) e)^2) (V g)
    ∀ (hf : Integrable (fun g => Real.log (f g)) μ)
      (hw : Integrable (fun g => Real.log (w g)) μ)
      (hpos : ∀ᵐ g ∂μ, 0<f g ∧ 0<w g),
    (∫ g, Real.log (f g) ∂μ)/n ≤
      Real.log 2/n + (((m+1:ℕ):ℝ)/2-1)*Real.log 2 +
        (((m+1:ℕ):ℝ)/2)*((∫ g, Real.log (w g) ∂μ)/n) := by
  intro f w hf hw hpos
  apply FrozenUpper.averaged_log_join (M:=m+1) hn hf hw
  filter_upwards [hpos] with g hg
  exact ⟨hg.1,hg.2,original_frozen_common_cut hn p (V g) hΓ hδ α e he m hm hehalf heta⟩

/-- Conditions on (e_p) from the verified localization are automatic for every
    positive sequence (e_p	o 0) and fixed original block count, with no parity constraint. -/
theorem small_frozenEta (m : ℕ) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    ∀ᶠ p in atTop, ((m+1:ℕ):ℝ)*Real.sqrt (e p)≤1/2 ∧ frozenEta (m+1) (e p)≤1 := by
  have hr : Tendsto (fun p => Real.sqrt (e p)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp he)
  have h₀ : Tendsto (fun p => ((m+1:ℕ):ℝ)*Real.sqrt (e p)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=((m+1:ℕ):ℝ))).mul hr
  have h₁ : Tendsto (fun p => ((m+1:ℕ):ℝ)*(e p)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=((m+1:ℕ):ℝ))).mul he
  have h₂ : Tendsto (fun p => frozenEta (m+1) (e p)) atTop (𝓝 0) := by
    have hd := (Real.continuous_sqrt.continuousAt.tendsto.comp h₁)
    have hd' := (Real.continuous_sqrt.continuousAt.tendsto.comp hr)
    simpa [frozenEta] using hd.add hd'
  filter_upwards [h₀.eventually_lt_const (by norm_num : (0:ℝ)<1/2),
    h₂.eventually_lt_const (by norm_num : (0:ℝ)<1)] with p hp hq
  exact ⟨hp.le,hq.le⟩


variable {D : ℕ → Type} [∀ n, MeasurableSpace (D n)]

/-- Original disorder-restricted pressure at the specified finite volume. -/
def originalCropLog (μ : ∀ n, Measure (D n)) (V : ∀ n, D n → Spin n → ℝ)
    (p : ℕ) (T Γ α e : ℝ) (n : ℕ) : ℝ :=
  (∫ g, Real.log (originalCropMass p T Γ α e (V n g)) ∂μ n)/n

/-- The original \(n\)-first limsup comparison at any fixed order. The two explicit
    original partition functions (rather than an abstract warm pressure) are used. -/
theorem original_crop_volume_upper (μ : ∀ n, Measure (D n)) [∀ n, IsProbabilityMeasure (μ n)]
    (V : ∀ n, D n → Spin n → ℝ)
    (p m : ℕ) {Γ δ : ℝ} (hΓ : 0≤Γ) (hδ : 0<δ) (hm : 2≤m+1) {α e : ℝ}
    (he : 0<e) (hehalf : ((m+1:ℕ):ℝ)*Real.sqrt e≤1/2) (heta : frozenEta (m+1) e≤1) :
    let f := fun n g => originalCropMass p (((m:ℝ)+1)*δ) Γ α e (V n g)
    let w := fun n g => originalCropMass p (2*δ) Γ (2*α)
      (2*frozenEta (m+1) e-(frozenEta (m+1) e)^2) (V n g)
    ∀ (hf : ∀ᶠ n in atTop, Integrable (fun g => Real.log (f n g)) (μ n))
      (hw : ∀ᶠ n in atTop, Integrable (fun g => Real.log (w n g)) (μ n))
      (hpos : ∀ᶠ n in atTop, ∀ᵐ g ∂μ n, 0<f n g ∧ 0<w n g)
      (hC : IsBoundedUnder (· ≥ ·) atTop (originalCropLog μ V p (((m:ℝ)+1)*δ) Γ α e))
      (hW : IsBoundedUnder (· ≤ ·) atTop (originalCropLog μ V p (2*δ) Γ (2*α)
        (2*frozenEta (m+1) e-(frozenEta (m+1) e)^2))),
    limsup (originalCropLog μ V p (((m:ℝ)+1)*δ) Γ α e) atTop ≤
      (((m+1:ℕ):ℝ)/2-1)*Real.log 2 +
        (((m+1:ℕ):ℝ)/2)*limsup (originalCropLog μ V p (2*δ) Γ (2*α)
          (2*frozenEta (m+1) e-(frozenEta (m+1) e)^2)) atTop := by
  intro f w hf hw hpos hC hW
  apply FrozenUpper.volume_join (m+1) hC hW
  filter_upwards [hf,hw,hpos,eventually_gt_atTop (0:ℕ)] with n hfn hwn hp hn
  exact original_crop_averaged_logs hn p m hΓ hδ hm he hehalf heta (V n) hfn hwn hp

#print axioms original_crop_volume_upper
#print axioms original_crop_averaged_logs
#print axioms small_frozenEta
end Paper3.OpenGlue
