module

public import FrozenPureFinal
public import PhysicalOriginalFrozenLogs

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Classical Topology
namespace Paper3.FrozenShort
open Paper3.Lap Paper3.Cut Paper3.Thermo Paper3.Interp Paper3.OpenGlue

theorem actualCrop_eq_piece {n p : ℕ} (T Γ d e : ℝ) (g : Paper3.Couplings n p) :
    originalCropMass p T Γ d e (Paper3.U g) =
      piece T Γ g (warmFeatureCrop p T d e) := rfl

theorem actualCropLog_eq {p n : ℕ} (T Γ d e : ℝ) :
    originalCropLog (fun n=>Paper3.disorder n p) (fun _ g=>Paper3.U g) p T Γ d e n =
      cropPressure n p T Γ d e := rfl

theorem crop_original_thermo_join (p m : ℕ) {Γ δ b : ℝ} (hΓ : 0≤Γ)
    (hδ : 0<δ) (hm : 2≤m+1) (hb : 0<b)
    (hehalf : ((m+1:ℕ):ℝ)*Real.sqrt b≤1/2) (heta : frozenEta (m+1) b≤1) :
    cropUpper (((m:ℝ)+1)*δ) Γ b b p≤
        (((m+1:ℕ):ℝ)/2-1)*Real.log 2 + (((m+1:ℕ):ℝ)/2)*
          cropUpper (2*δ) Γ (2*b) (2*frozenEta (m+1) b-(frozenEta (m+1) b)^2) p := by
  have ht : 0<((m:ℝ)+1)*δ := by positivity
  have hs : 0<2*δ := by positivity
  have hd : 0≤2*b := by positivity
  have hη : 0≤frozenEta (m+1) b := by unfold frozenEta; positivity
  have he : 0≤2*frozenEta (m+1) b-(frozenEta (m+1) b)^2 := by
    nlinarith [mul_nonneg hη (sub_nonneg.mpr heta)]
  have hc (n : ℕ) (hn : 0<n) := warm_crop_log_controls (p:=p) hn ht hΓ hb.le hb.le
  have hw (n : ℕ) (hn : 0<n) := warm_crop_log_controls (p:=p) hn hs hΓ hd he
  have hi_c := (eventually_gt_atTop (0:ℕ)).mono (fun n hn=>(hc n hn).2.1)
  have hi_w := (eventually_gt_atTop (0:ℕ)).mono (fun n hn=>(hw n hn).2.1)
  have hp : ∀ᶠ n : ℕ in atTop, ∀ᵐ g : Paper3.Couplings n p ∂Paper3.disorder n p,
    0 < originalCropMass p (((m:ℝ)+1)*δ) Γ b b (Paper3.U g) ∧
    0 < originalCropMass p (2*δ) Γ (2*b) (2*frozenEta (m+1) b-(frozenEta (m+1) b)^2) (Paper3.U g) :=
    (eventually_gt_atTop (0:ℕ)).mono (fun n hn=>Eventually.of_forall
      (fun g=> ⟨(hc n hn).1 g,(hw n hn).1 g⟩))
  have hC := (crop_upper_bounded p ht hΓ hb.le hb.le).2
  have hW := (crop_upper_bounded p hs hΓ hd he).1
  exact original_crop_volume_upper (fun n=>Paper3.disorder n p) (fun _ g=>Paper3.U g)
    p m hΓ hδ hm hb hehalf heta hi_c hi_w hp hC hW

/-- Exact last-node assembly: the single external family is the actual shorter-circle
    fractional coefficient, not any pressure, gluing, phase, or selection surrogate. -/
theorem frozen_upper_from_exact_shorter {β Γ : ℝ} (hβ : 2*a<β) (hΓ : 0≤Γ)
    (hstrict : free β Γ<rem β)
    (hshort : ∀ {L : ℝ}, 2*a<L → L<4*a → ∀ d e : ℕ→ℝ,
      (∀ p,0≤d p) → (∀ p,0≤e p) → Tendsto d atTop (𝓝 0) → Tendsto e atTop (𝓝 0) →
      ∀ ε : ℝ, 0<ε → ∀ᶠ p : ℕ in atTop,
        (p:ℝ)*(cropUpper L Γ (d p) (e p) p-(L*a-Real.log 2))≤frozen1 L Γ+ε) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ p : ℕ in atTop,
      (p:ℝ)*(Paper3.upper β Γ p-(β*a-Real.log 2))≤frozen1 β Γ+ε ∧
      (p:ℝ)*(limsup (fun n=>Paper3.Distinct.pressure n p β Γ) atTop-(β*a-Real.log 2))≤frozen1 β Γ+ε := by
  apply frozen_upper_assemble hβ hΓ hstrict _ hshort
  intro p m δ b hd hm hb hehalf heta
  exact crop_original_thermo_join p m hΓ hd hm hb hehalf heta

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.frozen_upper_from_exact_shorter
