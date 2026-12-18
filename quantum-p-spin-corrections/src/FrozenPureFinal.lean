module

public import FrozenCropLocalization

@[expose] public section

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Classical Topology
namespace Paper3.FrozenShort
open Paper3.Lap Paper3.Cut Paper3.Thermo Paper3.Interp

def blockEta (M : ℕ) (e : ℝ) : ℝ := Real.sqrt ((M:ℝ)*e)+Real.sqrt (Real.sqrt e)

theorem own_blockEta_tendsto (m : ℕ) {b : ℕ→ℝ}
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun p=>blockEta (m+1) (b p)) atTop (𝓝 0) := by
  have hr : Tendsto (fun p=>Real.sqrt (b p)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hb
  have hd : Tendsto (fun p=>((m+1:ℕ):ℝ)*b p) atTop (𝓝 0) := by
    simpa using hb.const_mul (((m+1:ℕ):ℝ))
  have hd' : Tendsto (fun p=>Real.sqrt (((m+1:ℕ):ℝ)*b p)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hd
  have hs : Tendsto (fun p=>Real.sqrt (Real.sqrt (b p))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hr
  simpa [blockEta] using hd'.add hs

theorem small_blockEta (m : ℕ) {b : ℕ→ℝ} (hb : Tendsto b atTop (𝓝 0)) :
    ∀ᶠ p in atTop, ((m+1:ℕ):ℝ)*Real.sqrt (b p)≤1/2 ∧ blockEta (m+1) (b p)≤1 := by
  have hr : Tendsto (fun p=>Real.sqrt (b p)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hb
  have hs : Tendsto (fun p=>((m+1:ℕ):ℝ)*Real.sqrt (b p)) atTop (𝓝 0) := by
    simpa using hr.const_mul (((m+1:ℕ):ℝ))
  filter_upwards [hs.eventually_le_const (show 0<(1:ℝ)/2 by norm_num),
    (own_blockEta_tendsto m hb).eventually_le_const (show 0<(1:ℝ) by norm_num)] with p hp hq
  exact ⟨hp,hq⟩

/-- Exact last-node assembly: the single external family is the actual shorter-circle
    fractional coefficient, not any pressure, gluing, phase, or selection surrogate. -/
theorem frozen_upper_assemble {β Γ : ℝ} (hβ : 2*a<β) (hΓ : 0≤Γ)
    (hstrict : free β Γ<rem β)
    (hPhysical : ∀ (p m : ℕ) {δ b : ℝ}, 0<δ → 2≤m+1 → 0<b →
      ((m+1:ℕ):ℝ)*Real.sqrt b≤1/2 → blockEta (m+1) b≤1 →
      cropUpper (((m:ℝ)+1)*δ) Γ b b p≤
        (((m+1:ℕ):ℝ)/2-1)*Real.log 2 + (((m+1:ℕ):ℝ)/2)*
          cropUpper (2*δ) Γ (2*b) (2*blockEta (m+1) b-(blockEta (m+1) b)^2) p)
    (hshort : ∀ {L : ℝ}, 2*a<L → L<4*a → ∀ d e : ℕ→ℝ,
      (∀ p,0≤d p) → (∀ p,0≤e p) → Tendsto d atTop (𝓝 0) → Tendsto e atTop (𝓝 0) →
      ∀ ε : ℝ, 0<ε → ∀ᶠ p : ℕ in atTop,
        (p:ℝ)*(cropUpper L Γ (d p) (e p) p-(L*a-Real.log 2))≤frozen1 L Γ+ε) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ p : ℕ in atTop,
      (p:ℝ)*(Paper3.upper β Γ p-(β*a-Real.log 2))≤frozen1 β Γ+ε ∧
      (p:ℝ)*(limsup (fun n=>Paper3.Distinct.pressure n p β Γ) atTop-(β*a-Real.log 2))≤frozen1 β Γ+ε := by
  have hβ0 : 0<β := by linarith [a_pos]
  obtain ⟨M,_,hM,hLo,hHi,hML⟩ := FrozenUpper.shorter_circle a_pos hβ
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show M≠0 by omega)
  let δ := β/((m+1:ℕ):ℝ)
  let L := 2*δ
  have hd : 0<δ := by unfold δ; positivity
  have hcal : ((m:ℝ)+1)*δ=β := by
    unfold δ
    push_cast
    field_simp
  have hLo' : 2*a<L := hLo
  have hHi' : L<4*a := hHi
  obtain ⟨b,hb,hS⟩ := FrozenUpper.physical_feature_localization hβ hΓ hstrict
  have hbpos (p : ℕ) : 0<b p := (hb.2.2 p).1
  have hb0 := hb.2.1
  let d (p : ℕ) := 2*b p
  let η (p : ℕ) := blockEta (m+1) (b p)
  let e (p : ℕ) := max 0 (2*η p-(η p)^2)
  have hη0 : Tendsto η atTop (𝓝 0) := own_blockEta_tendsto m hb0
  have hd0 : Tendsto d atTop (𝓝 0) := by simpa [d] using hb0.const_mul (2:ℝ)
  have he0 : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_const_nhds (x:=(0:ℝ))).max
      ((hη0.const_mul (2:ℝ)).sub (hη0.pow 2))
  have hjoin : ∀ᶠ p in atTop, Paper3.upper β Γ p≤
      (((m+1:ℕ):ℝ)/2-1)*Real.log 2 + (((m+1:ℕ):ℝ)/2)*cropUpper L Γ (d p) (e p) p := by
    filter_upwards [hS,small_blockEta m hb0] with p hs hm
    obtain ⟨hh1,hh2⟩ := hm
    have hR := hPhysical p m hd hM (hbpos p) hh1 hh2
    have hη : 0≤η p := by unfold η blockEta; positivity
    have he' : e p=2*η p-(η p)^2 := by
      have hη' : η p≤1 := hh2
      exact max_eq_right (by nlinarith [mul_nonneg hη (sub_nonneg.mpr hη')])
    rw [hcal] at hR
    rw [he']
    exact (original_upper_le_closed_crop p hβ0 hΓ (hbpos p) hs).trans hR
  have H := FrozenUpper.transfer_upper_coefficient (L:=L) hM hML hjoin
    (hshort hLo' hHi' d e (fun p=>mul_nonneg (by norm_num) (hbpos p).le) (fun p=>le_max_left ..) hd0 he0)
  intro ε hε
  filter_upwards [H ε hε] with p hp
  rw [(Paper3.Distinct.envelopes p hβ0.le hΓ).2]
  exact ⟨hp,hp⟩

end Paper3.FrozenShort
#print axioms Paper3.FrozenShort.frozen_upper_assemble
