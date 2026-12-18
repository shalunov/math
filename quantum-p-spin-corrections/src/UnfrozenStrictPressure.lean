module

public import Pass5Ceiling
public import UnfrozenOriginalLower
public import Paper3.Leading

@[expose] public section

noncomputable section
open Filter
open scoped Topology

namespace Paper3.UnfrozenUpper

/-- Source-normalized, two-sided first-coefficient estimate for both original
distinct-index thermodynamic envelopes. No fixed-order existence claim. -/
theorem strict_unfrozen_distinct_squeeze {L Γ : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    (hc : Paper3.free L Γ < Paper3.rem L) (hm : L < 2*Paper3.a)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ p : ℕ in atTop,
      Γ^2-ε ≤ (p:ℝ)*(liminf (fun n => Paper3.Distinct.pressure n p L Γ) atTop-L^2/4) ∧
      (p:ℝ)*(liminf (fun n => Paper3.Distinct.pressure n p L Γ) atTop-L^2/4) ≤
        (p:ℝ)*(limsup (fun n => Paper3.Distinct.pressure n p L Γ) atTop-L^2/4) ∧
      (p:ℝ)*(limsup (fun n => Paper3.Distinct.pressure n p L Γ) atTop-L^2/4) ≤ Γ^2+ε := by
  filter_upwards [Paper3.UnfrozenLower.strictOriginalLower_gamma_sq hL hΓ hm ε hε,
    pass5_strict_classical_upper hL hΓ hc ε hε] with p hlo hup
  refine ⟨hlo,?_,hup.2⟩
  rw [(Paper3.Distinct.envelopes p hL.le hΓ).1,(Paper3.Distinct.envelopes p hL.le hΓ).2]
  have H : Paper3.lower L Γ p ≤ Paper3.upper L Γ p :=
    liminf_le_limsup (Paper3.Thermo.pressure_bounds p hL.le hΓ).1
      (Paper3.Thermo.pressure_bounds p hL.le hΓ).2
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right H _) (Nat.cast_nonneg p)

/-- Exact strict-classical-unfrozen coefficient clause in
`Paper3.StrictThermalPressure`, for any pointwise envelope selector. -/
theorem strict_unfrozen_envelopes_exact {L Γ : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    (Ψ : ℕ → ℝ) (hΨ : ∀ p, Ψ p = Paper3.lower L Γ p ∨ Ψ p = Paper3.upper L Γ p)
    (hc : Paper3.free L Γ < Paper3.rem L) (hm : L < 2*Paper3.a) :
    Tendsto (fun p : ℕ => (p:ℝ)*(Ψ p-L^2/4)) atTop (𝓝 (Γ^2)) := by
  have hs (ε : ℝ) (hε : 0<ε) : ∀ᶠ p : ℕ in atTop,
      Γ^2-ε ≤ (p:ℝ)*(Ψ p-L^2/4) ∧ (p:ℝ)*(Ψ p-L^2/4) ≤ Γ^2+ε := by
    filter_upwards [strict_unfrozen_distinct_squeeze hL hΓ hc hm ε hε] with p h
    rw [(Paper3.Distinct.envelopes p hL.le hΓ).1,(Paper3.Distinct.envelopes p hL.le hΓ).2] at h
    rcases hΨ p with hl | hu
    · rw [hl]
      exact ⟨h.1,h.2.1.trans h.2.2⟩
    · rw [hu]
      exact ⟨h.1.trans h.2.1,h.2.2⟩
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [hs ((Γ^2-b)/2) (by linarith)] with p hp
    linarith [hp.1]
  · intro b hb
    filter_upwards [hs ((b-Γ^2)/2) (by linarith)] with p hp
    linarith [hp.2]

/-- Same theorem for either physical distinct-index envelope independently,
or for a selector allowed to switch between them as the order varies. -/
theorem strict_unfrozen_distinct_envelopes_exact {L Γ : ℝ} (hL : 0<L) (hΓ : 0≤Γ)
    (Ψ : ℕ → ℝ) (hΨ : ∀ p,
      Ψ p = liminf (fun n => Paper3.Distinct.pressure n p L Γ) atTop ∨
      Ψ p = limsup (fun n => Paper3.Distinct.pressure n p L Γ) atTop)
    (hc : Paper3.free L Γ < Paper3.rem L) (hm : L < 2*Paper3.a) :
    Tendsto (fun p : ℕ => (p:ℝ)*(Ψ p-L^2/4)) atTop (𝓝 (Γ^2)) := by
  apply strict_unfrozen_envelopes_exact hL hΓ Ψ _ hc hm
  intro p
  simpa only [(Paper3.Distinct.envelopes p hL.le hΓ).1,
    (Paper3.Distinct.envelopes p hL.le hΓ).2] using hΨ p

end Paper3.UnfrozenUpper

#print axioms Paper3.UnfrozenUpper.strict_unfrozen_distinct_squeeze
#print axioms Paper3.UnfrozenUpper.strict_unfrozen_envelopes_exact
#print axioms Paper3.UnfrozenUpper.strict_unfrozen_distinct_envelopes_exact
