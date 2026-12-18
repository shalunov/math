module

public import FrozenEnvelope
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section

noncomputable section
open Filter Topology
namespace Paper3.FrozenTrial

theorem scaled_edge_error_zero : Tendsto (fun p : ℕ => (p:ℝ)*High.err p) atTop (𝓝 0) := by
  let r := Real.exp (-(2*High.c))
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (by linarith [High.c_pos])
  have he (p : ℕ) : High.err p = r^p := by
    unfold High.err r
    rw [← Real.exp_nat_mul]; congr 1; ring
  simp_rw [he]
  exact tendsto_self_mul_const_pow_of_abs_lt_one (by rwa [abs_of_nonneg hr])

theorem small_mixing (Γ : ℝ) :
    ∀ᶠ p : ℕ in atTop, (Γ/(2*a*p))^2 ≤ 1/2 := by
  have H : Tendsto (fun p : ℕ => (Γ/(2*a))/(p:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have H' := (H.pow 2).eventually_lt_const (by norm_num : (0:ℝ)^2 < 1/2)
  filter_upwards [H'] with p hp
  simpa only [div_div] using hp.le

theorem explicit_frozen_lower (β Γ : ℝ) (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) :
    ∀ᶠ p : ℕ in atTop,
      β*(a + Γ^2/(2*a*p) - Γ^4/(4*a^3*(p:ℝ)^3) - 2*High.err p/a)
        - Real.log 2 ≤ lower β Γ p := by
  filter_upwards [High.ready,small_mixing Γ,eventually_gt_atTop 0] with p hp hsmall hp0
  let m := (Γ/(2*a*p))^2
  have hm0 : 0 ≤ m := sq_nonneg _
  have h2 : m ≤ 1/2 := hsmall
  have hbase : 0 ≤ 1-2*m := by linarith
  have hfac := pow_nonneg hbase p
  have hfac' : (1-2*m)^p ≤ 1 := pow_le_one₀ hbase (by linarith)
  have hed := hp.close
  have hg := original_lower_guard (hp.exact hed.1.le le_rfl) hed.1.le hβ hΓ
    (m:=m) ⟨hm0,by linarith⟩ (mul_nonneg hβ hfac)
  have hcost : (a-High.edge p)*(1-2*m)^p ≤ 2*High.err p / a := by
    exact (mul_le_mul_of_nonneg_left hfac' hed.2.1.le).trans (by simpa using hed.2.2)
  have hopt := optimized_lower p hp0 a_pos hΓ hsmall
  change _ ≤ a*(1-2*m)^p + 2*Γ*Real.sqrt (m*(1-m)) at hopt
  have hnet : a + Γ^2/(2*a*p) - Γ^4/(4*a^3*(p:ℝ)^3) - 2*High.err p/a ≤
      (1-2*m)^p*High.edge p + Γ*(2*Real.sqrt (m*(1-m))) := by nlinarith only [hopt,hcost]
  calc
    _ ≤ β*((1-2*m)^p*High.edge p+Γ*(2*Real.sqrt (m*(1-m))))-Real.log 2 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hnet hβ) _
    _ = β*(1-2*m)^p*High.edge p + β*Γ*(2*Real.sqrt (m*(1-m)))-Real.log 2 := by ring
    _ ≤ _ := hg

theorem frozen_lower_coefficient (β Γ : ℝ) (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop,
      frozen1 β Γ - ε ≤ (p:ℝ) * (lower β Γ p - (β*a - Real.log 2)) := by
  let C := β*Γ^4/(4*a^3)
  have h₁ : Tendsto (fun p : ℕ => (1:ℝ)/(p:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun p : ℕ => C*(1/(p:ℝ))^2+(2*β/a)*((p:ℝ)*High.err p)) atTop (𝓝 0) := by
    simpa using ((h₁.pow 2).const_mul C).add (scaled_edge_error_zero.const_mul (2*β/a))
  filter_upwards [explicit_frozen_lower β Γ hβ hΓ,hz.eventually_lt_const hε,eventually_gt_atTop 0] with p hh he hp
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hscaled := mul_le_mul_of_nonneg_left (sub_le_sub_right hh (β*a-Real.log 2)) hp'.le
  apply le_trans _ hscaled
  have hi : (p:ℝ)*(β*(a+Γ^2/(2*a*p)-Γ^4/(4*a^3*(p:ℝ)^3)-2*High.err p/a)-Real.log 2-(β*a-Real.log 2)) =
      frozen1 β Γ - (C*(1/(p:ℝ))^2+(2*β/a)*((p:ℝ)*High.err p)) := by
    unfold frozen1 C
    field_simp [a_pos.ne',hp'.ne']; ring
  rw [hi]
  exact sub_le_sub_left he.le _
#print axioms explicit_frozen_lower
#print axioms frozen_lower_coefficient

/-- Either envelope, even if they do not coincide at a fixed odd p. -/
theorem either_envelope_lower_coefficient (β Γ : ℝ) (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ)
    (Φ : ℕ → ℝ) (hΦ : ∀ p, Φ p = lower β Γ p ∨ Φ p = upper β Γ p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℕ in atTop,
      frozen1 β Γ - ε ≤ (p:ℝ) * (Φ p - (β*a - Real.log 2)) := by
  filter_upwards [frozen_lower_coefficient β Γ hβ hΓ hε] with p hp
  rcases hΦ p with h | h
  · rwa [h]
  · rw [h]
    have he : lower β Γ p ≤ upper β Γ p :=
      liminf_le_limsup (Thermo.pressure_bounds p hβ hΓ).1 (Thermo.pressure_bounds p hβ hΓ).2
    exact hp.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right he _) (Nat.cast_nonneg p))
#print axioms either_envelope_lower_coefficient
end Paper3.FrozenTrial
