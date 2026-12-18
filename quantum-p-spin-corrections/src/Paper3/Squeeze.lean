module

public import Paper3.FiniteMax
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset
namespace Paper3.Thermo
open Interp
variable {n p : ℕ} {L Γ : ℝ}
variable {ι : Type} [Fintype ι] [Nonempty ι] {s ε : ℝ} {a : ι → Loop → ℝ}

theorem cover_point (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) (ha : Cover p L Γ ε a)
    (hn : 0 < n) (g : Couplings n p) :
    ∃ i, Real.log (Paper3.Z L Γ g) ≤
      (n*(lower L Γ p+ε) + Real.log (Fintype.card ι)) +
      (logC (tilt (bare L Γ) (a i)) n p L g - correctedLog (tilt (bare L Γ) (a i)) p L n) := by
  have := bare_fin hL hΓ
  let f (i : ι) := correctedZ (law (tilt (bare L Γ) (a i)) n) L g
  obtain ⟨i,_,hi⟩ := exists_max_image univ f univ_nonempty
  have := tilt_fin (bare L Γ) (ha.1 i).1
  have hf : 0 < f i := corrected_pos _ (law_pos _ (tilt_pos _ (bare_pos hL hΓ) (ha.1 i).1) n) hL g
  have hu := (cover_Z hL hΓ ha hn g).trans
    (mul_le_mul_of_nonneg_left (sum_le_card_nsmul univ f (f i) hi) (Real.exp_pos _).le)
  rw [card_univ,nsmul_eq_mul] at hu
  have hh := Real.log_le_log (Z_pos _ _ _) hu
  rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp,
    Real.log_mul (by positivity) hf.ne'] at hh
  refine ⟨i,hh.trans ?_⟩
  change _ ≤ _ + (Real.log (f i) - _)
  linarith [(ha.1 i).2 n hn]

theorem cover_bound (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) (ha : Cover p L Γ ε a)
    (hn : 0 < n) (hs : 0 < s) :
    s*(n*pressure n p L Γ - (n*(lower L Γ p+ε) + Real.log (Fintype.card ι))) ≤
      n*s^2*L^2/2 + Real.log (Fintype.card ι) := by
  have := bare_fin hL hΓ
  unfold pressure
  rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  apply finite_max (log_integrable n p L Γ)
    (fun i g => logC (tilt (bare L Γ) (a i)) n p L g - correctedLog (tilt (bare L Γ) (a i)) p L n)
    _ _ hs _ (cover_point hL hΓ ha hn)
  intro i
  have := tilt_fin (bare L Γ) (ha.1 i).1
  exact centered_C _ (tilt_pos _ (bare_pos hL hΓ) (ha.1 i).1) hn p hL s

theorem cover_upper (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) (ha : Cover p L Γ ε a) :
    upper L Γ p ≤ lower L Γ p + ε := by
  apply le_of_forall_pos_le_add
  intro δ hd
  let s := δ / (1+L^2)
  have hs : 0 < s := by unfold s; positivity
  have hh : s*L^2 < δ := by
    have he : s * (1+L^2) = δ := div_mul_cancel₀ _ (by positivity)
    linarith
  let c := Real.log (Fintype.card ι)
  have ht : Tendsto (fun n : ℕ => ((1+s)*c) / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply limsup_le_of_le (pressure_bounds p hL hΓ).2.isCoboundedUnder_le
  filter_upwards [eventually_gt_atTop 0,ht.eventually_lt_const (by positivity : 0 < s*δ/2)]
    with n hn h
  rw [div_lt_iff₀ (by positivity : (0:ℝ)<n)] at h
  have h' := cover_bound hL hΓ ha hn hs
  apply le_of_mul_le_mul_left _ (show 0 < s*n by positivity)
  unfold c at h
  linarith [mul_lt_mul_of_pos_left hh (show 0 < s*n by positivity)]

theorem volume_of_covers (hL : 0 ≤ L) (hΓ : 0 ≤ Γ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (a : ι → Loop → ℝ),
      Cover p L Γ ε a) : volumeLimit L Γ p := by
  obtain ⟨h₁,h₂⟩ := pressure_bounds p hL hΓ
  have hu : upper L Γ p ≤ lower L Γ p := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨ι,hi,hne,a,ha⟩ := h ε hε
    exact cover_upper hL hΓ ha
  exact ⟨lower L Γ p,tendsto_of_liminf_eq_limsup rfl
    (hu.antisymm (liminf_le_limsup h₁ h₂)) h₁ h₂⟩
end Paper3.Thermo
