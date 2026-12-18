module

public import MomentUpper

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace Paper3.UnfrozenUpper

theorem occMoment_pos {L Γ gamma : ℝ} (hL : 0≤L) (hΓ : 0≤Γ) (hγ : 0≤gamma)
    (B : Set ℝ) : 0<occMoment L Γ gamma B := by
  let C := Icc (0:ℝ) L \ B
  let ell := volume.real C
  let μ := Paper3.bare L Γ
  have hm : μ univ = ENNReal.ofReal (Real.cosh (L*Γ)) := Paper3.bare_mass hL hΓ
  haveI : IsFiniteMeasure μ := ⟨by rw [hm]; exact ENNReal.ofReal_lt_top⟩
  haveI : NeZero μ := ⟨fun h => by
    have hpos : 0<ENNReal.ofReal (Real.cosh (L*Γ)) := by positivity
    rw [h] at hm
    change (0:ℝ≥0∞) = _ at hm
    exact hpos.ne' hm.symm⟩
  change 0 < ∫ ω, Real.exp (-gamma*occFold C ω*(ell-occFold C ω)) ∂μ
  apply integral_exp_pos
  apply Integrable.of_bound (C:=1)
  · have hF : Measurable (occFold C) := (occ_meas _ _).min (occ_meas _ _)
    exact ((measurable_const.mul hF).mul (measurable_const.sub hF)).exp.aestronglyMeasurable
  · apply Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
    have h := occFold_bounds (C:=C) (L:=L) sdiff_subset ω
    have he : 0≤ell := measureReal_nonneg
    have hd : 0≤ell-occFold C ω := by dsimp [ell] at *; linarith [h.2]
    nlinarith [mul_nonneg (mul_nonneg hγ h.1) hd]

theorem exp_scaled_atTop (d : ℝ) (hd : 0<d) :
    Tendsto (fun p : ℕ => (p:ℝ)*Real.exp (-(p*d))) atTop (𝓝 0) := by
  have hn : Tendsto (fun p : ℕ => (p:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (hn.atTop_mul_const hd)
  have hh := h.div_const d
  simp only [zero_div] at hh
  exact hh.congr (fun p => by dsimp; rw [pow_one]; field_simp)

theorem exp_atTop_scaled (d : ℝ) (hd : 0<d) :
    Tendsto (fun p : ℕ => Real.exp (-(p*d))) atTop (𝓝 0) := by
  have hn : Tendsto (fun p : ℕ => (p:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (hn.atTop_mul_const hd)

/-- Any source near-maximizing objective bounded by the true
    pressure moment minus c·w has the stated scaled upper envelope.
    It requires no convergence rate of the removed widths. -/
theorem physical_moment_eventual {L Γ a delta c eps : ℝ}
    (hL : 0<L) (hΓ : 0≤Γ) (ha : 0<a) (hd : 0<delta) (hd' : delta<1)
    (hc : 0<c) (hε : 0<eps) (B : ℕ → Set ℝ)
    (hB : ∀ p, MeasurableSet (B p)) (hBL : ∀ p, B p⊆Icc 0 L)
    (hw : Tendsto (fun p => volume.real (B p)) atTop (𝓝 0))
    (q : ℕ → ℝ)
    (hq : ∀ᶠ p : ℕ in atTop, q p≤Real.log (occMoment L Γ (p*a) (B p))-c*volume.real (B p)) :
    ∀ᶠ p : ℕ in atTop, (p:ℝ)*q p≤Γ^2/(a*(1-delta))+eps := by
  let A := 6*Γ^2*Real.cosh (L*Γ)
  let eta := min (L/2) (c/(4*(A+1)))
  have hA : 0≤A := by dsimp [A]; positivity
  have hη : 0<eta := by dsimp [eta]; positivity
  have hηL : eta<L := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hAeta : A*eta≤c/4 := by
    have h := (le_div_iff₀ (show 0<4*(A+1) by positivity)).mp (min_le_right (L/2) (c/(4*(A+1))))
    change eta*(4*(A+1))≤_ at h
    nlinarith
  let b₀ := a*(1-delta)*L^2/4
  let b₁ := a*delta*L^2/8
  let b₂ := a*eta*L/8
  have hb₀ : 0<b₀ := by dsimp [b₀]; positivity
  have hb₁ : 0<b₁ := by dsimp [b₁]; positivity
  have hb₂ : 0<b₂ := by dsimp [b₂]; positivity
  have hK := (exp_atTop_scaled b₂ hb₂).const_mul (Γ*Real.sinh (L*Γ))
  simp only [mul_zero] at hK
  have htail := (exp_scaled_atTop b₀ hb₀).add
    ((exp_scaled_atTop b₁ hb₁).const_mul (Real.cosh (L*Γ)))
  simp only [mul_zero,add_zero] at htail
  filter_upwards [hq, hw.eventually_lt_const (show 0<eta/2 by positivity),
    hw.eventually_lt_const (show 0<L/2 by positivity),
    hK.eventually_lt_const (show 0<c/2 by positivity), htail.eventually_lt_const hε,
    eventually_ge_atTop (1:ℕ)] with p hq' hw' hwL hK' ht hp'
  have hp : 0<(p:ℝ) := by exact_mod_cast (by omega : 0<p)
  have hbudget : Γ^2*(6*eta)*Real.cosh (L*Γ) +
        Γ*Real.sinh (L*Γ)*Real.exp (-(p*(a*eta*L/8))) ≤ c := by
    dsimp only [A] at hAeta
    change Γ*Real.sinh (L*Γ)*Real.exp (-((p:ℝ)*b₂)) < c/2 at hK'
    dsimp only [b₂] at hK'
    nlinarith
  have hbound := hq'.trans (physical_log_upper hL hΓ hp ha hd hd' hη hηL
    (hB p) (hBL p) hwL.le hw'.le hbudget (occMoment_pos hL.le hΓ (by positivity) (B p)))
  have hb := mul_le_mul_of_nonneg_left hbound hp.le
  have hl : (p:ℝ)*(Γ^2/(p*a*(1-delta))) = Γ^2/(a*(1-delta)) := by
    have hdelta : 0<1-delta := by linarith
    field_simp
  rw [mul_add,mul_add,hl] at hb
  change (p:ℝ)*Real.exp (-(p*b₀)) + Real.cosh (L*Γ)*((p:ℝ)*Real.exp (-(p*b₁))) < eps at ht
  dsimp only [b₀,b₁] at ht
  nlinarith

end Paper3.UnfrozenUpper
