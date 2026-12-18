module

public import Paper3.QuenchedCost

@[expose] public section

noncomputable section
open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Paper3
namespace RestrictedAnnealed
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Paley--Zygmund at one half of the mean, for the actual clipped trace
rather than Pass4's special high-vertex count. -/
theorem half_mean_tail {W : Ω → ℝ} (hw : Measurable W) (hi : Integrable W μ)
    (hj : Integrable (fun x => (W x)^2) μ) (hmean : 0 < ∫ x, W x ∂μ) :
    (∫ x, W x ∂μ)^2 ≤ 4 * (∫ x, (W x)^2 ∂μ) *
      μ.real {x | (∫ y, W y ∂μ)/2 ≤ W x} := by
  let m := ∫ x, W x ∂μ
  let S := ∫ x, (W x)^2 ∂μ
  let E := {x | m/2 ≤ W x}
  have hEm : MeasurableSet E := measurableSet_le measurable_const hw
  have hS : m^2 ≤ S := by
    have h := integral_mono ((hi.const_mul (2*m)).sub (integrable_const (m^2))) hj
      (fun x => by dsimp; nlinarith [sq_nonneg (W x-m)])
    simp only [Pi.sub_apply] at h
    rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at h
    dsimp only [S]
    change (2*m)*m - m^2 ≤ _ at h
    nlinarith
  have hpos : 0 < S := (pow_pos hmean 2).trans_le hS
  let k := 2*S/m
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have ha : Integrable (fun x => k*m+(W x)^2) μ := (integrable_const _).add hj
  have he : Integrable (E.indicator (fun _ => k^2)) μ :=
    (integrable_const _).indicator hEm
  have hh := integral_mono (hi.const_mul (2*k)) (ha.add he) (by
    intro x
    simp only [Pi.add_apply]
    by_cases h : x ∈ E
    · rw [Set.indicator_of_mem h]
      nlinarith [mul_nonneg hk hmean.le,sq_nonneg (W x-k)]
    · rw [Set.indicator_of_notMem h]
      have hu : W x < m/2 := lt_of_not_ge h
      nlinarith [mul_le_mul_of_nonneg_left hu.le hk,sq_nonneg (W x-k)])
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul, integral_add ha he, integral_add (integrable_const _) hj,
    integral_const, probReal_univ, one_smul, integral_indicator_const _ hEm, smul_eq_mul] at hh
  change (2*k)*m ≤ k*m+S+μ.real E*k^2 at hh
  have hkm : k*m = 2*S := div_mul_cancel₀ _ hmean.ne'
  have h : S ≤ μ.real E*k^2 := by nlinarith
  have q : S*m^2 ≤ 4*S*(μ.real E)*S := by
    have q := mul_le_mul_of_nonneg_right h (sq_nonneg m)
    have heq : μ.real E*k^2*m^2 = 4*S*(μ.real E)*S := by
      calc
        _ = μ.real E * (k*m)^2 := by ring
        _ = _ := by rw [hkm]; ring
    rwa [heq] at q
  change m^2 ≤ 4*S*μ.real E
  apply le_of_mul_le_mul_right _ hpos
  nlinarith

/-- General Jensen ceiling for a positive restricted trace, with the same
sharp exponential normalization as the article. -/
theorem log_jensen_exp {Z : Ω → ℝ} (hZ : ∀ x, 0 < Z x) (hi : Integrable Z μ)
    (hl : Integrable (fun x => Real.log (Z x)) μ)
    {C : ℝ} (h : (∫ x, Z x ∂μ) ≤ Real.exp C) :
    (∫ x, Real.log (Z x) ∂μ) ≤ C := by
  have hpoint (x : Ω) : Real.log (Z x)+(1-C) ≤ Z x/Real.exp C := by
    have h := Real.add_one_le_exp (Real.log (Z x)-C)
    rw [Real.exp_sub,Real.exp_log (hZ x)] at h
    linarith
  have hp := integral_mono (hl.add (integrable_const (1-C))) (hi.div_const _) hpoint
  simp only [Pi.add_apply] at hp
  rw [integral_add hl (integrable_const _),integral_const,probReal_univ,one_smul,
    integral_div] at hp
  have hp := hp.trans ((div_le_one (Real.exp_pos C)).mpr h)
  linarith

variable {n p : ℕ}

/-- Chernoff for an arbitrary high-value event under the same centered MGF
as Pass4, instead of its hard-coded static high-vertex event. -/
theorem event_markov {F : Couplings n p → ℝ} {L b s : ℝ} (hf : High.centered F L)
    {E : Set (Couplings n p)} (he : ∀ g ∈ E, n*b ≤ F g) (hs : 0 ≤ s) :
    Real.exp (s*(n*b - ∫ g, F g ∂disorder n p)) * (disorder n p).real E ≤
      Real.exp (n*s^2*L^2/2) := by
  obtain ⟨hi,h⟩ := hf s
  refine le_trans ?_ ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun _ => (Real.exp_pos _).le)) hi (Real.exp (s*(n*b - ∫ g, F g ∂disorder n p)))).trans h)
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun g hg =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub (he g hg) le_rfl) hs)) (Real.exp_pos _).le

/-- An event at level A-o(1) with rate o(N) forces the fixed-parameter
quenched lower bound. Inter-volume independence and parity are unused. -/
theorem lower_of_subexponential_events {p : ℕ} {A L : ℝ}
    (F : ∀ n, Couplings n p → ℝ) (hf : ∀ n, 0 < n → High.centered (F n) L)
    (hE : ∀ u d : ℝ, 0 < u → 0 < d → ∀ᶠ n : ℕ in atTop,
      ∃ E : Set (Couplings n p), Real.exp (-(n*d)) ≤ (disorder n p).real E ∧
         ∀ g ∈ E, n*(A-u) ≤ F n g) :
    ∀ u : ℝ, 0 < u → ∀ᶠ n : ℕ in atTop, A-u < (∫ g, F n g ∂disorder n p)/n := by
  intro u hu
  let s := u/(1+L^2)
  have hs : 0 < s := by unfold s; positivity
  have hl : s*L^2 ≤ u := by
    unfold s
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  let d := s*u/8
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [eventually_gt_atTop 0, hE (u/8) d (by positivity) hd] with n hn hnE
  obtain ⟨E,hE,hEt⟩ := hnE
  have he := (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le).trans
    (event_markov (hf n hn) hEt hs.le)
  rw [← Real.exp_add, Real.exp_le_exp] at he
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [lt_div_iff₀ hn']
  apply lt_of_mul_lt_mul_left _ hs.le
  have hz := mul_le_mul_of_nonneg_left hl (show 0 ≤ (n:ℝ)*s by positivity)
  dsimp [d] at he
  nlinarith [mul_pos hn' (mul_pos hs hu)]

#print axioms half_mean_tail
#print axioms log_jensen_exp
#print axioms event_markov
#print axioms lower_of_subexponential_events
/-- A fixed exponential tolerance absorbs any finite multiplicative factor. -/
theorem exp_absorbs (d : ℝ) (hd : 0 < d) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C ≤ Real.exp (n*d) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (C/d)] with n hn
  have h := (div_le_iff₀ hd).mp hn
  linarith [Real.add_one_le_exp ((n:ℝ)*d)]

/-- Parity-free, fixed-order volume transfer from two annealed moments.
W may be clipped for the lower bound. Only the unclipped log is centered. -/
theorem restricted_volume_of_moments {p : ℕ} {A L : ℝ}
    (W Z : ∀ n, Couplings n p → ℝ)
    (hw : ∀ᶠ n : ℕ in atTop, Measurable (W n) ∧ Integrable (W n) (disorder n p) ∧
      Integrable (fun g => (W n g)^2) (disorder n p) ∧ (∀ g, W n g ≤ Z n g))
    (hz : ∀ᶠ n : ℕ in atTop, (∀ g, 0 < Z n g) ∧ Integrable (Z n) (disorder n p) ∧
      Integrable (fun g => Real.log (Z n g)) (disorder n p))
    (hc : ∀ n, 0 < n → High.centered (fun g => Real.log (Z n g)) L)
    (hW : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      Real.exp (n*(A-δ)) ≤ ∫ g, W n g ∂disorder n p)
    (hW2 : ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      (∫ g, (W n g)^2 ∂disorder n p) ≤ Real.exp (n*(2*A+δ)))
    (hZ : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, (∫ g, Z n g ∂disorder n p) ≤ Real.exp (n*(A+δ))) :
    Tendsto (fun n : ℕ => (∫ g, Real.log (Z n g) ∂disorder n p)/n) atTop (𝓝 A) := by
  have hEv : ∀ u d : ℝ, 0 < u → 0 < d → ∀ᶠ n : ℕ in atTop,
      ∃ E : Set (Couplings n p), Real.exp (-(n*d)) ≤ (disorder n p).real E ∧
        ∀ g ∈ E, n*(A-u) ≤ Real.log (Z n g) := by
    intro u d hu hd
    let δ := min (u/2) (d/6)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    have hδu : δ ≤ u/2 := min_le_left _ _
    have hδd : δ ≤ d/6 := min_le_right _ _
    filter_upwards [hw,hW δ hδ,hW2 δ hδ,exp_absorbs (u/2) (by positivity) 2,
      exp_absorbs (d/2) (by positivity) 4] with n hw' hm hS h2 h4
    let m := ∫ g, W n g ∂disorder n p
    let E := {g | m/2 ≤ W n g}
    let r := (disorder n p).real E
    have hmpos : 0 < m := (Real.exp_pos _).trans_le hm
    have hr : 0 ≤ r := measureReal_nonneg
    have hp := half_mean_tail hw'.1 hw'.2.1 hw'.2.2.1 hmpos
    change m^2 ≤ 4*(∫ g, (W n g)^2 ∂disorder n p)*r at hp
    have hs2 := pow_le_pow_left₀ (Real.exp_pos _).le hm 2
    rw [← Real.exp_nat_mul] at hs2
    have hlow := hs2.trans (hp.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hS (by norm_num)) hr))
    have hfix : Real.exp (-(n*d)) * (4*Real.exp (n*(2*A+δ))) ≤
        Real.exp (2*(n*(A-δ))) := by
      calc
        _ = 4*Real.exp (-(n*d)+n*(2*A+δ)) := by rw [Real.exp_add]; ring
        _ ≤ Real.exp (n*(d/2))*Real.exp (-(n*d)+n*(2*A+δ)) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
        _ ≤ _ := by
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith [mul_le_mul_of_nonneg_left hδd (Nat.cast_nonneg (α := ℝ) n)]
    refine ⟨E, le_of_mul_le_mul_right (hfix.trans (by simpa only [mul_comm, Nat.cast_ofNat, r] using hlow))
      (by positivity), ?_⟩
    intro g hg
    have hm2 : Real.exp (n*(A-u)) ≤ m/2 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), mul_comm]
      calc
        _ ≤ Real.exp (n*(u/2))*Real.exp (n*(A-u)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
        _ ≤ Real.exp (n*(A-δ)) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          nlinarith [mul_le_mul_of_nonneg_left hδu (Nat.cast_nonneg (α := ℝ) n)]
        _ ≤ m := hm
    have hgg : Real.exp (n*(A-u)) ≤ Z n g := hm2.trans ((show m/2 ≤ W n g from hg).trans (hw'.2.2.2 g))
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hgg
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro y hy
    have ht := lower_of_subexponential_events (fun n g => Real.log (Z n g)) hc hEv (A-y) (by linarith)
    simpa using ht
  · intro y hy
    let δ := (y-A)/2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    filter_upwards [hz,hZ δ hδ,eventually_gt_atTop 0] with n hzi hZm hn
    have hmean := log_jensen_exp hzi.1 hzi.2.1 hzi.2.2 hZm
    have hpos : (0:ℝ)<n := by exact_mod_cast hn
    have hquot : (∫ g, Real.log (Z n g) ∂disorder n p)/n ≤ A+δ :=
      (div_le_iff₀ hpos).mpr (by rw [mul_comm (A+δ)]; exact hmean)
    exact hquot.trans_lt (by unfold δ; linarith)
#print axioms exp_absorbs
#print axioms restricted_volume_of_moments

/-- Restores the full ordered-word pressure and then the original
distinct-index Hamiltonian at the SAME fixed order, using the Pass4 bridges. -/
theorem full_volume_of_restricted {p : ℕ} {β Γ A : ℝ} (hβ : 0 ≤ β) (hΓ : 0 ≤ Γ)
    {R : ∀ n, Set (Paths n)} (hloc : Cut.SamePressure β Γ p R)
    (hr : Tendsto (fun n => Cut.restricted n p β Γ (R n)) atTop (𝓝 A)) :
    Tendsto (fun n => pressure n p β Γ) atTop (𝓝 A) ∧
    Tendsto (fun n => Distinct.pressure n p β Γ) atTop (𝓝 A) := by
  have ho : Tendsto (fun n => pressure n p β Γ) atTop (𝓝 A) := by
    unfold Cut.SamePressure at hloc
    simpa only [sub_sub_cancel,sub_zero] using hr.sub hloc
  exact ⟨ho, by simpa only [sub_sub_cancel,sub_zero] using ho.sub (Distinct.difference_zero p hβ hΓ)⟩

#print axioms full_volume_of_restricted

end RestrictedAnnealed
end Paper3
