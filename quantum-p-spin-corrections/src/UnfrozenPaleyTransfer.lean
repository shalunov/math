module

public import UnfrozenGaussianClip
public import Paper3.Envelopes
public import Paper3.FiniteTypical

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Finset
open scoped ENNReal Topology BigOperators
namespace Paper3.UnfrozenLower

def momentPoly (n : ℕ) : ℝ := ((n:ℝ)+1)*(2*(n:ℝ)+1)^2

theorem momentPoly_pos (n : ℕ) : 0 < momentPoly n := by unfold momentPoly; positivity

/-- An explicit Paley–Zygmund probability from first moment ≥1/2 and second moment ≤C. -/
theorem paley_quarter {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (W : Ω → ℝ) (hW : Measurable W) (hi : Integrable W μ)
    (hj : Integrable (fun x => (W x)^2) μ)
    (h₁ : 1/2 ≤ ∫ x, W x ∂μ) {C : ℝ} (hC : 0 < C)
    (h₂ : (∫ x, (W x)^2 ∂μ) ≤ C) :
    1/(16*C) ≤ μ.real {x | 1/4 ≤ W x} := by
  let A := {x | (1:ℝ)/4 ≤ W x}
  have hA : MeasurableSet A := measurableSet_le measurable_const hW
  let k := 4*C
  have hk : 0 ≤ k := by unfold k; positivity
  have hj' : Integrable (fun x => k/2 + (W x)^2) μ := (integrable_const _).add hj
  have hu : Integrable (A.indicator (fun _ => k^2)) μ := (integrable_const _).indicator hA
  have hh := integral_mono (hi.const_mul (2*k)) (hj'.add hu) (fun x => by
    change (2*k)*W x ≤ k/2+(W x)^2+A.indicator (fun _ => k^2) x
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      nlinarith [sq_nonneg (W x-k)]
    · rw [Set.indicator_of_notMem hx,add_zero]
      have hx' : W x ≤ 1/4 := (lt_of_not_ge hx).le
      nlinarith [mul_le_mul_of_nonneg_left hx' hk,sq_nonneg (W x)])
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add hj' hu,integral_add (integrable_const _) hj,
    integral_const,probReal_univ,one_smul,integral_indicator_const _ hA,smul_eq_mul] at hh
  have h : C ≤ μ.real A * (4*C)^2 := by
    have hh' := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*k by positivity)
    dsimp [k] at hh hh'
    linarith
  change 1/(16*C) ≤ μ.real A
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hC
  nlinarith

theorem momentPoly_decays {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(n:ℝ)*e) < 1/(16*momentPoly n) := by
  have hp := High.polynomial (show 0 < e/6 by positivity)
  have ht : Tendsto (fun n : ℕ => Real.exp ((n:ℝ)*(e/2))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  filter_upwards [eventually_gt_atTop 0,hp,ht.eventually (eventually_ge_atTop (65:ℝ))] with n hn h₁ h₂
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h₃ : 16*momentPoly n ≤ 64*((n:ℝ)+1)^3 := by
    unfold momentPoly
    have hsq := pow_le_pow_left₀ (show 0 ≤ 2*(n:ℝ)+1 by positivity)
      (show 2*(n:ℝ)+1 ≤ 2*((n:ℝ)+1) by linarith) 2
    nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ (n:ℝ)+1 by positivity)]
  have h₄ : ((n:ℝ)+1)^3 ≤ Real.exp ((n:ℝ)*(e/2)) := by
    have h := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)+1 by positivity) h₁ 3
    rw [← Real.exp_nat_mul] at h
    norm_num only [Nat.cast_ofNat] at h
    rw [show (3:ℝ)*((n:ℝ)*(e/6)) = (n:ℝ)*(e/2) by ring] at h
    exact h
  have helim := Real.exp_pos ((n:ℝ)*e)
  rw [lt_div_iff₀ (mul_pos (by norm_num) (momentPoly_pos n))]
  rw [show -(n:ℝ)*e = -((n:ℝ)*e) by ring,Real.exp_neg]
  apply (inv_mul_lt_iff₀ helim).2
  simp only [mul_one]
  exact (by
    refine h₃.trans_lt ?_
    refine (mul_le_mul_of_nonneg_left h₄ (by norm_num)).trans_lt ?_
    rw [show (n:ℝ)*e = (n:ℝ)*(e/2)+(n:ℝ)*(e/2) by ring,Real.exp_add]
    exact mul_lt_mul_of_pos_right (by linarith [h₂]) (Real.exp_pos _))

/-- A verified witness-event to exact original physical lower pressure transfer at fixed p.
    It uses the inherited concentration bound, then the exact distinct-index transfer. -/
theorem quenched_event_to_original_pressure (p : ℕ) {L G B : ℝ}
    (hL : 0 < L) (hG : 0 ≤ G)
    (hEvent : ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      1/(16*momentPoly n) ≤ (disorder n p).real
        {g | B-ε ≤ Paper3.Cut.sample L G g}) :
    B ≤ liminf (fun n => Distinct.pressure n p L G) atTop := by
  rw [(Distinct.envelopes p hL.le hG).1]
  obtain ⟨hup,_⟩ := Thermo.pressure_bounds p hL.le hG
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [← sub_le_iff_le_add]
  apply le_liminf_of_le hup.isCoboundedUnder_ge
  filter_upwards [eventually_gt_atTop 0,hEvent (ε/2) (by positivity),
    momentPoly_decays (show 0 < (ε/2)^2/(2*L^2) by positivity)] with n hn he hp
  by_contra! h
  have hsub : {g : Couplings n p | B - ε/2 ≤ Paper3.Cut.sample L G g} ⊆
      {g | ε/2 ≤ (1:ℝ)*(Paper3.Cut.sample L G g-Paper3.pressure n p L G)} := by
    intro g hg
    change B-ε/2 ≤ Paper3.Cut.sample L G g at hg
    change ε/2 ≤ (1:ℝ)*(Paper3.Cut.sample L G g-Paper3.pressure n p L G)
    linarith
  have hu := Paper3.Cut.sample_tail hn p hL hG (show 0 < ε/2 by positivity)
    (e:=1) (by norm_num)
  have ht := he.trans ((measureReal_mono (μ:=disorder n p) hsub).trans hu)
  have hp' : Real.exp (-((n:ℝ)*((ε/2)^2/(2*L^2)))) < 1/(16*momentPoly n) := by
    simpa only [neg_mul] using hp
  exact not_lt_of_ge ht hp'

/-- Attach finite-moment integration and a checked pressure-dominating typical set at any fixed order. -/
theorem quenched_trial_to_original_pressure (p : ℕ) {L G B : ℝ}
    (hL : 0 < L) (hG : 0 ≤ G)
    (hF : ∀ ε > 0, ∃ W : ∀ n, Couplings n p → ℝ, ∀ᶠ n : ℕ in atTop,
      Measurable (W n) ∧ Integrable (W n) (disorder n p) ∧
      Integrable (fun g => (W n g)^2) (disorder n p) ∧
      1/2 ≤ (∫ g, W n g ∂disorder n p) ∧
      (∫ g, (W n g)^2 ∂disorder n p) ≤ momentPoly n ∧
      ∀ g, 1/4 ≤ W n g → B-ε ≤ Paper3.Cut.sample L G g) :
    B ≤ liminf (fun n => Distinct.pressure n p L G) atTop := by
  apply quenched_event_to_original_pressure p hL hG
  intro ε hε
  obtain ⟨W,hW⟩ := hF ε hε
  filter_upwards [hW] with n hn
  obtain ⟨hm,hi,hj,h₁,h₂,h₃⟩ := hn
  exact (paley_quarter (disorder n p) (W n) hm hi hj h₁
    (momentPoly_pos n) h₂).trans (measureReal_mono h₃)

#print axioms paley_quarter
#print axioms momentPoly_decays
#print axioms quenched_event_to_original_pressure
#print axioms quenched_trial_to_original_pressure
end Paper3.UnfrozenLower
