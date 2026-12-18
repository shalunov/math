module

public import Paper3.Tilt
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset
namespace Paper3.Thermo
open Interp
variable {n p : ℕ} {L Γ : ℝ}
variable {a : Loop → ℝ}

theorem bare_fin (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) : IsFiniteMeasure (bare L Γ) :=
  ⟨by rw [bare_mass hL hΓ]; exact ENNReal.ofReal_lt_top⟩
theorem bare_real (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) : (bare L Γ).real Set.univ = Real.cosh (L*Γ) := by
  rw [Measure.real,bare_mass hL hΓ,ENNReal.toReal_ofReal (Real.cosh_pos _).le]
theorem bare_pos (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) : 0 < (bare L Γ).real Set.univ := by
  rw [bare_real hL hΓ]; exact Real.cosh_pos _

theorem tilted_int (ν : Measure Loop) [IsFiniteMeasure ν] (ha : B a)
    (hL : 0 ≤ L) (g : Couplings n p) :
    Integrable (fun w => Real.exp (action L g w - actionCov p L w w/2 + total a w)) (law ν n) := by
  have h := (Y_B (field_B n p hL) (fun _ => 1) g).sub ((total_B ha n).cm (-1))
  simp only [field_Y,neg_one_mul,sub_neg_eq_add] at h
  exact h.es.int _

def Minor (p : ℕ) (L : ℝ) (a : Loop → ℝ) :=
  ∀ (n : ℕ), 0 < n → ∀ w : Paths n, total a w ≤ actionCov p L w w / 2

theorem minor_trace (ha : B a) (hm : Minor p L a) (hL : 0 ≤ L) (hΓ : 0 ≤ Γ)
    (hn : 0 < n) (g : Couplings n p) :
    correctedZ (law (tilt (bare L Γ) a) n) L g ≤ Paper3.Z L Γ g := by
  have := bare_fin hL hΓ
  rw [tilted_trace _ ha,feynman_kac g hL hΓ]
  apply integral_mono (tilted_int _ ha hL _) (trace_leaf _ _ hL)
  intro w
  exact Real.exp_le_exp.mpr (by linarith [hm n hn w])

theorem pressure_bounds (p : ℕ) (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    IsBoundedUnder (· ≤ ·) atTop (fun n => pressure n p L Γ) ∧
    IsBoundedUnder (· ≥ ·) atTop (fun n => pressure n p L Γ) := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := pressure_bounded p hL hΓ
  exact ⟨⟨a,eventually_map.mpr (Eventually.of_forall fun n => ha ⟨n,rfl⟩)⟩,
    ⟨b,eventually_map.mpr (Eventually.of_forall fun n => hb ⟨n,rfl⟩)⟩⟩

theorem free_lower (p : ℕ) (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) :
    free L Γ ≤ lower L Γ p :=
  le_liminf_of_le (pressure_bounds p hL hΓ).1.isCoboundedUnder_ge
    ((eventually_gt_atTop 0).mono fun _ hn => pressure_free_lower hn p hL hΓ)

theorem minor_mean (ha : B a) (hm : Minor p L a) (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) (hn : 0 < n) :
    correctedLog (tilt (bare L Γ) a) p L n / n ≤ pressure n p L Γ := by
  have := bare_fin hL hΓ
  have := tilt_fin (bare L Γ) ha
  have hh := law_pos _ (tilt_pos _ (bare_pos hL hΓ) ha) n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact integral_mono (corrected_log_int _ hh p hL) (log_integrable n p L Γ) fun g =>
    Real.log_le_log (corrected_pos _ hh hL _) (minor_trace ha hm hL hΓ hn g)

def Safe (p : ℕ) (L Γ : ℝ) (a : Loop → ℝ) :=
  B a ∧ ∀ n : ℕ, 0 < n → correctedLog (tilt (bare L Γ) a) p L n ≤ n * lower L Γ p

theorem minor_safe (hp : 2 ≤ p) (he : Even p) (hL : 0 < L) (hΓ : 0 ≤ Γ)
    (ha : B a) (hm : Minor p L a) : Safe p L Γ a := by
  have := bare_fin hL.le hΓ
  have := tilt_fin (bare L Γ) ha
  obtain ⟨b,hb,hb',_⟩ := corrected_limit _ (tilt_pos _ (bare_pos hL.le hΓ) ha) hp he hL
  have hh : b ≤ lower L Γ p := by
    rw [← hb.liminf_eq]
    exact liminf_le_liminf ((eventually_gt_atTop 0).mono fun _ hn => minor_mean ha hm hL.le hΓ hn)
      (by exact ⟨b-1,hb.eventually (le_mem_nhds (by linarith))⟩)
      (pressure_bounds p hL.le hΓ).1.isCoboundedUnder_ge
  refine ⟨ha,fun n hn => ?_⟩
  rw [mul_comm,← div_le_iff₀ (by positivity : (0:ℝ)<n)]
  exact (hb' n hn).trans hh

theorem cheap_safe (p : ℕ) (hL : 0 ≤ L) (hΓ : 0 ≤ Γ) (ha : B a)
    (hm : Interp.Z (bare L Γ) a ≤ Real.cosh (L*Γ)) : Safe p L Γ a := by
  have := bare_fin hL hΓ
  have := tilt_fin (bare L Γ) ha
  have hh := tilt_pos _ (bare_pos hL hΓ) ha
  rw [← tilt_mass _ ha] at hm
  exact ⟨ha,fun n _ => (corrected_ceiling _ hh n p hL).trans
    (mul_le_mul_of_nonneg_left ((Real.log_le_log hh hm).trans (free_lower p hL hΓ))
      (Nat.cast_nonneg n))⟩
end Paper3.Thermo
