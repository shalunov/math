module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section

open Filter
open scoped Topology
noncomputable section
namespace Paper3.UnfrozenTwoFlip

def activeMass (p L G : ℝ) := G^2 * (1-Real.exp (-(p*L^2/2))) / p

theorem activeMass_bounds {p L : ℝ} (hp : 0 < p) (G : ℝ) :
    0 ≤ activeMass p L G ∧ activeMass p L G ≤ G^2 / p := by
  have h1 : Real.exp (-(p*L^2/2)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  unfold activeMass
  constructor
  · exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h1)) hp.le
  · apply div_le_div_of_nonneg_right _ hp.le
    nlinarith [mul_nonneg (sq_nonneg G) (Real.exp_nonneg (-(p*L^2/2)))]

theorem trial_active_fraction {p L : ℝ} (hp : 0 < p) (G : ℝ) :
    activeMass p L G / (1+activeMass p L G) ≤ G^2/p := by
  have hh := activeMass_bounds (L:=L) hp G
  exact (div_le_self hh.1 (by linarith [hh.1])).trans hh.2

theorem scaled_log_bounds {p L : ℝ} (hp : 0 < p) (G : ℝ) :
    G^2 - G^2*Real.exp (-(p*L^2/2)) - G^4/p ≤ p*Real.log (1+activeMass p L G) ∧
    p*Real.log (1+activeMass p L G) ≤ G^2 := by
  let z := activeMass p L G
  have hz := activeMass_bounds (L:=L) hp G
  change 0 ≤ z ∧ z ≤ G^2/p at hz
  have h1 : 0 < 1+z := by linarith [hz.1]
  have hlow : z-z^2 ≤ Real.log (1+z) := by
    calc
      z-z^2 ≤ z/(1+z) := (le_div_iff₀ h1).2 (by nlinarith [pow_nonneg hz.1 3])
      _ = 1-(1+z)⁻¹ := by field_simp; ring
      _ ≤ _ := Real.one_sub_inv_le_log_of_pos h1
  have hub : Real.log (1+z) ≤ z := by linarith [Real.log_le_sub_one_of_pos h1]
  have hident : p*z = G^2-G^2*Real.exp (-(p*L^2/2)) := by
    dsimp [z,activeMass]
    field_simp
    <;> ring
  have hz2 : p*z^2 ≤ G^4/p := by
    rw [le_div_iff₀ hp]
    have hz' : z*p ≤ G^2 := (le_div_iff₀ hp).mp hz.2
    nlinarith [mul_self_le_mul_self (mul_nonneg hz.1 hp.le) hz']
  change _ ≤ p*Real.log (1+z) ∧ p*Real.log (1+z) ≤ _
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hlow hp.le]
  · nlinarith [mul_le_mul_of_nonneg_left hub hp.le, mul_nonneg (sq_nonneg G) (Real.exp_nonneg (-(p*L^2/2)))]

theorem scaled_log_limit {L : ℝ} (hL : 0<L) (G : ℝ) :
   Tendsto (fun p : ℕ => (p:ℝ)*Real.log (1+activeMass p L G)) atTop (𝓝 (G^2)) := by
  have hn : Tendsto (fun p : ℕ => (p:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hE : Tendsto (fun p : ℕ => Real.exp (-((p:ℝ)*L^2/2))) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hn.atTop_mul_const (show 0<L^2/2 by positivity))
    exact h.congr (fun p => by dsimp; ring_nf)
  have hlow := (tendsto_const_nhds (x:=G^2)).sub (hE.const_mul (G^2)) |>.sub
    (tendsto_const_nhds (x:=G^4) |>.div_atTop hn)
  simp only [mul_zero,sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with p hp
    exact (scaled_log_bounds (L:=L) (by exact_mod_cast (by omega : 0 < p)) G).1
  · filter_upwards [eventually_ge_atTop 1] with p hp
    exact (scaled_log_bounds (L:=L) (by exact_mod_cast (by omega : 0 < p)) G).2

end Paper3.UnfrozenTwoFlip
