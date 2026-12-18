module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set Filter
open scoped Interval Topology
noncomputable section
namespace Paper3.UnfrozenTwoFlip

/-- Bare ordered two-jump simplex folded by minority occupation.
    No tagged jump or general Palm identity is needed. -/
theorem twoFlip_fold {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ s in (0:ℝ)..L, ∫ t in s..L, f (min (t-s) (L-(t-s)))) =
    L * ∫ x in (0:ℝ)..L/2, f x := by
  let g : ℝ → ℝ := fun x => f (min x (L-x))
  have hg : Continuous g := hf.comp (continuous_id.min (continuous_const.sub continuous_id))
  have hsym (x : ℝ) : g (L-x) = g x := by simp [g, min_comm]
  let H : ℝ → ℝ := fun u => ∫ x in (0:ℝ)..u, g x
  have hH : Continuous H := intervalIntegral.continuous_primitive (fun _ _ => hg.intervalIntegrable _ _) 0
  have hsplit (s : ℝ) : H (L-s) + H s = H L := by
    have hr := intervalIntegral.integral_comp_sub_left (a:=s) (b:=L) g L
    simp only [hsym, sub_self] at hr
    change (∫ x in (0:ℝ)..L-s, g x) + (∫ x in (0:ℝ)..s, g x) = ∫ x in (0:ℝ)..L, g x
    rw [← hr, add_comm, intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  have hr := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=L) H L
  simp only [sub_self, sub_zero] at hr
  have hsum : (∫ s in (0:ℝ)..L, H (L-s)) + (∫ s in (0:ℝ)..L, H s) = L * H L := by
    have hcont : Continuous (fun s : ℝ => H (L-s)) := hH.comp (continuous_const.sub continuous_id)
    rw [← intervalIntegral.integral_add (hcont.intervalIntegrable _ _) (hH.intervalIntegrable _ _)]
    simp [hsplit, intervalIntegral.integral_const, smul_eq_mul]
  have hmid := hsplit (L/2)
  rw [show L - L/2 = L/2 by ring] at hmid
  have hsmall : H (L/2) = ∫ x in (0:ℝ)..L/2, f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith : 0 ≤ L/2)] at hx
    exact congrArg f (min_eq_left (by linarith [hx.2] : x ≤ L-x))
  have htrans (s : ℝ) : (∫ t in s..L, g (t-s)) = H (L-s) := by
    simpa [H] using intervalIntegral.integral_comp_sub_right (a:=s) (b:=L) g s
  change (∫ s in (0:ℝ)..L, ∫ t in s..L, g (t-s)) = _
  simp_rw [htrans]
  rw [← hsmall]
  rw [hr] at hsum ⊢
  nlinarith [congrArg (fun z : ℝ => L * z) hmid]

/-- Static plus two-jump trial: exact contribution of the active spin. -/
theorem twoFlip_partition {L p : ℝ} (hL : 0 < L) (hp : 0 < p) (G : ℝ) :
  G^2 * (∫ s in (0:ℝ)..L, ∫ t in s..L,
    Real.exp ((-(p*L)) * min (t-s) (L-(t-s)))) =
  G^2 * (1 - Real.exp (-(p*L^2/2))) / p := by
  rw [twoFlip_fold hL.le (fun x => Real.exp ((-(p*L))*x)) (by fun_prop)]
  have h := intervalIntegral.integral_comp_mul_left (a:=(0:ℝ)) (b:=L/2) Real.exp (neg_ne_zero.mpr (mul_ne_zero hp.ne' hL.ne'))
  rw [h, integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul]
  rw [show -(p * L) * (L/2) = -(p*L^2/2) by ring]
  field_simp
  <;> ring

end Paper3.UnfrozenTwoFlip
