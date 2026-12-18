module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Finset
namespace Paper3.UnfrozenUpper

def powerLoss (p : ℕ) (d : ℝ) : ℝ := 1-(1-2*d)^p

theorem lossGeom (p : ℕ) (d : ℝ) :
    powerLoss p d = 2*d * (∑ i ∈ range p, (1-2*d)^i) := by
  unfold powerLoss
  calc
    _ = (∑ i ∈ range p, (1-2*d)^i) * (1-(1-2*d)) := (geom_sum_mul_neg _ _).symm
    _ = _ := by rw [show 1-(1-2*d)=2*d by ring, mul_comm]

theorem loss_near {p : ℕ} {d tau : ℝ}
    (hd : 0≤d) (hd' : d≤1/2) (ht : (p:ℝ)*d≤2*tau) :
    2*(p:ℝ)*(1-4*tau)*d ≤ powerLoss p d := by
  have hsum : (p:ℝ)*(1-4*tau) ≤ ∑ i ∈ range p, (1-2*d)^i := by
    calc
      _ = ∑ _i ∈ range p, (1-4*tau) := by simp; ring
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have hi' : (i:ℝ)≤p := by exact_mod_cast (mem_range.1 hi).le
        have hb := one_add_mul_le_pow (a:= -2*d) (by linarith) i
        rw [show 1 + -2*d=1-2*d by ring] at hb
        nlinarith [mul_nonneg (sub_nonneg.mpr hi') hd]
  rw [lossGeom]
  nlinarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*d by positivity)]

theorem loss_far {p : ℕ} {d tau : ℝ}
    (hd' : d≤1/2) (ht : tau≤(p:ℝ)*d) :
    1-Real.exp (-2*tau) ≤ powerLoss p d := by
  have hb := Real.add_one_le_exp (-2*d)
  have ha : 0 ≤ 1-2*d := by linarith
  have h := pow_le_pow_left₀ ha (show 1-2*d≤Real.exp (-2*d) by linarith) p
  rw [← Real.exp_nat_mul] at h
  have h' := h.trans (Real.exp_le_exp.mpr (show (p:ℝ)*(-2*d) ≤ -2*tau by nlinarith))
  unfold powerLoss
  linarith

/-- R102 O.2 row integrand bound: any marked positive-negative
    overlap w≤min(l,d) carries at least w/l of the loss at l.
    The division-free form includes l=0. -/
theorem loss_row_pointwise {p : ℕ} {w l d : ℝ}
    (hw : 0≤w) (hwl : w≤l) (hwd : w≤d)
    (hl : l≤1/2) (hd : d≤1/2) :
    w*powerLoss p l ≤ l*powerLoss p d := by
  have hpal : ∑ i ∈ range p,(1-2*l)^i ≤ ∑ i ∈ range p,(1-2*w)^i := by
    apply sum_le_sum
    intro i _
    exact pow_le_pow_left₀ (show 0≤1-2*l by linarith) (by linarith) i
  have hh : w*powerLoss p l ≤ l*powerLoss p w := by
    simp only [lossGeom]
    have h := mul_le_mul_of_nonneg_left hpal
      (show 0 ≤ 2*w*l from mul_nonneg (by positivity) (hw.trans hwl))
    nlinarith
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (hw.trans hwl))
  have hp := pow_le_pow_left₀ (show 0≤1-2*d by linarith) (show 1-2*d≤1-2*w by linarith) p
  unfold powerLoss
  linarith

end Paper3.UnfrozenUpper
