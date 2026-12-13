module

public import Minkowski50.Table
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

namespace Inhomogeneous.Cert
open Real

def piLo : ℚ := 314159/100000
def piHi : ℚ := 314160/100000
lemma piLo_pos : 0 < (piLo : ℝ) := by norm_num [piLo]
lemma piLo_lt : (piLo : ℝ) < π := by
  apply lt_trans _ Real.pi_gt_d6
  norm_num [piLo]
lemma piHi_gt : π < (piHi : ℝ) := by
  apply Real.pi_lt_d4.trans_le
  norm_num [piHi]

def g2 : ℕ → ℚ
 | 0 => 1
 | 1 => piHi/4
 | k+2 => (((k+2:ℕ):ℚ)/2)^2 * g2 k

lemma gamma_upper (k : ℕ) :
    (Real.Gamma ((k:ℝ)/2+1))^2 ≤ (g2 k : ℝ) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => norm_num [g2,Real.Gamma_one]
    | 1 =>
      simp only [g2, Nat.cast_one, Rat.cast_div, Rat.cast_ofNat]
      rw [Real.Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0), Real.Gamma_one_half_eq, mul_pow,
        sq_sqrt Real.pi_pos.le]
      linarith [piHi_gt]
    | k+2 =>
      have h := ih k (by omega)
      have hx : (0:ℝ) < ((k+2:ℕ):ℝ)/2 := by positivity
      rw [g2,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,
        Real.Gamma_add_one hx.ne',mul_pow]
      conv_lhs =>
        arg 2
        rw [show ((k+2:ℕ):ℝ)/2 = (k:ℝ)/2+1 by push_cast; ring]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

def HermiteBound (d : ℕ) (c : ℝ) : Prop :=
  (c*π/2)^d ≤ (Real.Gamma ((d:ℝ)/2+2))^2

def capOK (d cap : ℕ) : Bool :=
  decide (g2 (d+2) < ((cap:ℚ)/H*piLo/2)^d)

lemma cap_sound {d cap : ℕ} {c : ℝ} (h : capOK d cap = true) (hc : HermiteBound d c) :
    c < grad cap := by
  unfold capOK at h
  have hq : (g2 (d+2):ℝ) < (grad cap * (piLo:ℝ)/2)^d := by
    have hx := (Rat.cast_lt (K:=ℝ)).mpr (of_decide_eq_true h)
    simpa only [Rat.cast_pow,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,
      grad] using hx
  have hg := gamma_upper (d+2)
  rw [show ((d+2:ℕ):ℝ)/2+1 = (d:ℝ)/2+2 by push_cast; ring] at hg
  by_contra! hx
  have hp : 0 ≤ grad cap := div_nonneg (Nat.cast_nonneg _) Hpos.le
  have hpi := piLo_pos
  have hπ := piLo_lt
  have hc' := hp.trans hx
  have hi : (grad cap * (piLo:ℝ)/2)^d ≤ (c*π/2)^d := by gcongr
  exact (hq.trans_le (hi.trans (hc.trans hg))).false

end Inhomogeneous.Cert
