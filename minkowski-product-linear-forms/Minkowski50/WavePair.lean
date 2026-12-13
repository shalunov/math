module

public import Minkowski50.WaveInts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open MeasureTheory Real Filter Topology Set
noncomputable section
namespace Inhomogeneous
open Cert
variable {m : ℕ} {x : ℝ}

def fball (m : ℕ) (x : ℝ) := wI m x / wI m 0
def wY (m : ℕ) (x : ℝ) := x^(m+1) * fball m x
def wV (m : ℕ) (x : ℝ) := x^m * (((m:ℝ)+1)*wI m x - x*wJ m x) / wI m 0

lemma wI_00 : wI 0 0 = 2 := by simpa using wJ_base 0

lemma wY_base (x : ℝ) : wY 0 x = sin x := by
  rw [wY,fball,wI_00,zero_add,pow_one,← mul_div_assoc,wI_base]
  ring

lemma wV_base (x : ℝ) : wV 0 x = cos x := by
  rw [wV,wI_00,Nat.cast_zero,zero_add,one_mul,wJ_base,pow_zero]
  ring

lemma wY_step (m : ℕ) (hx : x ≠ 0) :
    wY (m+1) x = (2*m+3:ℝ)*(((m:ℝ)+1)/x*wY m x-wV m x) := by
  have h0 := (wI_pos m).ne'
  have h1 := (wI_pos (m+1)).ne'
  unfold wY wV fball
  rw [pow_succ _ (m+1),pow_succ _ m]
  field_simp
  linear_combination x*wI m 0 * wI_step m x - x*wJ m x * wI_zero m

lemma wV_step (m : ℕ) (hx : x ≠ 0) :
    wV (m+1) x = (2*m+3:ℝ)*wY m x-((m:ℝ)+1)/x*wY (m+1) x := by
  have h0 := (wI_pos m).ne'
  have h1 := (wI_pos (m+1)).ne'
  unfold wY wV fball
  rw [pow_succ _ (m+1)]
  push_cast
  field_simp
  linear_combination wI m 0 * wJ_step m x - wI m x * wI_zero m

end Inhomogeneous
end
