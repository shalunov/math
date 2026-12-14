module

public import Minkowski50.WaveCS
public import Minkowski50.FourierAt
public import Minkowski50.TailFinal
public import Minkowski50.SpecPoint
public import Minkowski50.EpFreq
public import Minkowski50.WaveProof
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50SpecFinishMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance m50SpecFinishHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50SpecFinishProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open UnitAddTorus
namespace Inhomogeneous
variable {n : ℕ}
variable {d m : ℕ}
open Cert
variable {A : Mat d} {z c Z R : ℝ}

lemma spectral_loss (hA : A.det ≠ 0) (h : d ≤ 2*m+3) (hc : 0 < c)
    (ha : c = short (dual A)) (hr : 0 < R)
    (hr2 : R^2 = (2*((m+1:ℕ):ℝ)+1)*z) (ht : tauW m < ratio π (m+1) z c)
    (he : Epstein d (energyPower (m+1)) Z) :
    π^2*c*(M A - smear A h R 0)^2 ≤ M A * specGain m Z (ratio π (m+1) z c) := by
  let v := specGain m Z (ratio π (m+1) z c)
  have hp := specGain_nn (X:=ratio π (m+1) z c) he
  have hm : 0 ≤ M A := integral_nonneg (fun x => q_nonneg A _)
  have hpc : 0 < π^2*c := by positivity
  have hx : 0 ≤ M A*v/(π^2*c) := div_nonneg (mul_nonneg hm hp) hpc.le
  have hgap : ‖(smear A h R 0:ℂ)-shat A h R 0‖ ≤ √(M A*v/(π^2*c)) := by
    refine fourier_gap _ (cont_smear A h R) _ ?_
    intro S h0
    rw [← sq_le_sq₀ (sum_nonneg fun _ _ => norm_nonneg _) (sqrt_nonneg _),
      sq_sqrt hx,le_div_iff₀ hpc,mul_comm]
    exact spectral_cs hA h hc ha hr hr2 ht he S h0
  rw [shat_zero,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] at hgap
  have hs := (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mpr hgap
  rw [sq_abs,sq_sqrt hx,le_div_iff₀ hpc,mul_comm] at hs
  exact hs

theorem smooth_all : Smooth stableCases := by
  rintro d hd _ c u e ⟨A,hA,ha,rfl,_⟩ m z Z hz hc hm ht he hm'
  unfold energyPower at hm
  cases m with
  | zero => omega
  | succ m =>
    have h : d ≤ 2*m+3 := by omega
    let R := √((2*((m+1:ℕ):ℝ)+1)*z)
    have hr : 0 < R := by unfold R; positivity
    have hr2 : R^2 = (2*((m+1:ℕ):ℝ)+1)*z := Real.sq_sqrt (by positivity)
    have hA' := det_abs_ne hA.1
    have hs := spectral_loss hA' h hc ha hr hr2 ht he
    have hz' : smear A h R 0 ≤ d*z := by
      refine (smear_zero hA' h R).trans (le_of_eq ?_)
      rw [hr2]
      push_cast
      field_simp
      ring
    refine ⟨_,specGain_nn he,?_,(specGain_sq ht Z).le⟩
    have hm : 0 < M A - d*z := by linarith
    have hh := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ hm.le (by linarith : 0 ≤ M A - smear A h R 0)).mpr (by linarith))
      (by positivity : 0 ≤ π^2*c)
    rw [show (d:ℝ)-(d-12*M A) = 12*M A by ring,
      show 12*M A-12*d*z = 12*(M A-d*z) by ring]
    linarith only [hh.trans hs]

theorem product50_of_two_inputs
    (ho : ∀ n, 1 ≤ n → n ≤ 50 → OrbitStability n)
    (g : Geometry stableCases) :
    ∀ (n : ℕ), 1 ≤ n → n ≤ 50 → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det ≠ 0 →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ n :=
  product50_of_three_inputs ho g smooth_all

end Inhomogeneous
end
