module

public import Minkowski50.Smear
public import Minkowski50.SpecPoint
public import Minkowski50.EpFreq
public import Minkowski50.WaveProof
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50WaveCSMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance m50WaveCSHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50WaveCSProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open UnitAddTorus
namespace Inhomogeneous
variable {n : ℕ}
variable {d m : ℕ}
open Cert
variable {A : Mat d} {z c Z R : ℝ}

def specGain (m : ℕ) (Z X : ℝ) :=
  Z*(oddProd (m+1):ℝ)^2 / √(wave (m+1) X)

lemma specGain_nn {X : ℝ} (he : Epstein d (energyPower (m+1)) Z) :
    0 ≤ specGain m Z X := by
  have hZ : 0 ≤ Z := by
    simpa using he ∅ (by simp [Separated])
  unfold specGain
  positivity

lemma specGain_sq {X : ℝ} (ht : tauW m < X) (Z : ℝ) :
    wave (m+1) X * specGain m Z X ^ 2 = (Z*(oddProd (m+1):ℝ)^2)^2 := by
  rw [specGain,div_pow,sq_sqrt (wave_pos ht).le,mul_div_cancel₀ _ (wave_pos ht).ne']

def specV (m : ℕ) (A : Mat d) (R c : ℝ) (k : Freq d) :=
  |fball m (2*π*R*‖freq A k‖)| / ‖scaledFreq A c k‖

lemma norm_freq_pos (hc : 0 < c) (ha : c = short (dual A)) {k : Freq d} (hk : k ≠ 0) :
    0 < ‖freq A k‖ := by
  have hp := hc.trans_le (ha.trans_le (le_freq A hk))
  exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [← h] at hp; norm_num at hp)

lemma specV_est (hc : 0 < c) (ha : c = short (dual A)) (hr : 0 < R)
    (hr2 : R^2 = (2*((m+1:ℕ):ℝ)+1)*z) (ht : tauW m < ratio π (m+1) z c)
    (he : Epstein d (energyPower (m+1)) Z) (S : Finset (Freq d)) (h0 : 0 ∉ S) :
    ∑ k ∈ S, (specV m A R c k)^2 ≤ specGain m Z (ratio π (m+1) z c) := by
  let X := ratio π (m+1) z c
  have hw : 0 < √(wave (m+1) X) := Real.sqrt_pos.mpr (wave_pos ht)
  rw [specGain,le_div_iff₀ hw,mul_comm,mul_comm Z,Finset.mul_sum]
  refine le_trans (b:=∑ k ∈ S, (oddProd (m+1):ℝ)^2 *
        (‖scaledFreq A c k‖ ^ energyPower (m+1))⁻¹) ?_ ?_
  · refine sum_le_sum (fun k hk => ?_)
    have hk' : k ≠ 0 := by rintro rfl; contradiction
    have hf := norm_freq_pos hc ha hk'
    apply wave_packet (by positivity) ht (scaled_le hc ha hk')
    rw [scaled_norm,ratio,mul_pow,mul_pow,hr2,div_pow,sq_sqrt hc.le]
    field_simp
    ring
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (epfreq_sum hc ha he S h0) (sq_nonneg _)

def specU (A : Mat d) (k : Freq d) := π * ‖freq A k‖ * ‖Qhat A k‖

lemma specUV (hc : 0 < c) (ha : c = short (dual A)) (h : d ≤ 2*m+3) (R : ℝ)
    {k : Freq d} (hk : k ≠ 0) :
    π * √c * ‖shat A h R k‖ = specU A k * specV m A R c k := by
  have hp := norm_freq_pos hc ha hk
  rw [shat_eval _ _ _ _ hp,norm_mul,Complex.norm_real,Real.norm_eq_abs,specU,specV,scaled_norm]
  field_simp

lemma spectral_cs (hA : A.det ≠ 0) (h : d ≤ 2*m+3) (hc : 0 < c)
    (ha : c = short (dual A)) (hr : 0 < R)
    (hr2 : R^2 = (2*((m+1:ℕ):ℝ)+1)*z) (ht : tauW m < ratio π (m+1) z c)
    (he : Epstein d (energyPower (m+1)) Z) (S : Finset (Freq d)) (h0 : 0 ∉ S) :
    π^2*c*(∑ k ∈ S, ‖shat A h R k‖)^2 ≤ M A * specGain m Z (ratio π (m+1) z c) := by
  have hu : ∑ k ∈ S, (specU A k)^2 ≤ M A := by simpa [specU,mul_pow] using sobolev hA S
  have hv := specV_est hc ha hr hr2 ht he S h0
  rw [show π^2*c = (π*√c)^2 by rw [mul_pow,sq_sqrt hc.le],← mul_pow,Finset.mul_sum]
  have heq : ∑ k ∈ S, π*√c * ‖shat A h R k‖ =
      ∑ k ∈ S, specU A k * specV m A R c k :=
    sum_congr rfl fun k hk => specUV hc ha h R (by rintro rfl; contradiction)
  rw [heq]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul hu hv (sum_nonneg (fun _ _ => sq_nonneg _))
      ((sum_nonneg (fun _ _ => sq_nonneg _)).trans hu))

end Inhomogeneous
end
