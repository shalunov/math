module

public import Minkowski50.Freq
public import Minkowski50.WaveProof
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Real Metric Filter Topology Finset Matrix
open scoped RealInnerProductSpace ENNReal
noncomputable section
local instance m50EpFreqMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance m50EpFreqHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance m50EpFreqProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open UnitAddTorus
namespace Inhomogeneous
variable {n : ℕ}
variable {d m : ℕ}

def scaledFreq (A : Mat d) (c : ℝ) (k : Freq d) : Euc d :=
  (√c)⁻¹ • freq A k

lemma kz_inj : Function.Injective (@kz d) := by
  intro a b h
  ext i
  exact Int.cast_injective (congrFun h i : (a i:ℝ) = b i)

lemma freq_sub (A : Mat d) (k j : Freq d) :
    freq A (k-j) = freq A k - freq A j := by
  have h : kz (k-j) = kz k - kz j := by ext i; simp [kz]
  rw [freq,h,eImage,mulVec_sub]
  rfl

lemma le_freq (A : Mat d) {k : Freq d} (hk : k ≠ 0) :
    short (dual A) ≤ ‖freq A k‖ ^ 2 := by
  have hi : ZVec (kz k) := fun i => ⟨k i,rfl⟩
  have hn : kz k ≠ 0 := fun h => hk <| kz_inj <| h.trans (show 0 = kz (0 : Freq d) by
    ext; simp [kz])
  rw [EuclideanSpace.real_norm_sq_eq]
  exact short_le _ hi hn

lemma scaled_norm (A : Mat d) (c : ℝ) (k : Freq d) :
    ‖scaledFreq A c k‖ = ‖freq A k‖ / √c := by
  rw [scaledFreq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),div_eq_inv_mul]

lemma scaled_le {A : Mat d} {c : ℝ} (hc : 0 < c) (ha : c = short (dual A))
    {k : Freq d} (hk : k ≠ 0) : 1 ≤ ‖scaledFreq A c k‖ := by
  rw [scaled_norm,le_div_iff₀ (by positivity),one_mul,sqrt_le_iff]
  exact ⟨norm_nonneg _,ha.trans_le (le_freq _ hk)⟩

lemma scaled_sep {A : Mat d} {c : ℝ} (hc : 0 < c) (ha : c = short (dual A))
    {k l : Freq d} (hk : k ≠ l) : 1 ≤ dist (scaledFreq A c k) (scaledFreq A c l) := by
  have hh := scaled_le hc ha (sub_ne_zero.mpr hk)
  rwa [dist_eq_norm,scaledFreq,scaledFreq,← smul_sub,← freq_sub]

lemma epfreq_sum {A : Mat d} {c Z : ℝ} {s : ℕ} (hc : 0 < c)
    (ha : c = short (dual A)) (he : Cert.Epstein d s Z) (S : Finset (Freq d)) (h0 : 0 ∉ S) :
    ∑ k ∈ S, (‖scaledFreq A c k‖^s)⁻¹ ≤ Z := by
  have hi : Function.Injective (scaledFreq A c) := by
    intro k l h
    by_contra hk
    have h1 := scaled_sep hc ha hk
    rw [h,dist_self] at h1
    norm_num at h1
  have hp : Cert.Separated (S.image (scaledFreq A c)) := by
    constructor
    · intro v hv
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
      refine scaled_le hc ha ?_
      rintro rfl
      exact h0 hk
    · intro v hv w hw hne
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hw
      exact scaled_sep hc ha (fun h => hne (congrArg _ h))
  have ht := he _ hp
  rwa [sum_image hi.injOn] at ht

end Inhomogeneous
end
