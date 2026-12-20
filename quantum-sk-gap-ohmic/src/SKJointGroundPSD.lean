module
public import SKJointKMSFold
public import Mathlib.Analysis.Complex.Basic

@[expose] public section
noncomputable section
open Filter Topology
open scoped ENNReal
namespace SKJointKMS

/-- One ground-to-excited transition in the contracted joint resolvent.
The squared norm is the norm of the *joint* complex spin/force amplitude,
not independent single-channel diagonal spectral fits. -/
def groundTerm (ω : ℝ) (a z : ℂ) : ℂ :=
  ((2*ω*‖a‖^2 : ℝ) : ℂ)/(((ω^2 : ℝ) : ℂ)+z)

theorem groundTerm_im (ω : ℝ) (a z : ℂ) :
    (groundTerm ω a z).im =
      -(2*ω*‖a‖^2*z.im)/Complex.normSq (((ω^2 : ℝ) : ℂ)+z) := by
  unfold groundTerm
  rw [Complex.div_im]
  simp only [Complex.ofReal_im,Complex.ofReal_re,zero_mul,zero_div,
    Complex.add_im,zero_add,zero_sub,neg_div]

theorem ground_im_nonpos {ω : ℝ} (hω : 0≤ω) (a : ℂ) {z : ℂ} (hz : 0≤z.im) :
    (groundTerm ω a z).im≤0 := by
  rw [groundTerm_im,neg_div]
  exact neg_nonpos.mpr (div_nonneg (by positivity) (Complex.normSq_nonneg _))

theorem ground_im_lt {ω : ℝ} (hω : 0<ω) {a : ℂ} (ha : a≠0)
    {z : ℂ} (hz : 0<z.im) : (groundTerm ω a z).im<0 := by
  rw [groundTerm_im,neg_div]
  apply neg_lt_zero.mpr
  have hd : (((ω^2 : ℝ) : ℂ)+z)≠0 := by
    intro e
    have he := congrArg Complex.im e
    simp only [Complex.add_im,Complex.ofReal_im,zero_add,Complex.zero_im] at he
    exact hz.ne' he
  have hd' : 0<Complex.normSq (((ω^2 : ℝ) : ℂ)+z) := Complex.normSq_pos.mpr hd
  have hn := norm_pos_iff.mpr ha
  exact div_pos (by positivity) hd'

theorem ground_norm_bound {ω : ℝ} (hω : 0≤ω) (a : ℂ)
    {z : ℂ} (hz : 0<z.im) :
    ‖groundTerm ω a z‖≤(2*ω*‖a‖^2)/z.im := by
  have hh : z.im≤‖(((ω^2 : ℝ) : ℂ)+z)‖ := by
    have h := Complex.abs_im_le_norm (((ω^2 : ℝ) : ℂ)+z)
    simpa only [Complex.add_im,Complex.ofReal_im,zero_add,abs_of_pos hz] using h
  rw [groundTerm,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) hz hh

variable {I : Type*}

def groundTest (ω : I→ℝ) (a : I→ℂ) (z : ℂ) : ℂ :=
  ∑' j, groundTerm (ω j) (a j) z

/-- Absolute convergence follows from the actual single energy-weighted
joint moment; no arbitrary bound on all matrix entries is imposed. -/
theorem ground_summable (ω : I→ℝ) (a : I→ℂ)
    (hω : ∀ j, 0≤ω j) (h : Summable fun j=>ω j*‖a j‖^2)
    {z : ℂ} (hz : 0<z.im) : Summable (fun j=>groundTerm (ω j) (a j) z) := by
  have hb : Summable (fun j => 2*ω j*‖a j‖^2/z.im) := by
    simpa only [mul_assoc] using (h.mul_left 2).div_const z.im
  exact Summable.of_norm_bounded hb (fun j=>ground_norm_bound (hω j) (a j) hz)

theorem groundTest_im_tsum (ω : I→ℝ) (a : I→ℂ) (z : ℂ)
    (hs : Summable (fun j=>groundTerm (ω j) (a j) z)) :
    (groundTest ω a z).im = ∑' j, (groundTerm (ω j) (a j) z).im :=
  RCLike.im_tsum ℂ hs

/-- Positive joint spectral Gram measure gives the correct (negative)
imaginary sign in the upper half-plane. This applies to complex tests,
as required by a Schur complement. -/
theorem ground_test_im_nonpos (ω : I→ℝ) (a : I→ℂ)
    (hω : ∀ j, 0≤ω j) (h : Summable fun j=>ω j*‖a j‖^2)
    {z : ℂ} (hz : 0<z.im) : (groundTest ω a z).im≤0 := by
  rw [groundTest_im_tsum ω a z (ground_summable ω a hω h hz)]
  exact tsum_nonpos fun j=>ground_im_nonpos (hω j) (a j) hz.le

/-- Strict negativity requires an actual nonzero inelastic projection.
For the bath this is supplied by its double-commutator total mass I. -/
theorem ground_test_im_lt (ω : I→ℝ) (a : I→ℂ)
    (hω : ∀ j, 0≤ω j) (h : Summable fun j=>ω j*‖a j‖^2)
    (j0 : I) (hw : 0<ω j0) (ha : a j0≠0)
    {z : ℂ} (hz : 0<z.im) : (groundTest ω a z).im<0 := by
  let f := fun j => (groundTerm (ω j) (a j) z).im
  have hs : Summable f := (RCLike.hasSum_im ℂ (ground_summable ω a hω h hz).hasSum).summable
  have hneg : 0 < ∑' j, -f j :=
    hs.neg.tsum_pos (fun j=>neg_nonneg.mpr (ground_im_nonpos (hω j) (a j) hz.le)) j0
      (neg_pos.mpr (ground_im_lt hw ha hz))
  rw [tsum_neg] at hneg
  rw [groundTest_im_tsum ω a z (ground_summable ω a hω h hz)]
  exact neg_pos.mp hneg

end SKJointKMS
end
end

#print axioms SKJointKMS.groundTerm_im
#print axioms SKJointKMS.ground_summable
#print axioms SKJointKMS.ground_test_im_nonpos
#print axioms SKJointKMS.ground_test_im_lt
