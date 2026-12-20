module
public import SKJointKMSMeasure

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped ENNReal Classical
namespace SKJointKMS

variable {I A : Type*}

/-- Signed entries are represented by the difference of two finite
positive atomic measures, not by clamping away negative transitions. -/
def positiveAtoms (w freq : I→ℝ) : Measure ℝ := atoms (fun j=>max (w j) 0) freq

def negativeAtoms (w freq : I→ℝ) : Measure ℝ := atoms (fun j=>max (-w j) 0) freq

def signedTest (w freq : I→ℝ) (f : ℝ→ℝ) : ℝ :=
  (∫ x, f x ∂positiveAtoms w freq) - (∫ x, f x ∂negativeAtoms w freq)

theorem posPart_le_abs (x : ℝ) : max x 0 ≤ |x| :=
  max_le (le_abs_self x) (abs_nonneg x)

theorem negPart_le_abs (x : ℝ) : max (-x) 0 ≤ |x| :=
  max_le (neg_le_abs x) (abs_nonneg x)

theorem parts_sub (x : ℝ) : max x 0-max (-x) 0=x := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]

theorem signedAtoms_finite (w freq : I→ℝ) (hsum : Summable fun j=>|w j|) :
    IsFiniteMeasure (positiveAtoms w freq) ∧ IsFiniteMeasure (negativeAtoms w freq) := by
  constructor
  · exact atoms_isFinite _ _ (fun _=>le_max_right _ _)
      (Summable.of_nonneg_of_le (fun _=>le_max_right _ _) (fun j=>posPart_le_abs (w j)) hsum)
  · exact atoms_isFinite _ _ (fun _=>le_max_right _ _)
      (Summable.of_nonneg_of_le (fun _=>le_max_right _ _) (fun j=>negPart_le_abs (w j)) hsum)

theorem signedTest_eq_tsum [Countable I] (w freq : I→ℝ) (f : ℝ→ℝ)
    (hsum : Summable fun j=>|w j| *‖f (freq j)‖) :
    signedTest w freq f=∑' j, w j*f (freq j) := by
  have hm (g : I→ℝ) (hp : ∀ j, 0≤g j) (hbound : ∀ j, g j≤|w j|) :
      Summable (fun j => g j*‖f (freq j)‖) :=
    Summable.of_nonneg_of_le (fun j=>mul_nonneg (hp j) (norm_nonneg _))
      (fun j=>mul_le_mul_of_nonneg_right (hbound j) (norm_nonneg _)) hsum
  have ha := hm (fun j=>max (w j) 0) (fun _=>le_max_right _ _) (fun j=>posPart_le_abs (w j))
  have hb := hm (fun j=>max (-w j) 0) (fun _=>le_max_right _ _) (fun j=>negPart_le_abs (w j))
  have ha' : Summable (fun j=>max (w j) 0*f (freq j)) := by
    apply Summable.of_norm
    have he (j : I) : ‖max (w j) 0‖=max (w j) 0 :=
      Real.norm_of_nonneg (le_max_right _ _)
    simp_rw [norm_mul,he]
    exact ha
  have hb' : Summable (fun j=>max (-w j) 0*f (freq j)) := by
    apply Summable.of_norm
    have he (j : I) : ‖max (-w j) 0‖=max (-w j) 0 :=
      Real.norm_of_nonneg (le_max_right _ _)
    simp_rw [norm_mul,he]
    exact hb
  unfold signedTest positiveAtoms negativeAtoms
  rw [atoms_integral _ _ (fun _=>le_max_right _ _) ha,atoms_integral _ _ (fun _=>le_max_right _ _) hb,
    ← ha'.tsum_sub hb']
  apply tsum_congr
  intro j
  rw [← sub_mul,parts_sub]

def mixedGram (a : A→I→I→ℝ) (r s : A) (i j : I) := a r i j*a s i j

theorem mixed_edge_abs_summable (β : ℝ) (E : I→ℝ) (a : A→I→I→ℝ) (r s : A)
    (h : ∀ k, Summable fun j : I×I => edge β (E j.1) (E j.2)*(a k j.1 j.2)^2) :
    Summable (fun j : I×I => edge β (E j.1) (E j.2)*|mixedGram a r s j.1 j.2|) := by
  have hsum := ((h r).add (h s)).div_const 2
  apply Summable.of_nonneg_of_le (fun j=>mul_nonneg (edge_nonneg ..) (abs_nonneg _)) _ hsum
  intro j
  dsimp only [Pi.add_apply,mixedGram]
  rw [abs_mul,← mul_add, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (edge_nonneg ..)
  have he := sq_nonneg (|a r j.1 j.2|-|a s j.1 j.2|)
  have ht : (|a r j.1 j.2|)^2 + (|a s j.1 j.2|)^2 =
      (a r j.1 j.2)^2+(a s j.1 j.2)^2 := by rw [sq_abs,sq_abs]
  nlinarith

/-- This is one entry from the common spin/force spectral array: both
signed measures use precisely the transitions of the same physical frame. -/
def mixedMass (β Z : ℝ) (E : I→ℝ) (a : A→I→I→ℝ) (r s : A) (j : I×I) :=
  edgeMass β E (mixedGram a r s) j/Z

theorem abs_mixedMass {β Z : ℝ} (hZ : 0<Z) (E : I→ℝ)
    (a : A→I→I→ℝ) (r s : A) (j : I×I) :
    |mixedMass β Z E a r s j|=
      (edge β (E j.1) (E j.2)*|mixedGram a r s j.1 j.2|)/Z := by
  rw [mixedMass,edgeMass,abs_div,abs_mul,abs_of_nonneg (edge_nonneg ..),abs_of_pos hZ]

theorem mixedMass_summable {β Z : ℝ} (hZ : 0<Z) (E : I→ℝ)
    (a : A→I→I→ℝ) (r s : A)
    (h : ∀ k, Summable fun j : I×I => edge β (E j.1) (E j.2)*(a k j.1 j.2)^2) :
    Summable fun j=>|mixedMass β Z E a r s j| := by
  simp_rw [abs_mixedMass hZ]
  exact (mixed_edge_abs_summable β E a r s h).div_const Z

/-- Mixed spin/force KMS identity in the real energy basis. Unlike an
autocorrelation, a mixed entry is allowed to have either sign. -/
theorem mixed_kms [Countable I] {β t Z : ℝ} (ht : 0≤t) (hb : t≤β) (hZ : 0<Z)
    (E : I→ℝ) (a : A→I→I→ℝ) (r s : A) (hs : ∀ k i j, a k i j=a k j i)
    (h : ∀ k, Summable fun j : I×I => edge β (E j.1) (E j.2)*(a k j.1 j.2)^2) :
    signedTest (mixedMass β Z E a r s) (frequency E) (fold β t) =
      (∑' j, raw β t E (mixedGram a r s) j)/Z := by
  have hsum := mixedMass_summable hZ E a r s h
  have hh : Summable fun j=>|mixedMass β Z E a r s j| *‖fold β t (frequency E j)‖ := by
    refine Summable.of_nonneg_of_le (fun j=>mul_nonneg (abs_nonneg _) (norm_nonneg _)) (fun j=>?_) hsum
    rw [Real.norm_eq_abs,abs_of_nonneg (fold_nonneg ..)]
    exact mul_le_of_le_one_right (abs_nonneg _) (fold_le_one ht hb (abs_nonneg _))
  rw [signedTest_eq_tsum _ _ _ hh,raw_tsum_fold ht hb E (mixedGram a r s)
    (fun i j => by simp only [mixedGram,hs r i j,hs s i j])
    (mixed_edge_abs_summable β E a r s h),← tsum_div_const]
  apply tsum_congr
  intro j
  unfold mixedMass
  ring

end SKJointKMS
end
end

#print axioms SKJointKMS.signedAtoms_finite
#print axioms SKJointKMS.signedTest_eq_tsum
#print axioms SKJointKMS.mixed_edge_abs_summable
#print axioms SKJointKMS.mixed_kms
