module
public import SKColdWindingBlocks
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace SKCold.Winding

def sampleCell (h R : ℝ) (n : ℕ) : Set ℝ :=
  if R<h*((n:ℝ)+1) then Ioc (h*n) (h*((n:ℝ)+1)) else ∅

theorem sampleCell_meas (h R : ℝ) (n : ℕ) : MeasurableSet (sampleCell h R n) := by
  unfold sampleCell
  split
  · exact measurableSet_Ioc
  · exact MeasurableSet.empty

theorem sampleCell_disjoint {h : ℝ} (hh : 0<h) (R : ℝ) :
    Pairwise (fun n m : ℕ => Disjoint (sampleCell h R n) (sampleCell h R m)) := by
  intro n m hnm
  apply Set.disjoint_left.mpr
  intro x hx hy
  unfold sampleCell at hx hy
  split at hx
  · split at hy
    · rcases lt_or_gt_of_ne hnm with h|h
      · have he : (n:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        exact (not_le_of_gt hy.1) (hx.2.trans (mul_le_mul_of_nonneg_left he hh.le))
      · have he : (m:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
        exact (not_le_of_gt hx.1) (hy.2.trans (mul_le_mul_of_nonneg_left he hh.le))
    · exact hy
  · exact hx

def positiveSamples (h R : ℝ) (H : ℝ → ℝ≥0∞) (n : ℕ) : ℝ≥0∞ :=
  if R<h*((n:ℝ)+1) then ENNReal.ofReal h*H (h*((n:ℝ)+1)) else 0

/-- Right-endpoint Riemann sums of the actual nonnegative decreasing
positive-lag majorant are controlled by its continuum mass tail, uniformly
over the mesh. No equicontinuity of the sampled bath is assumed. -/
theorem positiveSamples_tail {h : ℝ} (hh : 0<h) (R : ℝ) {H : ℝ → ℝ≥0∞}
    (hH : AntitoneOn H (Ici 0)) :
    (∑' n,positiveSamples h R H n) ≤ ∫⁻ x in Ici (max 0 (R-h)), H x := by
  calc
    _ ≤ ∑' n, ∫⁻ x in sampleCell h R n, H x := by
      apply ENNReal.tsum_le_tsum
      intro n
      by_cases hn : R<h*((n:ℝ)+1)
      · rw [positiveSamples,if_pos hn,sampleCell,if_pos hn]
        have hd : h*((n:ℝ)+1)-h*n=h := by ring
        calc
          _ = ∫⁻ _ in Ioc (h*n) (h*((n:ℝ)+1)), H (h*((n:ℝ)+1)) := by
            rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,hd,mul_comm]
          _ ≤ _ := lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun x hx =>
            hH (show x∈Ici 0 from (show 0≤h*(n:ℝ) by positivity).trans hx.1.le)
              (show h*((n:ℝ)+1)∈Ici 0 from by
                change 0≤h*((n:ℝ)+1); positivity) hx.2)
      · rw [positiveSamples,if_neg hn]
        exact zero_le
    _ = ∫⁻ x in ⋃ n,sampleCell h R n, H x :=
      (lintegral_iUnion (sampleCell_meas h R) (sampleCell_disjoint hh R) _).symm
    _ ≤ _ := by
      apply lintegral_mono_set
      intro x hx
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
      unfold sampleCell at hn
      split at hn
      · next ht =>
        exact max_le_iff.mpr ⟨(show 0≤h*(n:ℝ) by positivity).trans hn.1.le,
          by linarith [hn.1,ht]⟩
      · exact False.elim hn

def symmetricSample (h : ℝ) (H : ℝ → ℝ≥0∞) (z : ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal h * H |h*(z:ℝ)|

def mass (f : ℤ → ℝ≥0∞) : ℝ≥0∞ := ∑' z, f z

def tail (h R : ℝ) (f : ℤ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' z : ℤ, if R < (|h*(z:ℝ)|) then f z else 0

theorem integer_split (f : ℤ → ℝ≥0∞) :
    (∑' z : ℤ, f z) = (∑' n : ℕ, f n) + ∑' n : ℕ, f (Int.negSucc n) := by
  let g := fun z : ℕ ⊕ ℕ => f (Equiv.intEquivNatSumNat.symm z)
  calc
    _ = ∑' s, g s := (Equiv.intEquivNatSumNat.symm.tsum_eq f).symm
    _ = _ := by
      have a : Summable (g ∘ Sum.inl) := ENNReal.summable
      have b : Summable (g ∘ Sum.inr) := ENNReal.summable
      exact a.tsum_sum b

theorem positive_cast_abs {h : ℝ} (hh : 0<h) (n : ℕ) :
    |h*((Int.ofNat (n+1)):ℝ)|=h*((n:ℝ)+1) := by
  have he : ((Int.ofNat (n+1)):ℝ)=(n:ℝ)+1 := by
    simp
  rw [he,abs_of_nonneg (show 0≤h*((n:ℝ)+1) by positivity)]

theorem negative_cast_abs {h : ℝ} (hh : 0<h) (n : ℕ) :
    |h*((Int.negSucc n):ℝ)|=h*((n:ℝ)+1) := by
  rw [Int.cast_negSucc,Nat.cast_succ,mul_neg,abs_neg,
    abs_of_nonneg (show 0≤h*((n:ℝ)+1) by positivity)]

/-- Mesh-uniform sampled symmetric profile tail. This applies directly to
the sampled free exponential and the nonnegative spectral bath, before
iterating the geometric convolution majorant. -/
theorem symmetricSample_tail {h R : ℝ} (hh : 0<h) (hR : 0≤R)
    {H : ℝ → ℝ≥0∞} (hH : AntitoneOn H (Ici 0)) :
    tail h R (symmetricSample h H) ≤ 2*(∫⁻ x in Ici (max 0 (R-h)), H x) := by
  let f := fun z : ℤ => if R < (|h*(z:ℝ)|) then symmetricSample h H z else 0
  have hf0 : f 0=0 := by simp [f,not_lt_of_ge hR]
  have hp (n : ℕ) : f (Int.ofNat (n+1))=positiveSamples h R H n := by
    simp only [f,symmetricSample,positive_cast_abs hh,positiveSamples]
  have hn (n : ℕ) : f (Int.negSucc n)=positiveSamples h R H n := by
    simp only [f,symmetricSample,negative_cast_abs hh,positiveSamples]
  have hs : (∑' n : ℕ, f (Int.ofNat n)) =
      f 0+∑' n : ℕ, f (Int.ofNat (n+1)) :=
    tsum_eq_zero_add' (f := fun n : ℕ => f (Int.ofNat n)) ENNReal.summable
  change (∑' z : ℤ, f z)≤_
  rw [integer_split]
  change (∑' n : ℕ,f (Int.ofNat n)) + (∑' n : ℕ,f (Int.negSucc n))≤_
  rw [hs,hf0,zero_add,tsum_congr hp,tsum_congr hn,two_mul]
  exact add_le_add (positiveSamples_tail hh R hH) (positiveSamples_tail hh R hH)

/-- Exact zeroth sample plus at most the full two-sided continuum mass (via
two equal positive half-axis bounds). This is the strict-margin input. -/
theorem symmetricSample_mass {h : ℝ} (hh : 0<h)
    {H : ℝ → ℝ≥0∞} (hH : AntitoneOn H (Ici 0)) :
    mass (symmetricSample h H) ≤ ENNReal.ofReal h*H 0+2*(∫⁻ x in Ici 0,H x) := by
  let f := symmetricSample h H
  have hf0 : f 0=ENNReal.ofReal h*H 0 := by simp [f,symmetricSample]
  have hp (n : ℕ) : f (Int.ofNat (n+1))=positiveSamples h 0 H n := by
    simp only [f,symmetricSample,positive_cast_abs hh,positiveSamples,
      if_pos (show 0<h*((n:ℝ)+1) by positivity)]
  have hn (n : ℕ) : f (Int.negSucc n)=positiveSamples h 0 H n := by
    simp only [f,symmetricSample,negative_cast_abs hh,positiveSamples,
      if_pos (show 0<h*((n:ℝ)+1) by positivity)]
  have hs : (∑' n : ℕ, f (Int.ofNat n)) =
      f 0+∑' n : ℕ, f (Int.ofNat (n+1)) :=
    tsum_eq_zero_add' (f := fun n : ℕ => f (Int.ofNat n)) ENNReal.summable
  change (∑' z : ℤ, f z)≤_
  rw [integer_split]
  change (∑' n : ℕ,f (Int.ofNat n)) + (∑' n : ℕ,f (Int.negSucc n))≤_
  rw [hs,hf0,tsum_congr hp,tsum_congr hn,add_assoc,two_mul]
  have hP : (∑' n,positiveSamples h 0 H n) ≤ ∫⁻ x in Ici 0, H x := by
    simpa only [max_eq_left (by linarith : 0-h≤0)] using positiveSamples_tail hh 0 hH
  exact add_le_add le_rfl (add_le_add hP hP)

end SKCold.Winding
end

#print axioms SKCold.Winding.positiveSamples_tail
#print axioms SKCold.Winding.symmetricSample_tail
#print axioms SKCold.Winding.symmetricSample_mass
