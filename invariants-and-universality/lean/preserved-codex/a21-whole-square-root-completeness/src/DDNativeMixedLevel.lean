import DDNativeConvex

noncomputable section
open Function Set MeasureTheory Filter Topology
open scoped ENNReal symmDiff Classical
namespace ToralAbC.Nested.Descent.Shift.Paired
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer Channel DualGauge Decoration Native

variable (T : Trees) (e : Tolerances)
variable [MeasurableSpace Letter] [BorelSpace Letter]

def originalRowAt (k : Nat) (r : Row T k) : ProbabilityMeasure (Tape Letter) :=
  levels T e (Function.update (zeroRows T) k r) k

omit [BorelSpace Letter] in
theorem originalRowAt_eq (k : Nat) (r : Row T k) :
    originalRowAt T e k r =
      rowLaw (twisted T e k r) (by rw [size_twisted]; exact (angleAt T e k).pos) := by
  simp only [originalRowAt,levels,Function.update_self]

def mixedLevels (w : ∀ k, Row T k → ℝ≥0∞) (hw : ∀ k, ∑ r, w k r=1) (k : Nat) :
    ProbabilityMeasure (Tape Letter) := mixt (w k) (hw k) (originalRowAt T e k)

theorem measured_mixed_variance (w : ∀ k, Row T k → ℝ≥0∞) (hw : ∀ k, ∑ r, w k r=1)
    (n d : Nat) (S : Set (TapePair Letter)) (K : Nat) (hK : K ≤ widthAt T e n)
    (hlocal : ∀ x y : TapePair Letter, equalOnRadius K x y → (x ∈ S ↔ y ∈ S)) :
    let k := n+1+d
    let J := countCols T e n * DualGauge.copies T e n * widthAt T e n
    let p := mean (lowScore T e (n:=n) S)
    2*p*(1-p) ≤ 64*((mixedLevels T e w hw k).prod (mixedLevels T e w hw k) :
      Measure (TapePair Letter)).real (S ∆ ((pairStep^[J]) ⁻¹' S)) := by
  intro k J p
  let D := S ∆ ((pairStep^[J]) ⁻¹' S)
  let V (z : Row T k × Row T k) :=
    ((originalRowAt T e k z.1).prod (originalRowAt T e k z.2) : Measure (TapePair Letter)).real D
  let W (z : Row T k × Row T k) := (w k z.1).toReal*(w k z.2).toReal
  have HL (z) : 2*p*(1-p)/64 ≤ V z := by
    have H := measured_two_deep_variance T e
      (Function.update (zeroRows T) k z.1) (Function.update (zeroRows T) k z.2) n d S K hK hlocal
    change 2*p*(1-p) ≤ 64*V z at H
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<64)).mpr
    linarith only [H]
  unfold mixedLevels
  rw [mixt_product_real]
  change 2*p*(1-p) ≤ 64 * ∑ z, W z * V z
  have H := Finset.sum_le_sum (s:=Finset.univ)
    (fun z _ => mul_le_mul_of_nonneg_left (HL z) (by
      exact mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg : 0 ≤ W z))
  rw [←Finset.sum_mul,show (∑ z, W z)=1 from wt_prod_sum (hw k) (hw k),one_mul] at H
  linarith

theorem empirical_mixed_cylinder_mass {n : Nat}
    (w : ∀ k, Row T k → ℝ≥0∞) (hw : ∀ k, ∑ r, w k r=1)
    (d K : Nat) (S : Set (TapePair Letter)) (hK : K ≤ widthAt T e n)
    (hlocal : ∀ x y : TapePair Letter, equalOnRadius K x y → (x ∈ S ↔ y ∈ S)) :
    let k := n+1+d
    let p := mean (lowScore T e (n:=n) S)
    |p-((mixedLevels T e w hw k).prod (mixedLevels T e w hw k) : Measure (TapePair Letter)).real S| ≤
      4/(Scale.R (n+1):ℝ) := by
  intro k p
  let q := (4:ℝ)/(Scale.R (n+1):ℝ)
  let V (z : Row T k × Row T k) :=
    ((originalRowAt T e k z.1).prod (originalRowAt T e k z.2) : Measure (TapePair Letter)).real S
  let W (z : Row T k × Row T k) := (w k z.1).toReal*(w k z.2).toReal
  have H (z) : |p-V z| ≤ q := empirical_two_cylinder_mass T e
    (Function.update (zeroRows T) k z.1) (Function.update (zeroRows T) k z.2) d K S hK hlocal
  have ha z : p-q ≤ V z := by linarith [(abs_le.mp (H z)).2]
  have hb z : V z ≤ p+q := by linarith [(abs_le.mp (H z)).1]
  have h := weighted_interval (u:=W)
    (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (wt_prod_sum (hw k) (hw k)) ha hb
  unfold mixedLevels
  rw [mixt_product_real]
  change |p-∑ z, W z * V z| ≤ q
  exact abs_le.mpr ⟨by linarith [h.2],by linarith [h.1]⟩

#print axioms measured_mixed_variance
#print axioms empirical_mixed_cylinder_mass
end ToralAbC.Nested.Descent.Shift.Paired
