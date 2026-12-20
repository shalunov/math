module
public import SKJointKMSFold
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped ENNReal Classical
namespace SKJointKMS

variable {I A : Type*}

/-- A genuine positive atomic measure on the common transition frequencies.
Distinct transitions at the same frequency add, including exactly zero. -/
def atoms (mass freq : I→ℝ) : Measure ℝ :=
  Measure.sum fun j => ENNReal.ofReal (mass j) • Measure.dirac (freq j)

theorem atoms_nonnegative [Countable I] (mass freq : I→ℝ) (h : ∀ j, 0≤freq j) :
    ∀ᵐ x ∂atoms mass freq, 0≤x := by
  apply Measure.ae_sum_iff.mpr
  intro j
  exact Measure.ae_smul_measure ((ae_dirac_iff
    (measurableSet_le measurable_const measurable_id)).mpr (h j)) _

theorem atoms_apply (mass freq : I→ℝ) {Q : Set ℝ} (hQ : MeasurableSet Q)
    (hpos : ∀ j, 0≤mass j) (hSum : Summable mass) :
    atoms mass freq Q = ENNReal.ofReal (∑' j, if freq j∈Q then mass j else 0) := by
  classical
  let w := fun j => if freq j∈Q then mass j else 0
  have hw (j : I) : 0≤w j := by by_cases hj : freq j∈Q <;> simp [w,hj,hpos j]
  have hl (j : I) : w j≤mass j := by by_cases hj : freq j∈Q <;> simp [w,hj,hpos j]
  have hsw := Summable.of_nonneg_of_le hw hl hSum
  unfold atoms
  rw [Measure.sum_apply _ hQ, ENNReal.ofReal_tsum_of_nonneg hw hsw]
  apply tsum_congr
  intro j
  rw [Measure.smul_apply,Measure.dirac_apply' (freq j) hQ,smul_eq_mul]
  by_cases hj : freq j∈Q <;> simp [w,hj]

theorem atoms_univ (mass freq : I→ℝ) (hpos : ∀ j, 0≤mass j) (hSum : Summable mass) :
    atoms mass freq Set.univ = ENNReal.ofReal (∑' j, mass j) := by
  simpa only [Set.mem_univ,if_true] using atoms_apply mass freq MeasurableSet.univ hpos hSum

theorem atoms_isFinite (mass freq : I→ℝ) (hpos : ∀ j, 0≤mass j) (hSum : Summable mass) :
    IsFiniteMeasure (atoms mass freq) :=
  ⟨(atoms_univ mass freq hpos hSum).trans_lt ENNReal.ofReal_lt_top⟩

theorem atoms_integral [Countable I] (mass freq : I→ℝ) {f : ℝ→ℝ}
    (hpos : ∀ j, 0≤mass j) (hSum : Summable (fun j => mass j*‖f (freq j)‖)) :
    (∫ x, f x ∂atoms mass freq) = ∑' j, mass j*f (freq j) := by
  unfold atoms
  simpa only [ENNReal.toReal_ofReal (hpos _),smul_eq_mul] using
    (integral_sum_dirac_eq_tsum (c:=fun j=>ENNReal.ofReal (mass j)) (x:=freq)
      (f:=f) (fun _=>ENNReal.ofReal_ne_top)
      (by simpa only [ENNReal.toReal_ofReal (hpos _)] using hSum))

/-- Unscaled matrix elements of a real linear combination of the actual
observable family (spin together with all retained oscillator coordinates). -/
def amplitude [Fintype A] (a : A→I→I→ℝ) (u : A→ℝ) (i j : I) :=
  ∑ k, u k*a k i j

def squareGram [Fintype A] (a : A→I→I→ℝ) (u : A→ℝ) (i j : I) :=
  amplitude a u i j ^ 2

theorem amp_symm [Fintype A] {a : A→I→I→ℝ}
    (h : ∀ k i j, a k i j=a k j i) (u : A→ℝ) (i j : I) :
    amplitude a u i j=amplitude a u j i := by
  unfold amplitude
  exact Finset.sum_congr rfl (fun k _ => by rw [h k i j])

/-- Only the individual Gibbs second moments need be summable. The finite
spin/force family then supplies every Gram-test moment by Cauchy--Schwarz. -/
theorem square_edge_summable [Fintype A] (β : ℝ) (E : I→ℝ)
    (a : A→I→I→ℝ) (u : A→ℝ)
    (h : ∀ k, Summable fun j : I×I => edge β (E j.1) (E j.2)*(a k j.1 j.2)^2) :
    Summable (edgeMass β E (squareGram a u)) := by
  have hsum : Summable (fun j : I × I => ∑ k, edge β (E j.1) (E j.2) * (a k j.1 j.2)^2) :=
    summable_sum (fun k _ => h k)
  have hbound := hsum.mul_left (∑ k, (u k)^2)
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hbound
  · dsimp [edgeMass,squareGram]
    exact mul_nonneg (edge_nonneg ..) (sq_nonneg _)
  · dsimp [edgeMass,squareGram,amplitude]
    rw [← Finset.mul_sum,← mul_assoc,mul_comm (∑ k, u k^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (fun k=>a k j.1 j.2))
      (edge_nonneg ..)

/-- The exact Gibbs normalization is the positive partition Z; there is no
ad hoc renormalization of force observations. -/
def gramLaw [Fintype A] (β Z : ℝ) (E : I→ℝ)
    (a : A→I→I→ℝ) (u : A→ℝ) : Measure ℝ :=
  atoms (fun j => edgeMass β E (squareGram a u) j / Z) (frequency E)

theorem gramLaw_finite [Fintype A] {β Z : ℝ} (hZ : 0<Z) (E : I→ℝ)
    (a : A→I→I→ℝ) (u : A→ℝ)
    (h : ∀ k, Summable fun j : I×I => edge β (E j.1) (E j.2)*(a k j.1 j.2)^2) :
    IsFiniteMeasure (gramLaw β Z E a u) := by
  unfold gramLaw
  refine atoms_isFinite _ _ (fun j => ?_) ((square_edge_summable β E a u h).div_const Z)
  exact div_nonneg (mul_nonneg (edge_nonneg ..) (sq_nonneg _)) hZ.le

/-- This is the finite-temperature positive joint Gram law, with the
actual normalized countable trace correlation as its folded transform.
The eigenvalues and matrix-entry moments come from the physical frame. -/
theorem gramLaw_kms [Countable I] [Fintype A] {β t Z : ℝ}
    (ht : 0≤t) (hb : t≤β) (hZ : 0<Z)
    (E : I→ℝ) (a : A→I→I→ℝ) (u : A→ℝ)
    (hs : ∀ k i j, a k i j=a k j i)
    (h : ∀ k, Summable fun j : I×I => edge β (E j.1) (E j.2)*(a k j.1 j.2)^2) :
    (∫ x, fold β t x ∂gramLaw β Z E a u) =
      (∑' j, raw β t E (squareGram a u) j)/Z := by
  let w := edgeMass β E (squareGram a u)
  have hs0 (j : I×I) : 0≤w j := mul_nonneg (edge_nonneg ..) (sq_nonneg _)
  have hr := square_edge_summable β E a u h
  have hW : Summable (fun j => w j/Z) := hr.div_const Z
  have hm : Summable (fun j => (w j/Z)*‖fold β t (frequency E j)‖) := by
    apply Summable.of_nonneg_of_le (fun j=>mul_nonneg (div_nonneg (hs0 j) hZ.le) (norm_nonneg _)) _ hW
    intro j
    rw [Real.norm_eq_abs,abs_of_nonneg (fold_nonneg ..)]
    exact mul_le_of_le_one_right (div_nonneg (hs0 j) hZ.le) (fold_le_one ht hb (abs_nonneg _))
  have hraw : Summable (fun j : I×I => edge β (E j.1) (E j.2)*|squareGram a u j.1 j.2|) := by
    have hSq (i j : I) : |squareGram a u i j|=squareGram a u i j :=
      abs_of_nonneg (sq_nonneg (amplitude a u i j))
    simp_rw [hSq]
    exact hr
  rw [gramLaw,atoms_integral _ _ (fun j=>div_nonneg (hs0 j) hZ.le) hm,
    raw_tsum_fold ht hb E (squareGram a u)
      (fun i j => congrArg (fun x : ℝ => x^2) (amp_symm hs u i j)) hraw,
    ← tsum_div_const]
  apply tsum_congr
  intro j
  dsimp [w]
  ring

end SKJointKMS
end
end

#print axioms SKJointKMS.atoms_apply
#print axioms SKJointKMS.atoms_integral
#print axioms SKJointKMS.gramLaw_finite
#print axioms SKJointKMS.gramLaw_kms
