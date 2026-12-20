module
public import SKCylinder

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

open Matrix
variable {Γ β : ℝ}

def reflectedPair (β : ℝ) (F : (ℝ → Cube n) → ℝ) (p : History n) : ℝ :=
  F (spinPath p) * F (fun t => spinPath p (β-t))

theorem expand_pair {S : Finset ℝ} {F : (ℝ → Cube n) → ℝ} (hf : DependsAt S F)
    (β : ℝ) (p : History n) :
    (reflectedPair β F p : ℂ) = ∑ g : ↥S → Cube n, ∑ h : ↥S → Cube n,
      observe (spinPath p) (testPlan S F g ++ mirror β (testPlan S F h)) := by
  simp only [observe_append,observe_mirror,← Finset.mul_sum,← star_sum,test_eval hf,
    ← Finset.sum_mul,reflectedPair,Complex.ofReal_mul]
  rw [Complex.star_def,Complex.conj_ofReal]

theorem pair_int {S : Finset ℝ} {F : (ℝ → Cube n) → ℝ} (hf : DependsAt S F)
    (β : ℝ) (ν : Measure (History n)) [IsFiniteMeasure ν] :
    Integrable (reflectedPair β F) ν := by
  have e : Integrable (fun p => (reflectedPair β F p : ℂ)) ν := by
    simp_rw [expand_pair hf]
    exact integrable_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ => obs_int _ _)
  exact e.re

theorem mirror_trace (d : Cube n → ℝ) (hg : 0 ≤ Γ) (hb : 0 < β) {m r : Plan n}
    (a : ordered (β/2) 0 m) (b : ordered (β/2) 0 r) :
    (∫ p, observe (spinPath p) (m ++ mirror β r) ∂gibbsLoops d Γ β) =
    trace (markedM d Γ (β/2) 0 m * star (markedM d Γ (β/2) 0 r)) /
      partition (basis d Γ) β := by
  have l := mirror_order β b
  have e := mirror_matrix d Γ β 0 (β/2) r
  rw [sub_zero,show β-β/2=β/2 by ring] at l e
  rw [ordered_trace d hg hb.le (order_split _ _ _ a l),marked_split d Γ _ (β/2),e]

theorem trace_square (A : Mat (Cube n)) :
    trace (A * star A) = ((∑ i, ∑ j, ‖A i j‖^2 : ℝ) : ℂ) := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj',Complex.ofReal_sum,Complex.ofReal_pow]

theorem cylinder_square (d : Cube n → ℝ) (hg : 0 ≤ Γ) (hb : 0 < β)
    {S : Finset ℝ} (hs : ∀ t ∈ S, t ∈ Icc 0 (β/2)) {F : (ℝ → Cube n) → ℝ}
    (hf : DependsAt S F) :
    (∫ p, reflectedPair β F p ∂gibbsLoops d Γ β) =
      (∑ i, ∑ j, ‖(∑ g : ↥S → Cube n, markedM d Γ (β/2) 0 (testPlan S F g)) i j‖^2) /
        partition (basis d Γ) β := by
  have := gibbs_probability d hg hb.le
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_div,← trace_square]
  simp_rw [expand_pair hf]
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ fun _ _ => obs_int _ _)]
  simp_rw [integral_finsetSum _ (fun _ _ => obs_int _ _)]
  simp only [star_sum,Finset.sum_mul,Finset.mul_sum,Matrix.trace_sum,Finset.sum_div,
    mirror_trace d hg hb (test_order hb hs F _) (test_order hb hs F _)]
  exact Finset.sum_comm

theorem finite_reflection (d : Cube n → ℝ) (hg : 0 ≤ Γ) (hb : 0 < β)
    {S : Finset ℝ} (hs : ∀ t ∈ S, t ∈ Icc 0 (β/2)) {F : (ℝ → Cube n) → ℝ}
    (hf : DependsAt S F) :
    0 ≤ ∫ p, reflectedPair β F p ∂gibbsLoops d Γ β := by
  rw [cylinder_square d hg hb hs hf]
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (partition_pos ..).le

-- REPORTS
end SK
end
end
#check SK.expand_pair
#print axioms SK.expand_pair
#check SK.pair_int
#print axioms SK.pair_int
#check SK.mirror_trace
#print axioms SK.mirror_trace
#check SK.trace_square
#print axioms SK.trace_square
#check SK.cylinder_square
#print axioms SK.cylinder_square
#check SK.finite_reflection
#print axioms SK.finite_reflection
