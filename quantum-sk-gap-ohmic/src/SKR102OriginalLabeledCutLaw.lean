module

public import SKR102OriginalLabeledCut

@[expose] public section


noncomputable section
open MeasureTheory Set Filter Micro Finset
open scoped ENNReal BigOperators
namespace SK
open PhysicalRenewal.Mehl

def r102ClosedTwoSlabComponent {n p q : ℕ} (Γ β τ : ℝ) (x : Cube n)
    (l : Fin p→Fin n) (r : Fin q→Fin n) : Measure (History n) :=
  if (∀ j,Even (r102LabelHits l j) ↔ Even (r102LabelHits r j)) then
    (ENNReal.ofReal (Γ^p)*ENNReal.ofReal (Γ^q)) •
      (r102TwoSlabAbsoluteMeasure p q β τ).map (r102TwoSlabJoinedRecord τ x l r)
  else 0

/-- Original Gibbs free reference expressed with its actual retained
two-slab calendar. All sites are labeled; the common scalar normalization
is the original entire-circle free partition. -/
def r102CutFreeLoops (n : ℕ) (Γ β τ : ℝ) : Measure (History n) :=
  ENNReal.ofReal ((partition (basis (0 : Cube n→ℝ) Γ) β)⁻¹) •
    Measure.sum (fun x : Cube n=>Measure.sum (fun w : ℕ×ℕ=>
      Measure.sum (fun l : Fin w.1→Fin n=>Measure.sum (fun r : Fin w.2→Fin n=>
        r102ClosedTwoSlabComponent Γ β τ x l r))))

theorem r102_cut_freeLoops_lintegral {n : ℕ} (Γ β τ : ℝ)
    (hΓ : 0≤Γ) (hτ : 0≤τ) (hτβ : τ≤β) (F : History n→ℝ≥0∞)
    (me : Measurable F) :
    ∫⁻ a,F a ∂r102CutFreeLoops n Γ β τ = ∫⁻ a,F a ∂freeLoops n Γ β := by
  rw [r102_original_freeLoops_twoSlab_lintegral Γ β τ hΓ hτ hτβ F me,
    r102CutFreeLoops,lintegral_smul_measure,lintegral_sum_measure]
  congr 1
  apply tsum_congr
  intro x
  rw [lintegral_sum_measure]
  apply tsum_congr
  intro w
  rw [lintegral_sum_measure,tsum_fintype,mul_sum]
  apply sum_congr rfl
  intro l _
  rw [lintegral_sum_measure,tsum_fintype,mul_sum]
  apply sum_congr rfl
  intro r _
  unfold r102ClosedTwoSlabComponent
  by_cases h : ∀ j,Even (r102LabelHits l j) ↔ Even (r102LabelHits r j)
  · rw [if_pos h,lintegral_smul_measure,lintegral_map me
      (r102_twoSlab_joined_record_meas hτ hτβ x l r)]
    simp only [if_pos h,smul_eq_mul]
  · simp only [if_neg h,lintegral_zero_measure,lintegral_zero,mul_zero]

/-- Exact equality of actual history measures. The same joined calendar
may therefore be used for a nonnegative, signed, or Bochner expectation;
the identity does not reset or reweight either slab on its own. -/
theorem r102_original_freeLoops_eq_twoSlab {n : ℕ} (Γ β τ : ℝ)
    (hΓ : 0≤Γ) (hτ : 0≤τ) (hτβ : τ≤β) :
    freeLoops n Γ β = r102CutFreeLoops n Γ β τ := by
  ext S ms
  have h := r102_cut_freeLoops_lintegral Γ β τ hΓ hτ hτβ
    (S.indicator (fun _ : History n=>(1:ℝ≥0∞))) (measurable_const.indicator ms)
  simpa only [lintegral_indicator ms,lintegral_const,one_mul,Measure.restrict_apply_univ]
    using h.symm

end SK

#print axioms SK.r102_cut_freeLoops_lintegral
#print axioms SK.r102_original_freeLoops_eq_twoSlab

