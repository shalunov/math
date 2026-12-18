module

public import PhysicalReflect
public import PhysicalOpen
@[expose] public section

noncomputable section
open MeasureTheory Finset Matrix
namespace Paper3.PhysicalGlue
open Paper3.Labels
variable {n : ℕ}

theorem reflect_open_reward (p : ℕ) (V : Spin n → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (α η : ℝ) (k : Profile n) (x : Spin n) :
    physicalOpenReward p V L α η k (finalSpin (site k) x) x =
      physicalOpenReward p V L α η k x (finalSpin (site k) x) := by
  let y := finalSpin (site k) x
  let A := frozenBlockMask p L α η k y x
  let B := frozenBlockMask p L α η k x y
  let F : (OpenSlots k → ℝ) → ℝ := A.indicator (fun u => Real.exp (work V (site k) y L u))
  have hA : MeasurableSet A := frozenBlockMask_meas p L α η k y x
  have hB : MeasurableSet B := frozenBlockMask_meas p L α η k x y
  have hF : Measurable F := (work_meas V (site k) y L).exp.indicator hA
  let μ := Latest.rect (OpenSlots k) L
  have hp : MeasurePreserving (reflectClocks L) μ μ := reflect_rect_preserves L
  change (∫ u in A, Real.exp (work V (site k) y L u) ∂μ) =
    ∫ u in B, Real.exp (work V (site k) x L u) ∂μ
  rw [← integral_indicator hA,← integral_indicator hB]
  change (∫ u, F u ∂μ) = _
  rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hF.aestronglyMeasurable,hp.map_eq]
  apply integral_congr_ae
  apply ae_of_all
  intro u
  have hm : reflectClocks L u ∈ A ↔ u ∈ B := reflect_frozen_mask p k x u hL α η
  have hw : work V (site k) y L (reflectClocks L u) = work V (site k) x L u :=
    reflect_work V (site k) x u hL
  by_cases h : u ∈ B <;> simp [F,hm,h,hw]

theorem physicalOpenMatrix_symm (p : ℕ) (V : Spin n → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (Γ α η : ℝ) (k : Profile n) (x y : Spin n) :
    physicalOpenMatrix p V Γ L α η k x y = physicalOpenMatrix p V Γ L α η k y x := by
  by_cases h : finalSpin (site k) x = y
  · subst y
    simp only [physicalOpenMatrix,Matrix.of_apply]
    simp only [if_true,if_pos (reflected_final (site k) x),reflect_open_reward p V hL α η k x]
  · have h' : finalSpin (site k) y ≠ x := by
      intro he
      apply h
      rw [← he,reflected_final]
    simp [physicalOpenMatrix,h,h']

theorem physicalOpenKernel_hermitian (p : ℕ) (V : Spin n → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (Γ α η : ℝ) : (physicalOpenKernel p V Γ L α η).IsHermitian := by
  unfold Matrix.IsHermitian
  ext x y
  simp only [Matrix.conjTranspose_apply,star_trivial,physicalOpenKernel,Matrix.of_apply,physicalOpenGrade,Matrix.sum_apply]
  apply tsum_congr
  intro j
  apply sum_congr rfl
  intro k _
  exact physicalOpenMatrix_symm p V hL Γ α η k y x

#print axioms reflect_open_reward
#print axioms physicalOpenKernel_hermitian
end Paper3.PhysicalGlue

