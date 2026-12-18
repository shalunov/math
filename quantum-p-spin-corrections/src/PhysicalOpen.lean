module

public import PhysicalTrace
@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Finset Matrix NormedSpace
namespace Paper3.PhysicalGlue
open Paper3.Labels Paper3.Cut
variable {n : ℕ}

theorem openReward_nonneg (p : ℕ) (V : Spin n → ℝ) (L α η : ℝ)
    (k : Profile n) (x y : Spin n) :
    0 ≤ physicalOpenReward p V L α η k x y :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem openMatrix_nonneg (p : ℕ) (V : Spin n → ℝ) {Γ : ℝ} (hΓ : 0 ≤ Γ) (L α η : ℝ)
    (k : Profile n) (x y : Spin n) : 0 ≤ physicalOpenMatrix p V Γ L α η k x y := by
  unfold physicalOpenMatrix
  simp only [Matrix.of_apply]
  split
  · exact mul_nonneg (div_nonneg (pow_nonneg hΓ _) (by unfold profileFactor; positivity))
      (openReward_nonneg p V L α η k x y)
  · exact le_rfl

theorem openReward_le (p : ℕ) (V : Spin n → ℝ) {L : ℝ} (hL : 0 ≤ L) (α η : ℝ)
    (k : Profile n) (x y : Spin n) :
    physicalOpenReward p V L α η k x y ≤ Labels.reward V (site k) x L := by
  unfold physicalOpenReward Labels.reward
  exact integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) (work_exp_int V (site k) x hL)

theorem openCount_walk (p : ℕ) (V : Spin n → ℝ) {Γ L : ℝ} (hΓ : 0 ≤ Γ) (hL : 0 ≤ L)
    (α η : ℝ) {k : Profile n} :
    ∀ x y : Spin n, physicalOpenMatrix p V Γ L α η k x y ≤
      Γ^(∑ i,k i)*walk V x (∑ i,k i) k y L := by
  intro x y
  let _ : LinearOrder (Marks k) :=
    LinearOrder.lift' (Fintype.equivFin (Marks k)) (Fintype.equivFin _).injective
  have hc : Fintype.card (Marks k) = ∑ i,k i := by rw [← sum_multiplicity (site k),site_count]
  have hh := by_profile V x (∑ i,k i) (site k) hc y hL
  rw [endpoint,site_count] at hh
  have hF : 0 < profileFactor k := factorials_pos k
  unfold physicalOpenMatrix
  simp only [Matrix.of_apply]
  by_cases hxy : finalSpin (site k) x = y
  · rw [if_pos hxy] at hh ⊢
    have hw := (openReward_le p V hL α η k x y).trans_eq hh
    change _ ≤ profileFactor k * walk V x (∑ i,k i) k y L at hw
    have hstep := (div_le_iff₀ hF).mpr (by simpa [mul_comm] using hw)
    simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left hstep (pow_nonneg hΓ (∑ i,k i))
  · rw [if_neg hxy] at hh ⊢
    have hw : walk V x (∑ i,k i) k y L = 0 :=
      (mul_eq_zero.mp hh.symm).resolve_left hF.ne'
    rw [hw,mul_zero]

def physicalOpenGrade (p : ℕ) (V : Spin n → ℝ) (Γ L α η : ℝ) (j : ℕ) :
    Matrix (Spin n) (Spin n) ℝ :=
  ∑ k ∈ allCounts n j, physicalOpenMatrix p V Γ L α η k

theorem grade_dominated (p : ℕ) (V : Spin n → ℝ) {Γ L : ℝ} (hΓ : 0 ≤ Γ) (hL : 0 ≤ L)
    (α η : ℝ) (j : ℕ) (x y : Spin n) :
    0 ≤ physicalOpenGrade p V Γ L α η j x y ∧
      physicalOpenGrade p V Γ L α η j x y ≤ loopTerm V Γ L y x j := by
  unfold physicalOpenGrade
  simp only [Matrix.sum_apply]
  refine ⟨sum_nonneg (fun k _ => openMatrix_nonneg p V hΓ L α η k x y),?_⟩
  have he : loopTerm V Γ L y x j = Γ^j * loopTerm V 1 L y x j := by
    unfold loopTerm
    rw [iter_scale]
    ring
  rw [he,← counts_kernel,mul_sum]
  apply sum_le_sum
  intro k hk
  simpa only [mem_counts.mp hk] using openCount_walk p V hΓ hL α η (k:=k) x y

theorem physical_open_summable (p : ℕ) (V : Spin n → ℝ) {Γ L : ℝ}
    (hΓ : 0 ≤ Γ) (hL : 0 ≤ L) (α η : ℝ) (x y : Spin n) :
    Summable (fun j => physicalOpenGrade p V Γ L α η j x y) := by
  apply Summable.of_nonneg_of_le (fun j => (grade_dominated p V hΓ hL α η j x y).1)
    (fun j => (grade_dominated p V hΓ hL α η j x y).2)
  exact (ordered_kernelV V hL hΓ y x).summable

def physicalOpenKernel (p : ℕ) (V : Spin n → ℝ) (Γ L α η : ℝ) : Matrix (Spin n) (Spin n) ℝ :=
  Matrix.of fun x y => ∑' j, physicalOpenGrade p V Γ L α η j x y

theorem physical_open_cap_limit (p : ℕ) (V : Spin n → ℝ) {Γ L : ℝ}
    (hΓ : 0 ≤ Γ) (hL : 0 ≤ L) (α η : ℝ) (x y : Spin n) :
    Tendsto (fun K => ∑ j ∈ range K, physicalOpenGrade p V Γ L α η j x y) atTop
      (𝓝 (physicalOpenKernel p V Γ L α η x y)) :=
  (physical_open_summable p V hΓ hL α η x y).hasSum.tendsto_sum_nat

#print axioms grade_dominated
#print axioms physical_open_cap_limit
end Paper3.PhysicalGlue

