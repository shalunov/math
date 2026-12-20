module
public import SKBondLaplace

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

theorem exp_center_le {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
    {f : P → ℝ} (a : Integrable f μ) (b : Integrable (fun p => Real.exp (f p)) μ) :
    Real.exp (∫ p, f p ∂μ) ≤ ∫ p, Real.exp (f p) ∂μ := by
  let y := ∫ p, f p ∂μ
  have c (p) : Real.exp y * (f p - y + 1) ≤ Real.exp (f p) := by
    have k := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f p-y)) (Real.exp_pos y).le
    rwa [← Real.exp_add,add_sub_cancel] at k
  have i := a.sub (integrable_const y)
  have l := integral_mono ((i.add (integrable_const 1)).const_mul (Real.exp y)) b c
  simp only [Pi.add_apply,Pi.sub_apply,integral_const_mul] at l
  rw [integral_add (f:=fun p => f p-y) i (integrable_const _),
    integral_sub a (integrable_const _)] at l
  simpa [y] using l

theorem centered_mgf {p : Sample n → ℝ} {L : ℝ} (m : Measurable p)
    (a : Integrable p (disorder n)) (h : EdgeBound p L) (t : ℝ) :
    let g := fun x => Real.exp (t*(p x - ∫ y, p y ∂disorder n))
    Integrable g (disorder n) ∧ (∫ x, g x ∂disorder n) ≤ Real.exp (n^2*(|t| * L)^2) := by
  obtain ⟨i,r⟩ := edge_mgf m h t
  rw [integral_prod _ i] at r
  have d : ∀ᵐ x ∂disorder n, Real.exp (t*(p x - ∫ y, p y ∂disorder n)) ≤
      ∫ y, Real.exp (t*(p x-p y)) ∂disorder n := by
    filter_upwards [i.prod_right_ae] with x j
    have v := exp_center_le (f:=fun y => t*(p x-p y))
      (((integrable_const _).sub a).const_mul t) j
    rw [integral_const_mul,integral_sub (integrable_const _) a] at v
    simpa using v
  have u := i.integral_prod_left.mono'
    (measurable_const.mul (m.sub measurable_const)).exp.aestronglyMeasurable
    (d.mono fun x l => by rw [Real.norm_of_nonneg (Real.exp_pos _).le];exact l)
  exact ⟨u,(integral_mono_ae u i.integral_prod_left d).trans r⟩

theorem upper_deviation {p : Sample n → ℝ} {L : ℝ} (m : Measurable p)
    (a : Integrable p (disorder n)) (h : EdgeBound p L) {t : ℝ} (ht : 0 < t) (δ : ℝ) :
    (disorder n).real {x | δ ≤ p x - ∫ y, p y ∂disorder n} ≤
      Real.exp (n^2*(|t| * L)^2 - t*δ) := by
  obtain ⟨i,r⟩ := centered_mgf m a h t
  rw [Real.exp_sub,le_div_iff₀' (Real.exp_pos _)]
  have u := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) i (Real.exp (t*δ))
  simp only [Real.exp_le_exp,mul_le_mul_iff_right₀ ht] at u
  exact u.trans r

-- REPORTS
end SK
end
end
#check SK.exp_center_le
#print axioms SK.exp_center_le
#check SK.centered_mgf
#print axioms SK.centered_mgf
#check SK.upper_deviation
#print axioms SK.upper_deviation
