module
public import SKMSelectedTest

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}


def lightLog (μ : Measure P) (f : P → ℝ) :=
  Measurable f ∧ ∀ a : ℝ, Integrable (fun x => Real.exp (a*f x)) μ

omit [IsProbabilityMeasure μ] in
theorem light_int (h : lightLog μ f) : Integrable f μ := by
  refine ((h.2 1).add (h.2 (-1))).mono' h.1.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs,Pi.add_apply,one_mul,neg_mul]
  rw [abs_le]
  constructor <;> linarith [Real.add_one_le_exp (f x), Real.add_one_le_exp (-f x),
    Real.exp_pos (f x),Real.exp_pos (-f x)]

omit [IsProbabilityMeasure μ] in
theorem light_dom {F : P → ℝ} (h : lightLog μ f) (m : Measurable F)
    (a : ∀ x, |F x| ≤ |f x| + B) : lightLog μ F := by
  refine ⟨m, fun t => (((h.2 |t|).add (h.2 (-|t|))).mul_const
    (Real.exp (|t| * B))).mono' (measurable_const.mul m).exp.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)⟩
  rw [Real.norm_eq_abs,Real.abs_exp,Pi.add_apply]
  have b : t*F x ≤ |t| * (|f x| + B) := (le_abs_self (t*F x)).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left (a x) (abs_nonneg _))
  rw [mul_add] at b
  refine (Real.exp_le_exp.mpr b).trans ?_
  rw [Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rcases le_total 0 (f x) with p|p
  · rw [abs_of_nonneg p];exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [abs_of_nonpos p,mul_neg,neg_mul]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem light_const (μ : Measure P) [IsProbabilityMeasure μ] (a : ℝ) :
    lightLog μ (fun _ => a) := ⟨measurable_const,fun _ => integrable_const _⟩

omit [IsProbabilityMeasure μ] in
theorem light_add (h : lightLog μ f) (u : lightLog μ g) :
    lightLog μ (fun x => f x + g x) := by
  refine ⟨h.1.add u.1,fun t => ((h.2 (2*t)).add (u.2 (2*t))).mono'
    (measurable_const.mul (h.1.add u.1)).exp.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)⟩
  rw [Real.norm_eq_abs,Real.abs_exp,Pi.add_apply]
  rcases le_total (t*f x) (t*g x) with p|p
  · exact (Real.exp_le_exp.mpr (by linarith : t*(f x+g x) ≤ 2*t*g x)).trans
      (le_add_of_nonneg_left (Real.exp_pos _).le)
  exact (Real.exp_le_exp.mpr (by linarith : t*(f x+g x) ≤ 2*t*f x)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)

theorem light_sum {F : I → P → ℝ} (h : ∀ i, lightLog μ (F i)) :
    lightLog μ (fun x => ∑ i, F i x) := by
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simpa using light_const μ 0
  | @insert i s e ih =>
    simp_rw [Finset.sum_insert e]
    exact light_add (h i) ih

theorem light_wind (u : I → ℝ) : lightLog (white I) (fun g => ∑ i, u i * g i) := by
  refine ⟨by fun_prop,fun t => ?_⟩
  by_contra h
  have e := white_laplace (fun i => t*u i) 0
  simp only [add_zero,mul_assoc,← Finset.mul_sum] at e
  exact (Real.exp_pos _).ne' (e.symm.trans (integral_undef h))

-- REPORTS
end SK
end
end
#check SK.light_int
#print axioms SK.light_int
#check SK.light_dom
#print axioms SK.light_dom
#check SK.light_const
#print axioms SK.light_const
#check SK.light_add
#print axioms SK.light_add
#check SK.light_sum
#print axioms SK.light_sum
#check SK.light_wind
#print axioms SK.light_wind
