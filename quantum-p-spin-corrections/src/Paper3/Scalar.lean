module

public import Paper3.Annealed
@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Finset
namespace Paper3.Conc
abbrev normal := gaussianReal 0 1
def Lip (f : ℝ → ℝ) (c : ℝ) := ∀ x y, |f x - f y| ≤ |c*(x-y)|

theorem mg (c : ℝ) :
    (∫ x, Real.exp (c*x) ∂normal) = Real.exp (c^2/2) := by
  change mgf (fun x : ℝ => x) (gaussianReal 0 1) c = _
  rw [mgf_fun_id_gaussianReal]; simp

theorem mg_int (c : ℝ) : Integrable (fun x => Real.exp (c*x)) normal := by
  apply Integrable.of_integral_ne_zero
  rw [mg]; exact (Real.exp_pos _).ne'

theorem lip_int {f : ℝ → ℝ} {c : ℝ} (hm : Measurable f) (hf : Lip f c) :
    Integrable f normal := by
  have h : Integrable id normal := (memLp_id_gaussianReal 1).integrable (by simp)
  apply ((h.norm.const_mul |c|).add (integrable_const |f 0|)).mono' hm.aestronglyMeasurable
  apply ae_of_all
  intro x
  have h1 := hf x 0
  rw [sub_zero,abs_mul] at h1
  simp only [Pi.add_apply,id_eq,Real.norm_eq_abs]
  have ht := abs_add_le (f x - f 0) (f 0)
  rw [sub_add_cancel] at ht
  exact ht.trans (add_le_add_left h1 _)

theorem lip_exp {f : ℝ → ℝ} {c : ℝ} (hm : Measurable f) (hf : Lip f c) :
    Integrable (fun x => Real.exp (f x)) normal := by
  apply (((mg_int c).add (mg_int (-c))).const_mul (Real.exp (f 0))).mono'
    hm.exp.aestronglyMeasurable
  apply ae_of_all
  intro x
  have hi := Real.cosh_le_cosh.mpr (hf x 0)
  rw [sub_zero,Real.cosh_eq,Real.cosh_eq] at hi
  have h : Real.exp (f x - f 0) ≤ Real.exp (c*x)+Real.exp (-(c*x)) := by
    linarith [Real.exp_pos (-(f x-f 0))]
  simp only [Pi.add_apply,Real.norm_eq_abs,Real.abs_exp,neg_mul]
  rw [Real.exp_sub,div_le_iff₀ (Real.exp_pos _)] at h
  rw [mul_comm]; exact h

theorem jensen {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hi : Integrable f μ) (he : Integrable (fun x => Real.exp (f x)) μ) :
    Real.exp (∫ x, f x ∂μ) ≤ ∫ x, Real.exp (f x) ∂μ := by
  let a := ∫ x, f x ∂μ
  have h := integral_mono (hi.add (integrable_const (1-a))) (he.div_const (Real.exp a))
    (fun x => by
      have hx := Real.add_one_le_exp (f x - a)
      rw [Real.exp_sub] at hx
      simp only [Pi.add_apply]; linarith)
  simp only [Pi.add_apply] at h
  rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul,integral_div] at h
  apply (one_le_div (Real.exp_pos _)).mp
  unfold a at h; linarith

def cross (f : ℝ → ℝ) (z : ℝ × ℝ) :=
  Real.exp (f z.1) * Real.exp (-f z.2) + Real.exp (-f z.1) * Real.exp (f z.2)
theorem cross_law {f : ℝ → ℝ} (h : Integrable (fun x => Real.exp (f x)) normal)
    (h' : Integrable (fun x => Real.exp (-f x)) normal) :
    Integrable (cross f) (normal.prod normal) ∧
    (∫ z, cross f z ∂normal.prod normal) =
    2 * ((∫ x, Real.exp (f x) ∂normal) * ∫ x, Real.exp (-f x) ∂normal) := by
  refine ⟨(h.mul_prod h').add (h'.mul_prod h),?_⟩
  unfold cross
  rw [integral_add (h.mul_prod h') (h'.mul_prod h),integral_prod_mul (fun x => Real.exp (f x)) (fun x => Real.exp (-f x)),
    integral_prod_mul (fun x => Real.exp (-f x)) (fun x => Real.exp (f x))]
  ring

theorem scalar_bound {f : ℝ → ℝ} {c : ℝ} (hm : Measurable f) (hf : Lip f c) :
    (∫ x, Real.exp (f x) ∂normal) ≤ Real.exp (c^2) * Real.exp (∫ x, f x ∂normal) := by
  have hn : Lip (fun x => -f x) c := by
    intro x y; dsimp only; rw [neg_sub_neg,abs_sub_comm]; exact hf x y
  have hip := lip_exp hm hf
  have hin := lip_exp hm.neg hn
  obtain ⟨hi,he⟩ := cross_law hip hin
  have hlin : Integrable (fun x => Real.exp (-(c*x))) normal := by
    simp_rw [← neg_mul]; exact mg_int _
  obtain ⟨hl,hel⟩ := cross_law (f:=fun x => c*x) (mg_int c) hlin
  have hp := integral_mono hi hl (fun z => by
    have h := Real.cosh_le_cosh.mpr (hf z.1 z.2)
    rw [mul_sub,Real.cosh_eq,Real.cosh_eq] at h
    simp only [cross,← Real.exp_add,← sub_eq_add_neg,neg_add_eq_sub]
    rw [neg_sub,neg_sub] at h
    linarith)
  rw [he,hel] at hp
  simp only [← neg_mul,mg,neg_sq,← Real.exp_add,add_halves] at hp
  have hj := jensen (lip_int hm.neg hn) hin
  simp only [Pi.neg_apply] at hj
  rw [integral_neg,Real.exp_neg] at hj
  have hmul := mul_le_mul_of_nonneg_left hj
    (show 0 ≤ ∫ x, Real.exp (f x) ∂normal from integral_nonneg fun _ => (Real.exp_pos _).le)
  rw [← div_eq_mul_inv] at hmul
  exact (div_le_iff₀ (Real.exp_pos _)).mp (hmul.trans (by linarith))
end Paper3.Conc
