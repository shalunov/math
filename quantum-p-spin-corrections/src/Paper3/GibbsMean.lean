module

public import Paper3.Stein
@[expose] public section

noncomputable section
open MeasureTheory Finset Filter
open scoped Topology
namespace Paper3.Interp
variable {Ω ι : Type} [MeasurableSpace Ω]
structure B (f : Ω → ℝ) : Prop where
  meas : Measurable f
  bd : ∃ c : ℝ, 0 ≤ c ∧ ∀ w, |f w| ≤ c
variable {f g : Ω → ℝ}

theorem B.of_bound (hm : Measurable f) {c : ℝ} (h : ∀ w, |f w| ≤ c) : B f :=
  ⟨hm,|c|,abs_nonneg _,fun w => (h w).trans (le_abs_self _)⟩
theorem B.const (c : ℝ) : B (fun _ : Ω => c) :=
  ⟨measurable_const,|c|,abs_nonneg _,fun _ => le_rfl⟩
theorem B.mul (hf : B f) (hg : B g) : B (fun w => f w*g w) := by
  obtain ⟨a,ha,h⟩ := hf.bd
  obtain ⟨b,hb,k⟩ := hg.bd
  refine ⟨hf.meas.mul hg.meas,a*b,mul_nonneg ha hb,fun w => ?_⟩
  rw [abs_mul]; exact mul_le_mul (h w) (k w) (abs_nonneg _) ha
theorem B.cm (hf : B f) (c : ℝ) : B (fun w => c*f w) := (B.const c).mul hf
theorem B.sub (hf : B f) (hg : B g) : B (fun w => f w-g w) := by
  obtain ⟨a,ha,h⟩ := hf.bd
  obtain ⟨b,hb,k⟩ := hg.bd
  exact ⟨hf.meas.sub hg.meas,a+b,add_nonneg ha hb,fun w =>
    (abs_sub _ _).trans (add_le_add (h w) (k w))⟩
theorem B.es (hf : B f) : B (fun w => Real.exp (f w)) := by
  obtain ⟨a,_,h⟩ := hf.bd
  exact ⟨hf.meas.exp,Real.exp a,(Real.exp_pos _).le,fun w => by
    rw [Real.abs_exp]; exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (h w))⟩
theorem B.sum [Fintype ι] {F : ι → Ω → ℝ} (h : ∀ i, B (F i)) :
    B (fun w => ∑ i, F i w) := by
  choose c hc hb using fun i => (h i).bd
  exact ⟨Finset.measurable_sum _ (fun i _ => (h i).meas),∑ i, c i,sum_nonneg fun i _ => hc i,
    fun w => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hb i w)⟩

variable (μ : Measure Ω) [IsFiniteMeasure μ] {y : Ω → ℝ}
theorem B.int (hf : B f) : Integrable f μ := by
  obtain ⟨a,_,ha⟩ := hf.bd
  exact Integrable.of_bound hf.meas.aestronglyMeasurable a
    (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact ha w)

def I (y f : Ω → ℝ) := ∫ w, Real.exp (y w) * f w ∂μ
def Z (y : Ω → ℝ) := ∫ w, Real.exp (y w) ∂μ
def E (y f : Ω → ℝ) := I μ y f / Z μ y

theorem Zsand (hy : B y) {C : ℝ} (h : ∀ w, |y w| ≤ C) :
    μ.real Set.univ * Real.exp (-C) ≤ Z μ y ∧ Z μ y ≤ μ.real Set.univ * Real.exp C := by
  have eq (r : ℝ) : μ.real Set.univ * r = ∫ _x, r ∂μ := by rw [integral_const,smul_eq_mul]
  rw [eq,eq,Z]
  exact ⟨integral_mono (integrable_const _) (hy.es.int μ) fun w =>
    Real.exp_le_exp.mpr (abs_le.mp (h w)).1,
    integral_mono (hy.es.int μ) (integrable_const _) fun w => Real.exp_le_exp.mpr (abs_le.mp (h w)).2⟩

theorem positive (hm : 0 < μ.real Set.univ) (hy : B y) : 0 < Z μ y := by
  obtain ⟨_,_,h⟩ := hy.bd
  exact lt_of_lt_of_le (mul_pos hm (Real.exp_pos _)) (Zsand μ hy h).1

theorem logZ_bd (hm : 0 < μ.real Set.univ) (hy : B y) {C : ℝ} (h : ∀ w, |y w| ≤ C) :
    |Real.log (Z μ y)| ≤ |Real.log (μ.real Set.univ)| + C := by
  obtain ⟨h₁,h₂⟩ := Zsand μ hy h
  have hl := Real.log_le_log (mul_pos hm (Real.exp_pos _)) h₁
  have hu := Real.log_le_log (positive μ hm hy) h₂
  rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp] at hl hu
  exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log (μ.real Set.univ))],
    by linarith [le_abs_self (Real.log (μ.real Set.univ))]⟩

theorem E_mono (hy : B y) (hf : B f) (hg : B g) (h : ∀ w, f w ≤ g w) : E μ y f ≤ E μ y g :=
  div_le_div_of_nonneg_right
    (integral_mono ((hy.es.mul hf).int μ) ((hy.es.mul hg).int μ)
      fun w => mul_le_mul_of_nonneg_left (h w) (Real.exp_pos _).le)
    (integral_nonneg fun _ => (Real.exp_pos _).le)

omit [IsFiniteMeasure μ] in
theorem I_cm (y f : Ω → ℝ) (c : ℝ) : I μ y (fun w => c*f w) = c * I μ y f := by
  unfold I; rw [← integral_const_mul]; simp only [mul_left_comm c]
omit [IsFiniteMeasure μ] in
theorem E_cm (y f : Ω → ℝ) (c : ℝ) : E μ y (fun w => c*f w) = c * E μ y f := by
  rw [E,I_cm,E,mul_div_assoc]

theorem E_const (hm : 0 < μ.real Set.univ) (hy : B y) (c : ℝ) :
    E μ y (fun _ => c) = c := by
  rw [E,I,integral_mul_const,div_eq_iff (positive μ hm hy).ne',mul_comm]; rfl

theorem E_bd (hm : 0 < μ.real Set.univ) (hy : B y) (hf : B f)
    {c : ℝ} (h : ∀ w, |f w| ≤ c) : |E μ y f| ≤ c := by
  have hl := E_mono μ hy (B.const (-c)) hf fun w => (abs_le.mp (h w)).1
  have hu := E_mono μ hy hf (B.const c) fun w => (abs_le.mp (h w)).2
  rw [E_const μ hm hy] at hl hu
  exact abs_le.mpr ⟨hl,hu⟩

theorem E_sub (hy : B y) (hf : B f) (hg : B g) :
    E μ y (fun w => f w-g w) = E μ y f - E μ y g := by
  simp only [E,I,mul_sub,integral_sub ((hy.es.mul hf).int μ) ((hy.es.mul hg).int μ),sub_div]

theorem E_sum [Fintype ι] (hy : B y) {F : ι → Ω → ℝ} (h : ∀ i, B (F i)) :
    E μ y (fun w => ∑ i, F i w) = ∑ i, E μ y (F i) := by
  simp only [E,I,mul_sum,integral_finsetSum _ (fun i _ => (hy.es.mul (h i)).int μ),sum_div]
end Paper3.Interp
