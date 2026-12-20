module
public import SKTTiltOscillation

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


theorem centered_square (a : Tame f) (μ : Measure P) [IsProbabilityMeasure μ] (u : ℝ) :
    (∫ x, (f x-u)^2 ∂μ) = (∫ x, f x^2 ∂μ) - 2*u*(∫ x, f x ∂μ) + u^2 := by
  have i := tame_int (μ:=μ) a
  have j : Integrable (fun x => f x^2) μ := by
    obtain ⟨h,B,v⟩ := a
    exact tame_int ⟨h.pow_const _,B^2,fun x => by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (v x) _⟩
  simp_rw [show ∀ x, (f x-u)^2 = f x^2-2*u*f x+u^2 from fun x => by ring]
  rw [integral_add (f:=fun x => f x^2-2*u*f x) (j.sub (i.const_mul _)) (integrable_const _),
    integral_sub j (i.const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul]

theorem slope_shift (h : controlledLog C F) (l : unitSlope F) (a : heatSmooth F)
    (p : d ∈ Set.Icc (0:ℝ) 1) (s x : ℝ) :
    let g := fun z => deriv F (x+s*z)
    let q := (deriv (massStep d s F) x)^2
    let m := ∫ z, g z ^ 2 ∂heatDraw F d s x
    |m-q| ≤ 9 * cellBudget s ∧
      |deriv F x ^ 2-q| ≤ 2*Real.sqrt (9*cellBudget s) := by
  intro g q m
  let ν := heatDraw F d s x
  have := heat_draw_prob h d s x
  let u := deriv F x
  let b := deriv (massStep d s F) x
  have r : Tame g := ⟨(measurable_deriv _).comp
    (measurable_const.add (measurable_const.mul measurable_id)),1,fun z => (a _).1⟩
  have e (y) : (∫ z, (g z-y)^2 ∂ν) = m-2*y*b+y^2 := by
    rw [centered_square r]
    unfold b
    rw [(heat_draw_mean h l a p s x).deriv]
  have j : (∫ z, (g z-u)^2 ∂ν) ≤ 9*cellBudget s := by
    have f := heat_light_one h s x
    unfold ν heatDraw
    rw [← shift_tilt f d (-F x)]
    apply tilt_var_dom (light_add f (light_const _ _)) (abs_scaled_light s) _
      (by rw [abs_of_nonneg p.1];exact p.2) (fun z => sq_nonneg _)
    · intro z
      have v := field_oscillation a x (s*z)
      change (deriv F (x+s*z)-deriv F x)^2 ≤ _
      simpa only [sq_abs,mul_pow,show (3:ℝ)^2=9 by norm_num] using
        pow_le_pow_left₀ (abs_nonneg _) v 2
    intro z
    have y := l (x+s*z) x
    have w := l x (x+s*z)
    rw [add_sub_cancel_left] at y
    rw [sub_add_cancel_left,abs_neg] at w
    rw [abs_le];constructor <;> linarith
  rw [e] at j
  have n : 0 ≤ m-2*b*b+b^2 := by rw [← e];exact integral_nonneg (fun _ => sq_nonneg _)
  change |m-b^2| ≤ _ ∧ |u^2-b^2| ≤ _
  constructor
  · rw [abs_le];constructor <;> nlinarith [sq_nonneg (b-u)]
  have w : |u-b| ≤ Real.sqrt (9*cellBudget s) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans (by
    have y : |b| ≤ 1 := (heat_draw_smooth h l a p s x).1
    have z : |u| ≤ 1 := (a x).1
    linarith)) w (abs_nonneg _) (by norm_num)

-- REPORTS
end SK
end
end
#check SK.centered_square
#print axioms SK.centered_square
#check SK.slope_shift
#print axioms SK.slope_shift
