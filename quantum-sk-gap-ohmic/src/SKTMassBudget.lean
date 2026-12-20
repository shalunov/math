module
public import SKTCumulant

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


theorem moment_dom_ordered (a : lightLog μ f) (b : lightLog μ g)
    (e : ∀ x, |f x| ≤ g x) (hp : 0 ≤ p) (hd : d ≤ 1) (h : p < d) :
    |freeMoment μ f d - freeMoment μ f p| ≤ cgfBudget μ g * |d-p| := by
  obtain ⟨t,j,v⟩ := exists_deriv_eq_slope (freeMoment μ f) h
    (fun y _ => (moment_diff a y).continuousAt.continuousWithinAt)
    (fun y _ => (moment_diff a y).differentiableWithinAt)
  have u := moment_response_bound a b e (d:=t) ⟨hp.trans_lt j.1,j.2.trans_le hd⟩
  rw [v,abs_div,div_le_iff₀ (abs_pos.mpr (sub_pos.mpr h).ne')] at u
  exact u

theorem moment_dom (a : lightLog μ f) (b : lightLog μ g)
    (e : ∀ x, |f x| ≤ g x) (hp : p ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    |freeMoment μ f d - freeMoment μ f p| ≤ cgfBudget μ g * |d-p| := by
  rcases lt_trichotomy p d with h|h|h
  · exact moment_dom_ordered a b e hp.1 hd.2 h
  · simp [h]
  rw [abs_sub_comm, abs_sub_comm d p]
  exact moment_dom_ordered a b e hd.1 hp.2 h

def cellBudget (s : ℝ) := cgfBudget (gaussianReal 0 1) (fun z => |s*z|)

theorem cell_budget_nonneg (s : ℝ) : 0 ≤ cellBudget s := budget_nonneg ..

theorem shift_draw (a : lightLog μ f) (p c : ℝ) :
    logDraw μ p (fun y => f y + c) = logDraw μ p f + c := by
  unfold logDraw
  split_ifs with h
  · rw [integral_add (light_int a) (integrable_const _),integral_const,probReal_univ,one_smul]
  simp_rw [mul_add,Real.exp_add]
  rw [integral_mul_const,Real.log_mul (integral_exp_pos (a.2 p)).ne'
    (Real.exp_pos _).ne',Real.log_exp,add_div,mul_div_cancel_left₀ _ h]

theorem cell_budget (h : controlledLog C F) (j : unitSlope F)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) (s x : ℝ) :
    |massStep d s F x - massStep p s F x| ≤ cellBudget s * |d-p| := by
  have a := heat_light_one h s x
  have i := light_add a (light_const _ (-F x))
  have b : lightLog (gaussianReal 0 1) (fun z => |s*z|) := by
    simpa only [zero_add] using heat_light_one abs_control s 0
  have e (z : ℝ) : |F (x+s*z) + -F x| ≤ |s*z| := by
    have u := j (x+s*z) x
    have v := j x (x+s*z)
    rw [add_sub_cancel_left] at u
    rw [sub_add_cancel_left,abs_neg] at v
    rw [abs_le]; constructor <;> linarith
  have u := moment_dom i b e hp hd
  rw [freeMoment,freeMoment,shift_draw a,shift_draw a,add_sub_add_right_eq_sub,
    draw_heat h.1,draw_heat h.1] at u
  exact u

-- REPORTS
end SK
end
end
#check SK.moment_dom_ordered
#print axioms SK.moment_dom_ordered
#check SK.moment_dom
#print axioms SK.moment_dom
#check SK.cell_budget_nonneg
#print axioms SK.cell_budget_nonneg
#check SK.shift_draw
#print axioms SK.shift_draw
#check SK.cell_budget
#print axioms SK.cell_budget
