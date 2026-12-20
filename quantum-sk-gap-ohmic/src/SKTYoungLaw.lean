module
public import SKTChangeLaw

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


variable {σ ε R K L Y J : ℝ}

theorem signed_draw (a : lightLog μ f) (h : p ∈ Set.Icc (0:ℝ) 1)
    (q : σ = 1 ∨ σ = -1) :
    Real.exp (σ*logDraw μ p f) ≤ ∫ y, Real.exp (σ*f y) ∂μ := by
  rcases q with rfl|rfl
  · simpa only [one_mul] using (log_draw_pair a h).2
  have j := log_draw_pair (light_mul a (-1)) (show (0:ℝ) ∈ Set.Icc 0 1 by simp)
  apply le_trans _ j.2
  conv_rhs => rw [logDraw,if_pos rfl]
  rw [integral_const_mul,Real.exp_le_exp]
  exact mul_le_mul_of_nonpos_left (log_draw_pair a h).1 (by norm_num)

theorem tilted_young (a : lightLog μ f) (b : lightLog μ g) (j : Tame (fun y => g y-f y))
    (h : p ∈ Set.Icc (0:ℝ) 1) (q : σ = 1 ∨ σ = -1) (d : ℝ) :
    let M := freeMoment μ f
    let A := σ*(logDraw μ p g - M d)
    Real.exp (2*A) ≤ (∫ y, Real.exp (2*σ*(g y-f y)) ∂logTilt μ d f) +
      Real.exp (2*A)*(Real.exp (tiltCost M d p) - 1 + 2*σ*(M p-M d)) := by
  intro M A
  have := tilt_normal a p
  have e := signed_draw (tame_light (logTilt μ p f) j) h q
  rw [← tilt_difference b a p] at e
  have v := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2*Real.exp A)
  have t := v.trans (two_tilts a (light_mul (tame_light μ j) σ) d p A)
  rw [mul_assoc,← Real.exp_add,show A+σ*(logDraw μ p g-logDraw μ p f) =
      2*A + -(σ*(M p-M d)) by unfold A M freeMoment; ring,
      Real.exp_add, Real.exp_add (2*A) (tiltCost _ _ _)] at t
  have r := (Real.add_one_le_exp (-(σ*(M p-M d))))
  have w := mul_le_mul_of_nonneg_left r (Real.exp_pos (2*A)).le
  simp_rw [← mul_assoc (2:ℝ) σ] at t
  unfold M at *
  linarith only [w,t]

-- REPORTS
end SK
end
end
#check SK.signed_draw
#print axioms SK.signed_draw
#check SK.tilted_young
#print axioms SK.tilted_young
