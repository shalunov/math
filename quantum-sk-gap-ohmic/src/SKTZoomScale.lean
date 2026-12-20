module
public import SKTMassMean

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


omit [IsProbabilityMeasure μ] in
theorem draw_homogeneous (μ : Measure P) (f : P → ℝ) (p : 0 < s) (d : ℝ) :
    logDraw μ d (fun y => s*f y) = s * freeMoment μ f (s*d) := by
  by_cases e : d = 0
  · simp [e,freeMoment,logDraw,integral_const_mul]
  rw [freeMoment,logDraw,if_neg e,logDraw,if_neg (mul_ne_zero p.ne' e)]
  simp_rw [← mul_assoc d s,mul_comm d s]
  field_simp

theorem zoom_response {x : ℝ} (a : Measurable F) (j : unitSlope F) (p : 0 < s) (d : ℝ) :
    massResponse (gaussianReal 0 1) (fun y => F (x+s*y)) d =
      s^2*massResponse (gaussianReal 0 1) (zoom F s x) (s*d) := by
  have b := zoom_light a j p x
  have e : (fun y => F (x+s*y)) = fun y => s*zoom F s x y + F x := by
    funext y
    rw [zoom,mul_div_cancel₀ _ p.ne',sub_add_cancel]
  have h : lightLog (gaussianReal 0 1) (fun y => s*zoom F s x y) := by
    refine ⟨measurable_const.mul b.1,fun t => ?_⟩
    simp_rw [← mul_assoc t s]; exact b.2 _
  rw [e]
  have eq : freeMoment (gaussianReal 0 1) (fun y => s*zoom F s x y + F x) =
      fun t => s * freeMoment (gaussianReal 0 1) (zoom F s x) (s*t) + F x := by
    funext t
    exact (shift_draw h t (F x)).trans (congrArg (· + F x) (draw_homogeneous _ _ p t))
  have m := moment_derivative (light_add h (light_const _ (F x))) d
  rw [eq] at m
  have v := (((moment_derivative b (s*d)).comp d
    ((hasDerivAt_id' d).const_mul s)).const_mul s).add_const (F x)
  exact (m.unique v).trans (by ring)

-- REPORTS
end SK
end
end
#check SK.draw_homogeneous
#print axioms SK.draw_homogeneous
#check SK.zoom_response
#print axioms SK.zoom_response
