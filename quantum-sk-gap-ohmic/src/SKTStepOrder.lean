module
public import SKTApproximation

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


theorem heat_light_one (h : controlledLog C F) (r x : ℝ) :
    lightLog (gaussianReal 0 1) (fun z => F (x+r*z)) :=
  ⟨h.1.comp (measurable_const.add (measurable_const.mul measurable_id)),
    fun d => mark_exp_slice (private_major C |r|) (heat_control h r) d x⟩

theorem step_mean (h : controlledLog C F) (r x : ℝ) :
    massStep 0 r F x = ∫ z, F (x+r*z) ∂gaussianReal 0 1 := by
  rw [← gaussian_branch h.1, logBranch,if_pos rfl]
  rfl

theorem step_mgf (h : controlledLog C F) (r x : ℝ) (p : d ≠ 0) :
    Real.exp (d*massStep d r F x) = ∫ z, Real.exp (d*F (x+r*z)) ∂gaussianReal 0 1 := by
  rw [← gaussian_branch h.1,logBranch,if_neg p,mul_div_cancel₀ _ p,
    Real.exp_log (integral_exp_pos (mark_exp_slice (private_major C |r|) (heat_control h r) d x))]
  rfl

theorem step_cap (h : controlledLog C F) (r x : ℝ) (e : 0 ≤ d) :
    massStep d r F x ≤ B ↔ logCap (gaussianReal 0 1) d (fun z => F (x+r*z)) B := by
  unfold logCap
  split_ifs with hd
  · subst d; rw [step_mean h]
  rw [← step_mgf h _ _ hd,Real.exp_le_exp,mul_le_mul_iff_right₀ (e.lt_of_ne (Ne.symm hd))]

theorem step_order (h : controlledLog C F) (g : controlledLog B G) {x y : ℝ}
    (a : 0 ≤ p) (u : p ≤ d) (e : ∀ z, F (x+s*z) ≤ G (y+s*z)) :
    massStep p s F x ≤ massStep d s G y := by
  apply (step_cap h _ _ a).mpr
  apply log_cap_mono (heat_light_one h _ _) a u
  have i := heat_light_one h s x
  have j := heat_light_one g s y
  unfold logCap
  split_ifs with hd
  · subst d
    rw [step_mean g]
    exact integral_mono (light_int i) (light_int j) e
  rw [step_mgf g _ _ hd]
  exact integral_mono (i.2 d) (j.2 d) (fun z =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (e z) (a.trans u)))

theorem step_shift_order (h : controlledLog C F) (g : controlledLog B G) {x y E : ℝ}
    (a : 0 ≤ p) (u : p ≤ d) (e : ∀ z, F (x+s*z) ≤ G (y+s*z) + E) :
    massStep p s F x ≤ massStep d s G y + E := by
  have l : controlledLog (B+|E|) (fun t => G t+E) := by
    refine ⟨g.1.add measurable_const, fun t => (abs_add_le _ _).trans ?_⟩
    linarith [g.2 t]
  simpa only [heat_step_shift g] using step_order h l a u e

-- REPORTS
end SK
end
end
#check SK.heat_light_one
#print axioms SK.heat_light_one
#check SK.step_mean
#print axioms SK.step_mean
#check SK.step_mgf
#print axioms SK.step_mgf
#check SK.step_cap
#print axioms SK.step_cap
#check SK.step_order
#print axioms SK.step_order
#check SK.step_shift_order
#print axioms SK.step_shift_order
