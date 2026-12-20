module
public import SKMGapKernel

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {z : ↥Band} {hb : 0 < β}

open ScalarCascade
open scoped ProbabilityTheory
variable {α : Measure ↥Band} {S : ℝ → ℝ} {u : ↥Band}

theorem shift_gauss (v : ℝ≥0) {f : ℝ → ℝ} (hf : Measurable f) (x : ℝ) :
    (∫ y, f y ∂gaussianReal x v) = ∫ y, f (x+y) ∂gaussianReal 0 v := by
  have h := integral_map (μ:=gaussianReal 0 v) (f:=f)
    (show Measurable (fun y : ℝ => x+y) by fun_prop).aemeasurable hf.aestronglyMeasurable
  rw [gaussianReal_map_const_add,zero_add] at h
  exact h

theorem gauss_diff (v : ℝ≥0) {f df : ℝ → ℝ} {C : ℝ}
    (hd : ∀ y, HasDerivAt f (df y) y) (hm : Measurable df)
    (hdg : ∀ y, |df y| ≤ Real.exp (C + |y|))
    (x : ℝ) (hi : Integrable f (gaussianReal x v)) :
    HasDerivAt (fun z => ∫ y, f y ∂gaussianReal z v)
      (∫ y, df y ∂gaussianReal x v) x := by
  have hf := (continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt).measurable
  let F := fun (z y : ℝ) => f (z+y)
  let G := fun (z y : ℝ) => df (z+y)
  have h (z : ℝ) : Measurable (F z) := hf.comp (by fun_prop)
  have e : (gaussianReal 0 v).map (fun y => x + y) = gaussianReal x v := by
    rw [gaussianReal_map_const_add,zero_add]
  rw [← e] at hi
  have a : Integrable (F x) (gaussianReal 0 v) := hi.comp_measurable (by fun_prop)
  simp_rw [shift_gauss v hf,shift_gauss v hm]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) (s:=Metric.ball x 1) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun z => (h z).aestronglyMeasurable) a
    (show Measurable (G x) from hm.comp (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun y z hz => ?_)
    (exp_abs_const_integrable (C+1+|x|) 1 zero_le_one 0 v)
    (Eventually.of_forall fun y z _ => ?_)).2
  · rw [Metric.mem_ball,Real.dist_eq] at hz
    rw [Real.norm_eq_abs]
    refine (hdg (z+y)).trans (Real.exp_le_exp.mpr ?_)
    linarith [abs_add_le z y,abs_sub_abs_le_abs_sub z x]
  · simpa only [F,G,Function.comp_def,id_eq,mul_one] using
      (hd (z+y)).comp z ((hasDerivAt_id z).add_const y)

theorem terminal_linear (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q y : ℝ) :
    |printedScalarTerminal Γ β X q y| ≤ |printedScalarTerminal Γ β X q 0| + |y| := by
  let f := printedScalarTerminal Γ β X q
  have l : |f y - f 0| ≤ 1 * |y-0| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le (s:=Set.univ) (f:=f)
        (fun t _ => (scalar_terminal_actual_mean hg hb X q t).differentiableAt)
        (fun t _ => by rw [Real.norm_eq_abs,(scalar_terminal_actual_mean hg hb X q t).deriv]
                       exact (printed_terminal_mean_strict hg hb X q t).le)
        convex_univ (mem_univ 0) (mem_univ y)
  change |f y| ≤ |f 0| + |y|
  rw [sub_zero] at l
  linarith [abs_sub_abs_le_abs_sub (f y) (f 0)]

-- REPORTS
end SK
end
end
#check SK.shift_gauss
#print axioms SK.shift_gauss
#check SK.gauss_diff
#print axioms SK.gauss_diff
#check SK.terminal_linear
#print axioms SK.terminal_linear
