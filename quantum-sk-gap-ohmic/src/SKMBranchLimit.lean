module
public import SKMBranchCap

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {M B A : BTable} {c : Pattern m l}
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
variable {F : ℝ → P → ℝ} {f : ℝ → ℝ}
variable {H : P → ℝ} {J : ℝ → P → ℝ} {Y : ℕ → ℝ → P → ℝ} {b : ℝ}

theorem branch_limit (a : majorMark μ H) (h : belowMark H F)
    (g : ∀ n, belowMark H (Y n))
    (v : ∀ y p, Tendsto (fun n => Y n y p) atTop (𝓝 (F y p))) (d y : ℝ) :
    Tendsto (fun n => logBranch μ d (Y n) y) atTop (𝓝 (logBranch μ d F y)) := by
  unfold logBranch
  split_ifs
  · exact tendsto_integral_of_dominated_convergence (fun p => |y|+H p)
      (fun n => (mark_slice a (g n) y).aestronglyMeasurable)
      ((integrable_const _).add a.2.1) (fun n => Eventually.of_forall fun p =>
        (Real.norm_eq_abs _).trans_le ((g n).2 _ _)) (Eventually.of_forall (v y))
  refine Tendsto.div_const (Tendsto.log ?_ (integral_exp_pos (mark_exp_slice a h d y)).ne') _
  refine tendsto_integral_of_dominated_convergence (fun p => Real.exp (|d| * |y|)*Real.exp (|d| * H p))
    (fun n => (mark_exp_slice a (g n) d y).aestronglyMeasurable)
    ((a.2.2 _).const_mul _) (fun n => Eventually.of_forall fun p => ?_)
    (Eventually.of_forall fun p => ((v y p).const_mul d).rexp)
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_add,Real.exp_le_exp,← mul_add]
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left ((g n).2 y p) (abs_nonneg _))

theorem gaussian_abs_int (d : ℝ) :
    Integrable (fun z => Real.exp (d * |z|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal d).add (integrable_exp_mul_gaussianReal (-d))).mono'
    (by fun_prop) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Pi.add_apply]
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h];exact le_add_of_nonneg_right (Real.exp_pos _).le
  rw [abs_of_nonpos h,mul_neg,neg_mul]
  exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem private_major (b t : ℝ) :
    majorMark (gaussianReal 0 1) (fun z => b+t * |z|) := by
  have u : MemLp id 2 (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := 0) (v := 1) 2)
  refine ⟨by fun_prop,(integrable_const _).add (((u.integrable (by norm_num)).abs).const_mul t),?_⟩
  intro d
  simp_rw [mul_add,Real.exp_add,← mul_assoc d t]
  exact (gaussian_abs_int _).const_mul _

def controlledLog (b : ℝ) (f : ℝ → ℝ) := Measurable f ∧ ∀ y, |f y| ≤ |y|+b

theorem heat_control (a : controlledLog b f) (t : ℝ) :
    belowMark (fun z => b+|t| * |z|) (gaussianMark f t) := by
  refine ⟨by unfold Function.uncurry gaussianMark;have := a.1;fun_prop,fun y z => ?_⟩
  refine (a.2 _).trans ?_
  linarith [abs_add_le y (t*z),abs_mul t z]

theorem log_control (a : majorMark μ H) (h : belowMark H F) (p : 0 ≤ d) :
    controlledLog (branchBudget μ H d) (logBranch μ d F) :=
  ⟨branch_meas _ h.1 d,branch_budget a h p⟩

-- REPORTS
end SK
end
end
#check SK.branch_limit
#print axioms SK.branch_limit
#check SK.gaussian_abs_int
#print axioms SK.gaussian_abs_int
#check SK.private_major
#print axioms SK.private_major
#check SK.heat_control
#print axioms SK.heat_control
#check SK.log_control
#print axioms SK.log_control
