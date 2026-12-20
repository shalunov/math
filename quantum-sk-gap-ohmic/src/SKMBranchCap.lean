module
public import SKMBoundedGrid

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

def majorMark (μ : Measure P) (H : P → ℝ) := Measurable H ∧
  Integrable H μ ∧ ∀ d : ℝ, Integrable (fun p => Real.exp (d*H p)) μ

def belowMark (H : P → ℝ) (F : ℝ → P → ℝ) :=
  Measurable (Function.uncurry F) ∧ ∀ y p, |F y p| ≤ |y|+H p

theorem mark_slice (a : majorMark μ H) (h : belowMark H F) (y : ℝ) :
    Integrable (F y) μ :=
  ((integrable_const |y|).add a.2.1).mono'
    (h.1.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun p => (Real.norm_eq_abs _).trans_le (h.2 y p))

omit [IsProbabilityMeasure μ] in
theorem mark_exp_slice (a : majorMark μ H) (h : belowMark H F) (d y : ℝ) :
    Integrable (fun p => Real.exp (d*F y p)) μ := by
  refine ((a.2.2 |d|).const_mul (Real.exp (|d| * |y|))).mono'
    ((measurable_const (a:=d)).mul (h.1.comp ((measurable_const (a:=y)).prodMk measurable_id))).exp.aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_add,Real.exp_le_exp,← mul_add]
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left (h.2 y p) (abs_nonneg _))

def branchBudget (μ : Measure P) (H : P → ℝ) (d : ℝ) :=
  max (∫ p, H p ∂μ) (Real.log (∫ p, Real.exp (d*H p) ∂μ) / d)

theorem branch_budget (a : majorMark μ H) (h : belowMark H F) (hd : 0 ≤ d) (y : ℝ) :
    |logBranch μ d F y| ≤ |y| + branchBudget μ H d := by
  have g : |∫ p, F y p ∂μ| ≤ |y|+branchBudget μ H d := by
    refine (abs_integral_le_integral_abs ..).trans ?_
    have j := integral_mono (mark_slice a h y).abs ((integrable_const |y|).add a.2.1) (h.2 y)
    simp only [Pi.add_apply] at j
    rw [integral_add (integrable_const _) a.2.1,integral_const,probReal_univ,one_smul] at j
    exact j.trans (add_le_add le_rfl (le_max_left ..))
  rcases hd.eq_or_lt with p|p
  · rw [logBranch,if_pos p.symm];exact g
  rw [logBranch,if_neg p.ne',abs_le]
  have m := mark_exp_slice a h d y
  have e := integral_exp_pos m
  constructor
  · refine (abs_le.mp g).1.trans ?_
    rw [le_div_iff₀ p,mul_comm,Real.le_log_iff_exp_le e,← integral_const_mul]
    exact exp_center_le ((mark_slice a h y).const_mul d) m
  refine le_trans ?_ (add_le_add le_rfl (le_max_right _ _))
  rw [div_le_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne',Real.log_le_iff_le_exp e,Real.exp_add,
    Real.exp_log (integral_exp_pos (a.2.2 d)),← integral_const_mul]
  refine integral_mono m ((a.2.2 d).const_mul _) fun u => ?_
  rw [← Real.exp_add,Real.exp_le_exp,mul_comm |y|,← mul_add]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h.2 y u)) p.le

theorem mark_shift (a : majorMark μ H) (h : belowMark H F) (d b y : ℝ) :
    logBranch μ d (fun t p => F t p + b) y = logBranch μ d F y + b := by
  unfold logBranch
  split_ifs with e
  · rw [integral_add (mark_slice a h y) (integrable_const _)]
    simp
  simp_rw [mul_add,Real.exp_add,integral_mul_const]
  rw [Real.log_mul (integral_exp_pos (mark_exp_slice a h _ _)).ne' (Real.exp_pos _).ne',
    Real.log_exp,add_div,mul_div_cancel_left₀ _ e]

-- REPORTS
end SK
end
end
#check SK.mark_slice
#print axioms SK.mark_slice
#check SK.mark_exp_slice
#print axioms SK.mark_exp_slice
#check SK.branch_budget
#print axioms SK.branch_budget
#check SK.mark_shift
#print axioms SK.mark_shift
