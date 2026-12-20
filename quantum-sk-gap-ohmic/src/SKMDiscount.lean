module
public import SKMPrimitive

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

def logBranch (μ : Measure P) (d : ℝ) (F : ℝ → P → ℝ) (y : ℝ) :=
  if d = 0 then ∫ p, F y p ∂μ else Real.log (∫ p, Real.exp (d*F y p) ∂μ) / d

def boundedBranch (L : ℝ) (F : ℝ → P → ℝ) :=
  Measurable (Function.uncurry F) ∧ ∀ y p, -F y p ∈ Set.Icc 0 L

theorem branch_tame (h : boundedBranch L F) : Tame (Function.uncurry F) :=
  ⟨h.1,L,fun ⟨y,p⟩ => (abs_of_nonpos (neg_nonneg.mp (h.2 y p).1)).trans_le (h.2 y p).2⟩

theorem branch_meas (μ : Measure P) [IsProbabilityMeasure μ] (h : Measurable (Function.uncurry F)) (d : ℝ) :
    Measurable (logBranch μ d F) := by
  unfold logBranch
  split_ifs
  · exact h.stronglyMeasurable.integral_prod_right.measurable
  exact (((measurable_const (a:=d)).mul h).exp.stronglyMeasurable.integral_prod_right'.measurable.log).div_const _

theorem branch_exp (h : boundedBranch L F) (a : 0 < d) (μ : Measure P) [IsProbabilityMeasure μ] (y : ℝ) :
    Real.exp (d*logBranch μ d F y) = ∫ p, Real.exp (d*F y p) ∂μ := by
  rw [logBranch,if_neg a.ne',mul_div_cancel₀ _ a.ne',Real.exp_log]
  exact expo_pos (tame_mul (tame_const _) (tame_row (branch_tame h) _))

theorem branch_bounds (h : boundedBranch L F) (a : 0 ≤ d) (μ : Measure P) [IsProbabilityMeasure μ]
    (y : ℝ) : -logBranch μ d F y ∈ Set.Icc 0 L := by
  have u : Tame (F y) := tame_row (branch_tame h) _
  rcases a.eq_or_lt with b|b
  · rw [logBranch,if_pos b.symm,← integral_neg]
    refine ⟨integral_nonneg (fun p => (h.2 y p).1),?_⟩
    exact (integral_mono (tame_int u).neg (integrable_const L)
      (fun p => (h.2 y p).2)).trans_eq (by simp)
  have v := tame_int (μ:=μ) (tame_exp (tame_mul (tame_const d) u))
  have w : Real.exp (d*logBranch μ d F y) ≤ 1 := by
    rw [branch_exp h b]
    exact (integral_mono v (integrable_const (1:ℝ)) fun p => Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos b.le (neg_nonneg.mp (h.2 y p).1))).trans_eq (by simp)
  have t : Real.exp (d*(-L)) ≤ Real.exp (d*logBranch μ d F y) := by
    rw [branch_exp h b]
    exact (show Real.exp (d*(-L)) = ∫ _ : P, Real.exp (d*(-L)) ∂μ by simp).trans_le
      (integral_mono (integrable_const _) v fun p => Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (neg_le.mp (h.2 y p).2) b.le))
  exact ⟨neg_nonneg.mpr (nonpos_of_mul_nonpos_right (Real.exp_le_one_iff.mp w) b),
    neg_le.mp (le_of_mul_le_mul_left (Real.exp_le_exp.mp t) b)⟩

theorem prim_mean (h : boundedBranch L F) (a : 0 ≤ d) (μ : Measure P) [IsProbabilityMeasure μ]
    (y : ℝ) :
    primY d 0 (-logBranch μ d F y) = ∫ p, primY d 0 (-F y p) ∂μ := by
  rcases a.eq_or_lt with b|b
  · subst d
    simp [prim_zero,logBranch,integral_neg]
  apply mul_left_cancel₀ b.ne'
  rw [← integral_const_mul]
  simp_rw [prim_discount,mul_neg,neg_neg]
  rw [branch_exp h b,integral_sub (integrable_const _)
    (tame_int (tame_exp (tame_mul (tame_const d) (show Tame (F y) from tame_row (branch_tame h) y))))]
  simp

-- REPORTS
end SK
end
end
#check SK.branch_tame
#print axioms SK.branch_tame
#check SK.branch_meas
#print axioms SK.branch_meas
#check SK.branch_exp
#print axioms SK.branch_exp
#check SK.branch_bounds
#print axioms SK.branch_bounds
#check SK.prim_mean
#print axioms SK.prim_mean
