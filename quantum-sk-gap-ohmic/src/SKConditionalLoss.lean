module
public import SKRingInsertion

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}
variable {V : History n → ℝ} {ι : Type} [Fintype ι]

def rowTest (Γ β : ℝ) (X : Kern) (μ : Measure (History n)) :=
  testedCov (μ.prod (ringLaw Γ β X)) (rowLoad β)

theorem row_pair_cap (hn : 0 < n) (β : ℝ) (p q : Duo n 1) :
    |rowDot (rowLoad β) p q| ≤ β^2 * ‖Rblock β p.1 q.1‖ := by
  have b : cavityAmp n ^ 2 ≤ 1 := by
    rw [cavity_amp_sq,div_le_one (by positivity)];linarith
  rw [rowDot,row_cov hn,abs_mul,abs_of_nonneg (by positivity : 0 ≤ β^2*cavityAmp n^2)]
  refine mul_le_mul (mul_le_of_le_one_right (sq_nonneg _) b)
    ((abs_real_inner_le_norm ..).trans (mul_le_of_le_one_right (norm_nonneg _)
      (cross_unit ..))) (abs_nonneg _) (sq_nonneg _)

theorem row_cap (hn : 0 < n) (β : ℝ) (p q : Duo n 1) :
    |rowDot (rowLoad β) p q| ≤ β^2 :=
  (row_pair_cap hn β p q).trans (mul_le_of_le_one_right (sq_nonneg _) (cross_unit ..))

theorem row_test_loss (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (X : Kern)
    (μ : Measure (History n)) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) :
    2*t*rowLoss Γ β X μ ≤ t^2*Real.exp (3*β^2) + rowTest Γ β X μ := by
  have := ring_prob hg hb X
  exact tested_loss (row_tame β) (fun p => le_trans (le_abs_self _) (row_cap hn β p p)) ht

theorem row_loss_cap (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (X : Kern)
    (μ : Measure (History n)) [IsProbabilityMeasure μ] :
    rowLoss Γ β X μ ≤ β^2/2 := by
  have := ring_prob hg hb X
  let H := fun (_ : Unit) (_ : Duo n 1) => (0:ℝ)
  have u : wickValue (μ.prod (ringLaw Γ β X)) (fun _ => 0) H = 0 := by
    simp [wickValue,gValue,gLog,expoZ,gScore,H]
  have e := wick_budget (μ:=μ.prod (ringLaw Γ β X)) (tame_const 0)
    (F:=H) (fun _ => tame_const _) (row_tame β) (sq_nonneg β)
    (fun p q => by simp only [H,zero_mul,sum_const_zero,zero_add];exact (le_abs_self _).trans (row_cap hn β p q))
  rw [u] at e
  unfold rowLoss
  linarith

def liveLoss (Γ β : ℝ) (X : Kern) (V : History n → ℝ) (g : Sample n) :=
  rowLoss Γ β X (markedBath Γ β X V g)

theorem conditional_loss (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (X : Kern)
    (v : Tame V) :
    Integrable (liveLoss Γ β X V) (disorder n) ∧
    sameLog Γ β X V (insertMark β X) (rowLoad β) =
      ringFree Γ β X - ∫ g, liveLoss Γ β X V g ∂disorder n := by
  obtain ⟨j,k⟩ := condition_rows hg hb hn X v (insert_tame n β X) (row_tame β)
  have e (g : Sample n) :
      wickValue ((markedBath Γ β X V g).prod (freeLoops 1 Γ β)) (insertMark β X) (rowLoad β) =
      ringFree Γ β X - liveLoss Γ β X V g := by
    have := marked_bath_prob hg hb X v g
    rw [insert_row_value hg hb,liveLoss,rowLoss,sub_neg_eq_add]
  simp_rw [e] at j k
  have i : Integrable (liveLoss Γ β X V) (disorder n) := by
    simpa only [Pi.sub_def,sub_sub_cancel] using (integrable_const (ringFree Γ β X)).sub j
  rw [k,integral_sub (integrable_const _) i,integral_const,probReal_univ,one_smul]
  exact ⟨i,rfl⟩

-- REPORTS
end SK
end
end
#check SK.row_pair_cap
#print axioms SK.row_pair_cap
#check SK.row_cap
#print axioms SK.row_cap
#check SK.row_test_loss
#print axioms SK.row_test_loss
#check SK.row_loss_cap
#print axioms SK.row_loss_cap
#check SK.conditional_loss
#print axioms SK.conditional_loss
