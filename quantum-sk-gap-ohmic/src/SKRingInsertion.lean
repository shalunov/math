module
public import SKBathRows

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}
variable {V : History n → ℝ} {ι : Type} [Fintype ι]

def ringLaw (Γ β : ℝ) (X : Kern) := reweight (freeLoops 1 Γ β) (localMark β X)

theorem ring_prob (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) : IsProbabilityMeasure (ringLaw Γ β X) := by
  have := free_prob hg hb 1
  exact reweight_prob _ (local_tilt_tame ..)

theorem insert_row_log (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (μ : Measure (History n))
    [IsProbabilityMeasure μ] (g : Fin n → ℝ) :
    gLog (μ.prod (freeLoops 1 Γ β)) (insertMark β X) (rowLoad β) 1 (renorm 1) g =
      ringFree Γ β X + Real.log (rowMass (μ.prod (ringLaw Γ β X)) (rowLoad β) g) := by
  have := free_prob hg hb 1
  have := ring_prob hg hb X
  have d := local_tilt_tame β X 1
  have t := noise_tame (row_tame (n:=n) β) g
  have e (z : Duo n 1) :
      Real.exp (gScore (insertMark β X) (rowLoad β) 1 (renorm 1) g z) =
      Real.exp (insertMark β X z)*Real.exp (rowNoise (rowLoad β) g z) := by
    simp only [rowNoise,gScore,zero_add,Real.exp_add]
  have b := expo_pos (μ:=freeLoops 1 Γ β) d
  have u := expo_pos (μ:=μ.prod (ringLaw Γ β X)) t
  rw [gLog,ringFree,rowMass,← Real.log_mul b.ne' u.ne',expoZ,expoZ,expoZ]
  simp_rw [e]
  apply congrArg Real.log
  rw [integral_prod _ (tame_int (tame_mul (tame_exp (insert_tame n β X)) (tame_exp t))),
    integral_prod _ (tame_int (tame_exp t)),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [ringLaw,reweight_int d]
  exact (mul_div_cancel₀ _ b.ne').symm

theorem insert_row_value (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (μ : Measure (History n))
    [IsProbabilityMeasure μ] :
    wickValue (μ.prod (freeLoops 1 Γ β)) (insertMark β X) (rowLoad β) =
      ringFree Γ β X + wickValue (μ.prod (ringLaw Γ β X)) (fun _ => 0) (rowLoad β) := by
  have := ring_prob hg hb X
  unfold wickValue gValue
  simp_rw [insert_row_log hg hb]
  rw [integral_add (integrable_const _) (row_log_int (row_tame β)),integral_const,probReal_univ,
    one_smul]
  rfl

def rowLoss (Γ β : ℝ) (X : Kern) (μ : Measure (History n)) :=
  -wickValue (μ.prod (ringLaw Γ β X)) (fun _ => 0) (rowLoad β)

theorem loss_nonneg (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (μ : Measure (History n))
    [IsProbabilityMeasure μ] : 0 ≤ rowLoss Γ β X μ := by
  have := ring_prob hg hb X
  exact neg_nonneg.mpr (wick_nonpos (row_tame β))

-- REPORTS
end SK
end
end
#check SK.ring_prob
#print axioms SK.ring_prob
#check SK.insert_row_log
#print axioms SK.insert_row_log
#check SK.insert_row_value
#print axioms SK.insert_row_value
#check SK.loss_nonneg
#print axioms SK.loss_nonneg
