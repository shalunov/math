module
public import SKCavityCost

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}
variable {K D : Kern} {δ ε : ℝ}

def Suppressed (β ε r : ℝ) (D : Kern) (μ : Measure (History n)) :=
  μ.real (farBath β ε D n) ≤ Real.exp (-(n*r)) ∧
  (μ.prod μ).real (nonstaticEvent β ε n) ≤ Real.exp (-(n*r))

theorem suppress_transfer (hg : 0 ≤ Γ) (hb : 0 < β)
    {r a : ℝ} (ha : 9*r ≤ a) (hd : 3*r ≤ β^2/4*ε^2) (k : ‖K‖ ≤ r)
    {g : Sample n} (l : Real.exp (-(n*r)) ≤ bathRatio Γ β K D g)
    (s : let ν := gibbsLoops (energy g) Γ β
         (ν.prod ν).real (nonstaticEvent β ε n) ≤ Real.exp (-(a*n)))
    {μ : Measure (History n)} [IsProbabilityMeasure μ] {b : ℝ} (v : b ≤ n*r)
    (h : Costs μ (correctedLaw Γ β (shiftedMark (β^2/4) K D) g) b) :
    Suppressed β ε r D μ := by
  have := gibbs_probability (energy g) hg hb.le
  have m := cost_chain (cost_chain h (bath_cost hg hb g l)) (mark_cost hg hb K g)
  constructor
  · refine (h _ (far_bath_meas β ε D n)).trans
      ((mul_le_mul_of_nonneg_left (bath_diag hg hb g l ε) (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg n)]
  refine (cost_prod m _).trans ((mul_le_mul_of_nonneg_left s (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left k (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n)]

def badBath (Γ β r : ℝ) (K D : Kern) (n : ℕ) := badRatio Γ β r K D n ∪ energyOut n

theorem bath_exception (hg : 0 ≤ Γ) (hb : 0 < β)
    (d : D ∈ optimizerSet β (physicalF Γ β) K) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, (disorder n).real (badBath Γ β r K D n) ≤
      Real.exp (-(n*c)) := by
  let m := min (r^2/(32*β^2)) 1
  have h : 0 < m := by unfold m;positivity
  obtain ⟨c,j,z⟩ := four_absorb (neg_lt_zero.mpr h)
  refine ⟨c,j,?_⟩
  filter_upwards [eventually_gt_atTop 0,contact_rate hg hb d hr,z] with n hn a b
  rw [mul_zero,Real.exp_zero,one_mul,mul_comm c,mul_neg] at b
  refine (measureReal_union_le _ _).trans ((add_le_add a (energy_out_le hn)).trans (le_trans ?_ b))
  have l := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (show m ≤ r^2/(32*β^2) from min_le_left ..) (Nat.cast_nonneg n)))
  have u := Real.exp_le_exp.mpr (neg_le_neg (mul_le_of_le_one_right
    (Nat.cast_nonneg n) (show m ≤ 1 from min_le_right ..)))
  linarith [Real.exp_pos (-(n*m))]

-- REPORTS
end SK
end
end
#check SK.suppress_transfer
#print axioms SK.suppress_transfer
#check SK.bath_exception
#print axioms SK.bath_exception
