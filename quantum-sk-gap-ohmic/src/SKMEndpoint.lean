module
public import SKMPhysicalMarks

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

theorem leaf_spin_eval (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) (k : ℕ) :
    logBranch (privateLaw (ringLaw Γ β X)) 1 (spinLeaf hb D (rounded k z).val) =
      fun y => terminalLog Γ β X (rounded k z).val y + -ringFree Γ β X := by
  have := ring_prob hg hb X
  have := free_prob hg hb 1
  let q := (rounded k z).val
  funext y
  rw [spinLeaf,row_branch (mean_tame β 0).1 (mean_abs β 0) (spin_private_tame hb D _)
    (remainder_variance hb (rounded_top_clock a k)),ringLaw,
    reweight_int (local_tilt_tame ..)]
  have w (p : History 1) :
      Real.exp (localMark β X p) * Real.exp (y*timeMean β 0 p - β^2*q*timeMean β 0 p*timeMean β 0 p/2)
      = Real.exp (spinExp β X q y p) := by
    rw [← Real.exp_add]
    congr 1
    simp only [localMark,spinExp,Nat.cast_one,one_mul]
    ring
  unfold q at w
  simp_rw [w]
  have p := expo_pos (μ:=freeLoops 1 Γ β) (spin_bounded β X q y)
  have h := expo_pos (μ:=freeLoops 1 Γ β) (local_tilt_tame β X 1)
  change Real.log (expoZ (freeLoops 1 Γ β) (spinExp β X q y) / expoZ (freeLoops 1 Γ β) (localMark β X)) = _
  rw [Real.log_div p.ne' h.ne',sub_eq_add_neg]
  rfl

theorem leaf_cost_eval (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) (k : ℕ) :
    logBranch (privateLaw (ringLaw Γ β X)) 1 (costLeaf β D (rounded k z).val) =
      fun y => y + -(β^2*(rounded k z).val^2)/4 := by
  have := ring_prob hg hb X
  funext y
  rw [costLeaf,row_branch measurable_const (fun _ => by simp) (tame_const _)
    (fun _ => cost_private_ok a k),integral_const,probReal_univ,one_smul,Real.log_exp]
  ring

theorem extend_cost (β : ℝ) {w : ℕ → ℝ} (a : l ≤ m)
    (b : ∀ j, l ≤ j → j < m → w j = 1) (k : ℕ) :
    heatTower w (costRate β k) m (fun y => y + -(β^2*level k m^2)/4) =
    heatTower w (costRate β k) l (fun y => y + -(β^2*level k l^2)/4) := by
  induction m, a using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have u : massStep (w j) (costRate β k j) (fun y => y + -(β^2*level k (j+1)^2)/4) =
        (fun y => y + -(β^2*level k j^2)/4) := by
      funext y
      rw [b j hj (Nat.lt_succ_self _),affine_all zero_le_one,costRate,
        Real.sq_sqrt (mul_nonneg (by positivity : 0 ≤ β^2/2) (slab_nonneg _ _)),squareStep]
      ring
    change heatTower w (costRate β k) j (massStep _ _ _) = _
    rw [u]
    exact ih fun i g f => b i g (f.trans (Nat.lt_succ_self _))

-- REPORTS
end SK
end
end
#check SK.leaf_spin_eval
#print axioms SK.leaf_spin_eval
#check SK.leaf_cost_eval
#print axioms SK.leaf_cost_eval
#check SK.extend_cost
#print axioms SK.extend_cost
