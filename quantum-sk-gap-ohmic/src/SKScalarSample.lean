module
public import SKScalarPanel

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

variable {U V : Finset ℕ} {c d : ℝ}

variable {W : CovPanel m → ℝ} {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {ν : Measure (History 1)} [IsProbabilityMeasure ν] {ε t : ℝ}

theorem wick_dist (w : WickExtension m W) (K L : CovPanel m) : |W K-W L| ≤ dist K L := by
  rw [← Real.dist_eq]
  exact (w.1.dist_le_mul _ _).trans (mul_le_of_le_one_left dist_nonneg (by norm_num))

theorem wick_panel_bound [NeZero m] (w : WickExtension m W) (K : CovPanel m)
    {b : ℝ} (l : 0 ≤ b) (h : ∀ i, |K i| ≤ b) : |W K| ≤ b := by
  have z : W 0 = 0 := by
    apply w.2
    refine ⟨Unit,inferInstance,fun _ _ => 0,fun _ _ => by simp [rowDot],?_⟩
    simp [wickValue,gValue,gLog,expoZ,gScore]
  have r := wick_dist w K 0
  rw [z,sub_zero,dist_zero_right] at r
  exact r.trans ((pi_norm_le_iff_of_nonneg l).mpr fun i => by rw [Real.norm_eq_abs];exact h i)

theorem z_bound [NeZero m] (hb : 0 < β) (D : Kern) (w : WickExtension m W)
    (u : Edges m) (y : Fin m → History 1) : |W (zPanel hb D u y)| ≤ covBound β D := by
  apply wick_panel_bound w _ (by unfold covBound;positivity)
  intro p
  rw [zPanel,abs_mul,abs_of_nonneg (sq_nonneg β)]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans ?_) (sq_nonneg _)
  exact ((mul_le_of_le_one_right (norm_nonneg _) (cross_unit ..)).trans
    (scalar_block_bound hb D u p)).trans (by nlinarith [norm_nonneg D])

theorem y_bound [NeZero m] (hb : 0 < β) (D : Kern) (w : WickExtension m W)
    (u : Edges m) : |W (yPanel hb D u)| ≤ covBound β D := by
  apply wick_panel_bound w _ (by unfold covBound;positivity)
  intro p
  rw [yPanel,abs_of_nonneg (by positivity)]
  exact mul_le_mul (by linarith [sq_nonneg β]) (pow_le_pow_left₀ (norm_nonneg _)
    ((scalar_block_bound hb D u p).trans (by linarith)) _) (sq_nonneg _) (sq_nonneg _)

def scalarSample (hb : 0 < β) (D : Kern) (ν : Measure (History 1)) (W : CovPanel m → ℝ)
    (u : Edges m) :=
  (∫ y, W (zPanel hb D u y) ∂iidPaths ν m) - W (yPanel hb D u)

theorem z_meas (hb : 0 < β) (D : Kern) (w : WickExtension m W) (u : Edges m) :
    Measurable (fun y => W (zPanel hb D u y)) :=
by
  have z : Measurable (fun y : Fin m → History 1 => zPanel hb D u y) :=
    (zpanel_meas hb D m).comp (f:=fun y : Fin m → History 1 => (u,y)) (by fun_prop)
  exact w.1.continuous.measurable.comp (f:=fun y : Fin m → History 1 => zPanel hb D u y) z

theorem scalar_sample_cont [NeZero m] (hb : 0 < β) (D : Kern) (w : WickExtension m W) :
    Continuous (scalarSample hb D ν W) := by
  refine Continuous.sub (continuous_of_dominated (bound:=fun _ => covBound β D)
    (F:=fun u y => W (zPanel hb D u y))
    (fun u => (z_meas hb D w u).aestronglyMeasurable) (fun u =>
      Eventually.of_forall fun y => by rw [Real.norm_eq_abs];exact z_bound hb D w u y)
    (integrable_const _) (Eventually.of_forall fun y => w.1.continuous.comp (zpanel_cont hb D y))) ?_
  exact w.1.continuous.comp (ypanel_cont hb D m)

theorem scalar_sample_bound [NeZero m] (hb : 0 < β) (D : Kern) (w : WickExtension m W)
    (u : Edges m) : |scalarSample hb D ν W u| ≤ 2*covBound β D := by
  unfold scalarSample
  rw [two_mul]
  refine (abs_sub ..).trans (add_le_add ?_ (y_bound hb D w u))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=covBound β D) ?_).trans_eq (by simp)
  exact Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (z_bound hb D w u y)

-- REPORTS
end SK
end
end
#check SK.wick_dist
#print axioms SK.wick_dist
#check SK.wick_panel_bound
#print axioms SK.wick_panel_bound
#check SK.z_bound
#print axioms SK.z_bound
#check SK.y_bound
#print axioms SK.y_bound
#check SK.z_meas
#print axioms SK.z_meas
#check SK.scalar_sample_cont
#print axioms SK.scalar_sample_cont
#check SK.scalar_sample_bound
#print axioms SK.scalar_sample_bound
