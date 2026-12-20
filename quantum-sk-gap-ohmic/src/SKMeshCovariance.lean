module
public import SKCavityMesh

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
variable {α : Measure ↥Band} {z : ↥Band} {r : ↥Band}

theorem grid_norm_gap (hb : 0 < β) (D : Kern) (k : ℕ) {u : Edges m} (a : ∀ i, 0 ≤ (u i).val)
    (p : Fin m × Fin m) :
    ‖scalarBlock hb D u p - scalarBlock hb D (coarse k u) p‖ ≤ 1/((k:ℝ)+1) := by
  unfold scalarBlock
  split_ifs
  · rw [sub_self,norm_zero];positivity
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) (probe_cap hb 0)).trans ?_
  unfold symEdge
  split_ifs with i j
  · exact (mesh_error k (a ⟨p,i⟩)).2
  · exact (mesh_error k (a ⟨(p.2,p.1),j⟩)).2
  rw [sub_self,abs_zero];positivity

theorem grid_cov_gap (hb : 0 < β) (D : Kern) (k : ℕ) {u : Edges m} (a : ∀ i, 0 ≤ (u i).val)
    (y : Fin m → History 1) :
    dist (zPanel hb D u y) (zPanel hb D (coarse k u) y) ≤ frameCost β D * (1/((k:ℝ)+1)) ∧
    dist (yPanel hb D u) (yPanel hb D (coarse k u)) ≤ frameCost β D * (1/((k:ℝ)+1)) := by
  have l := mul_nonneg (frame_nonneg β D) (show (0:ℝ) ≤ 1/((k:ℝ)+1) by positivity)
  constructor
  · refine (dist_pi_le_iff l).mpr fun p => ?_
    rw [Real.dist_eq,zPanel,zPanel,← mul_sub,← inner_sub_left,abs_mul,abs_of_nonneg (sq_nonneg β),
      frameCost,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (abs_real_inner_le_norm ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (cross_unit ..)).trans ((grid_norm_gap hb D k a p).trans
        (le_mul_of_one_le_left (by positivity) (by linarith [norm_nonneg D]))))
  refine (dist_pi_le_iff l).mpr fun p => ?_
  rw [Real.dist_eq,yPanel,yPanel,← mul_sub,sq_sub_sq,abs_mul,abs_of_nonneg (by positivity),
    abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have h := (abs_norm_sub_norm_le ..).trans (grid_norm_gap hb D k a p)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (add_le_add (scalar_block_bound hb D u p) (scalar_block_bound hb D (coarse k u) p))
    h (abs_nonneg _) (by positivity)) (by positivity : 0 ≤ β^2/2)).trans ?_
  unfold frameCost
  linarith [show 0 ≤ β^2 * (1/((k:ℝ)+1)) by positivity]

theorem coarse_sample [NeZero m] (hb : 0 < β) (D : Kern) (w : WickExtension m W)
    (k : ℕ) {u : Edges m} (a : ∀ i, 0 ≤ (u i).val) :
    |scalarSample hb D ν W u - scalarSample hb D ν W (coarse k u)| ≤
    2 * (frameCost β D * (1/((k:ℝ)+1))) := by
  have l (v : Edges m) : Integrable (fun y => W (zPanel hb D v y)) (iidPaths ν m) :=
    tame_int ⟨z_meas hb D w v,_,z_bound hb D w v⟩
  obtain ⟨y,_⟩ := (Eventually.of_forall (fun _ : Fin m → History 1 => trivial) :
    ∀ᵐ _ ∂iidPaths ν m, True).exists
  unfold scalarSample
  rw [sub_sub_sub_comm,← integral_sub (l _) (l _),two_mul]
  exact (abs_sub ..).trans (add_le_add
    (abs_prob (fun t => (wick_dist w _ _).trans (grid_cov_gap hb D k a t).1))
    ((wick_dist w _ _).trans (grid_cov_gap hb D k a y).2))

-- REPORTS
end SK
end
end
#check SK.grid_norm_gap
#print axioms SK.grid_norm_gap
#check SK.grid_cov_gap
#print axioms SK.grid_cov_gap
#check SK.coarse_sample
#print axioms SK.coarse_sample
