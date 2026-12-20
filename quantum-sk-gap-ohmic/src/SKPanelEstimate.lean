module
public import SKGoodFrame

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

def frameCost (β : ℝ) (D : Kern) := β^2*(‖D‖+3)
theorem frame_nonneg (β : ℝ) (D : Kern) : 0 ≤ frameCost β D := by unfold frameCost;positivity

theorem panel_scalar_error {a u v : ℝ} (β : ℝ) (D : Kern) (_e : 0 < ε)
    (h : |1-a| ≤ ε) (b : |u| ≤ 1) (c : |u-v| ≤ (‖D‖+2)*ε) :
    |β^2*a*u - β^2*v| ≤ frameCost β D * ε := by
  rw [show β^2*a*u - β^2*v = β^2*((u-v)-(1-a)*u) by ring,abs_mul,abs_of_nonneg (sq_nonneg β)]
  have r : |(1-a)*u| ≤ ε := by
    rw [abs_mul];exact (mul_le_of_le_one_right (abs_nonneg _) b).trans h
  rw [frameCost,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans ((add_le_add c r).trans_eq (by ring))) (sq_nonneg _)

theorem frame_errors (hn : 0 < n) (hb : 0 < β) (w : WickExtension m W)
    (e : 0 < ε) (h : |1-cavityAmp n^2| ≤ ε) (p : Fin m → History n)
    (g : goodFrame hb D ε p) (y : Fin m → History 1) :
    |empiricalWick (rowLoad β) (fun i => (p i,y i)) - W (zPanel hb D (observed β p) y)| ≤
      frameCost β D * ε ∧
    |empiricalWick (missingPart β) (fun i => (p i,y i)) - W (yPanel hb D (observed β p))| ≤
      frameCost β D * ε := by
  have f := mul_nonneg (frame_nonneg β D) e.le
  rw [← empirical_eval w,← empirical_eval w]
  constructor
  · refine (wick_dist w _ _).trans ((dist_pi_le_iff f).mpr ?_)
    rintro ⟨i,j⟩
    rw [Real.dist_eq,rowDot,row_cov hn,zPanel]
    apply panel_scalar_error β D e h
    · exact (abs_real_inner_le_norm ..).trans
        (mul_le_one₀ (cross_unit ..) (norm_nonneg _) (cross_unit ..))
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (cross_unit ..)).trans
      ((g i j).trans (le_mul_of_one_le_left e.le (by linarith [norm_nonneg D]))))
  refine (wick_dist w _ _).trans ((dist_pi_le_iff f).mpr ?_)
  rintro ⟨i,j⟩
  rw [Real.dist_eq,rowDot,missing_dot hn,yPanel]
  let R := Rblock β (p i) (p j)
  let S := scalarBlock hb D (observed β p) (i,j)
  have u : ‖R‖ ≤ 1 := cross_unit ..
  have v : ‖S‖ ≤ ‖D‖+1 := scalar_block_bound ..
  have b : |‖R‖^2/2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [norm_nonneg R]
  have c : |‖R‖^2/2 - ‖S‖^2/2| ≤ (‖D‖+2)*ε := by
    rw [← sub_div,sq_sub_sq,abs_div,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have a : |‖R‖-‖S‖| ≤ ε := (abs_norm_sub_norm_le ..).trans (g i j)
    have j := mul_le_mul (show ‖R‖+‖S‖ ≤ ‖D‖+2 by linarith) a (abs_nonneg _) (by positivity)
    rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_pos (by positivity : 0 < ‖D‖+2) e]
  change |cavityAmp n^2 * (β^2/2) * ‖R‖^2 - β^2/2 * ‖S‖^2| ≤ _
  convert panel_scalar_error β D e h b c using 2; ring

-- REPORTS
end SK
end
end
#check SK.frame_nonneg
#print axioms SK.frame_nonneg
#check SK.panel_scalar_error
#print axioms SK.panel_scalar_error
#check SK.frame_errors
#print axioms SK.frame_errors
