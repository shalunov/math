module
public import SKMFullGrid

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
variable {U V : P → ℝ} {W : ℕ → ℝ} {z : ↥Band}

def rowMark (b : ℝ) (U V : P → ℝ) (y : ℝ) (p : P × ℝ) :=
  y*U p.1 + Real.sqrt (V p.1)*p.2 - (b*U p.1*U p.1 + V p.1)/2

def privateLaw (μ : Measure P) := μ.prod (gaussianReal 0 1)

instance privateProb (μ : Measure P) [IsProbabilityMeasure μ] : IsProbabilityMeasure (privateLaw μ) := by
  unfold privateLaw;infer_instance

theorem row_guard (μ : Measure P) [IsProbabilityMeasure μ]
    (u : Measurable U) (h : ∀ p, |U p| ≤ 1) (v : Tame V) (b : ℝ) :
    ∃ A, majorMark (privateLaw μ) A ∧ belowMark A (rowMark b U V) := by
  obtain ⟨j,K,g⟩ := v
  let B := |b|+|K|
  let t := Real.sqrt |K|
  let a := fun z => B+t* |z|
  have c : majorMark (gaussianReal 0 1) a := private_major .. 
  refine ⟨fun p => a p.2,⟨c.1.comp measurable_snd,c.2.1.comp_snd μ,fun d => (c.2.2 d).comp_snd μ⟩,
    by unfold Function.uncurry rowMark;fun_prop,?_⟩
  rintro y ⟨p,z⟩
  have r := (g p).trans (le_abs_self K)
  have x : |b * U p * U p| ≤ |b| := by
    rw [abs_mul,abs_mul]
    exact (mul_le_of_le_one_right (by positivity) (h p)).trans
      (mul_le_of_le_one_right (by positivity) (h p))
  have w : |Real.sqrt (V p) * z| ≤ t* |z| := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ((le_abs_self _).trans r)) (abs_nonneg _)
  have q : |y * U p| ≤ |y| := by
    rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (h _)
  dsimp only [rowMark,a,B]
  refine (abs_sub ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_add_le (b*U p*U p) (V p),abs_nonneg b,abs_nonneg K]

theorem row_branch (u : Measurable U) (h : ∀ p, |U p| ≤ 1) (v : Tame V)
    (w : ∀ p, 0 ≤ V p) (μ : Measure P) [IsProbabilityMeasure μ] (b y : ℝ) :
    logBranch (privateLaw μ) 1 (rowMark b U V) y =
      Real.log (∫ p, Real.exp (y*U p - b*U p*U p/2) ∂μ) := by
  obtain ⟨A,a,j⟩ := row_guard μ u h v b
  rw [logBranch,if_neg one_ne_zero,div_one,privateLaw,integral_prod _ (mark_exp_slice a j 1 y)]
  apply congrArg Real.log
  apply integral_congr_ae
  filter_upwards with p
  have e (z : ℝ) : 1*rowMark b U V y (p,z) =
      Real.sqrt (V p)*z + (y*U p-(b*U p*U p + V p)/2) := by unfold rowMark;ring
  have t : (∫ z, Real.exp (Real.sqrt (V p)*z) ∂gaussianReal 0 1) =
      Real.exp ((Real.sqrt (V p))^2/2) := by
    simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ:=0) (v:=1)) (Real.sqrt (V p))
  simp_rw [e,Real.exp_add,integral_mul_const,t,Real.sq_sqrt (w _)]
  rw [← Real.exp_add]
  congr 1
  ring

-- REPORTS
end SK
end
end
#check SK.row_guard
#print axioms SK.row_guard
#check SK.row_branch
#print axioms SK.row_branch
