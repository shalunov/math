module
public import SKSampleLog

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {F : ι → P → ℝ} {C : ℝ}

theorem wick_abs (k : ∀ i, Tame (F i)) (r : ∀ p q, rowDot F p q ≤ C) (c : 0 ≤ C) :
    |wickValue μ (fun _ => 0) F| ≤ C/2 := by
  let H := fun (_ : Unit) (_ : P) => (0:ℝ)
  have u : wickValue μ (fun _ => 0) H = 0 := by simp [wickValue,gValue,gLog,expoZ,gScore,H]
  have w := wick_budget (μ:=μ) (tame_const 0) (F:=H) (fun _ => tame_const _) k c
    (fun p q => by simpa [H,rowDot] using r p q)
  rw [u] at w
  rw [abs_of_nonpos (wick_nonpos k)]
  linarith

theorem empirical_int [NeZero m] (k : ∀ i, Tame (F i)) (r : ∀ p q, rowDot F p q ≤ C) (c : 0 ≤ C) :
    Integrable (empiricalWick F) (iidPaths μ m) :=
  (integrable_const (C/2)).mono' (empirical_wick_meas k m).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact wick_abs (F:=empiricalF F x) (fun _ => finite_tame _) (fun i j => r (x i) (x j)) c)

def samplingBill (C t : ℝ) (m : ℕ) := (Real.exp C / m + t^2*Real.exp (3*C))/(2*t)

theorem log_sampling [NeZero m] (k : ∀ i, Tame (F i)) (r : ∀ p q, rowDot F p q ≤ C)
    (c : 0 ≤ C) {t : ℝ} (a : 0 < t) :
    |(∫ x, empiricalWick F x ∂iidPaths μ m) - wickValue μ (fun _ => 0) F| ≤ samplingBill C t m := by
  obtain ⟨u,v⟩ := error_product (μ:=μ) (m:=m) k (fun p => r p p)
  let d := wickValue μ (fun _ => 0) F
  have g := empirical_int (μ:=μ) (m:=m) k r c
  have y : Integrable (fun x => empiricalWick F x - d) (iidPaths μ m) :=
    g.sub (integrable_const d)
  have j := integral_mono_ae (y.abs.const_mul (2*t))
    (u.integral_prod_right.add (integrable_const (t^2*Real.exp (3*C))))
    (u.prod_left_ae.mono fun x h => log_sample_point k (fun p => r p p) x h a)
  simp only [Pi.add_apply,integral_const_mul,integral_add u.integral_prod_right (integrable_const _),
    integral_const,probReal_univ,one_smul] at j
  have w := abs_integral_le_integral_abs (μ:=iidPaths μ m) (f:=fun x => empiricalWick F x - d)
  rw [integral_sub g (integrable_const d),integral_const,probReal_univ,one_smul] at w
  rw [samplingBill,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_left w (by positivity)).trans (j.trans (add_le_add v le_rfl))

theorem sampling_tolerance {ε : ℝ} (h : 0 < ε) (C : ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ m : ℕ in atTop, samplingBill C t m < ε := by
  let t := ε / Real.exp (3*C)
  have a : 0 < t := by unfold t;positivity
  have y : t * Real.exp (3*C) = ε := div_mul_cancel₀ _ (Real.exp_pos _).ne'
  refine ⟨t,a,?_⟩
  filter_upwards [(tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
    Tendsto (fun m : ℕ => Real.exp C / m) atTop (𝓝 0)).eventually
    (gt_mem_nhds (mul_pos a h))] with m r
  rw [samplingBill,div_lt_iff₀ (by positivity)]
  linarith [congrArg (fun z => t*z) y]

-- REPORTS
end SK
end
end
#check SK.wick_abs
#print axioms SK.wick_abs
#check SK.empirical_int
#print axioms SK.empirical_int
#check SK.log_sampling
#print axioms SK.log_sampling
#check SK.sampling_tolerance
#print axioms SK.sampling_tolerance
