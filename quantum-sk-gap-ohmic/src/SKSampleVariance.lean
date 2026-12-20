module
public import SKUniformSample

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {P ι : Type} [MeasurableSpace P] [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {F : ι → P → ℝ} {C : ℝ}

def empiricalF (F : ι → P → ℝ) (x : Fin m → P) := fun i j => F i (x j)

def massError (μ : Measure P) (F : ι → P → ℝ) (g : ι → ℝ) (x : Fin m → P) :=
  (rowMass (flat m) (empiricalF F x) g - rowMass μ F g)^2

omit [MeasurableSpace P] in
theorem empirical_mass (F : ι → P → ℝ) (g : ι → ℝ) (x : Fin m → P) :
    rowMass (flat m) (empiricalF F x) g =
    (∑ i, Real.exp (rowNoise F g (x i))) / m :=
  flat_integral (fun i => Real.exp (rowNoise F g (x i)))

theorem error_int (k : ∀ i, Tame (F i)) (g : ι → ℝ) (m : ℕ) :
    Integrable (massError μ F g) (iidPaths μ m) := by
  unfold massError
  simp only [empirical_mass,div_eq_mul_inv]
  exact tame_int (tame_sq (tame_sub (tame_mul (tame_sum fun i =>
    pair_tame (r:=fun x : Fin m → P => x i) (tame_exp (noise_tame k g)) (measurable_pi_apply i)) (tame_const _)) (tame_const _)))

theorem empirical_variance [NeZero m] {f : P → ℝ} (u : Tame f) :
    (∫ x, ((∑ i, f (x i)) / m - ∫ p, f p ∂μ)^2 ∂iidPaths μ m) ≤
      (∫ p, f p ^ 2 ∂μ) / m := by
  let y := ∫ p, f p ∂μ
  let d := fun p => f p - y
  have h : 0 < (m:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have w : Tame d := tame_sub u (tame_const _)
  have a : (∫ p, d p ∂μ) = 0 := by
    simp [d,y,integral_sub (tame_int u) (integrable_const _)]
  have t (x : Fin m → P) : (∑ i, f (x i)) / m - (∫ p, f p ∂μ) = (∑ i, d (x i)) / m := by
    simp only [d,y,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp
  simp_rw [t,div_pow]
  rw [integral_div,centered_column w a,show (m:ℝ)^2 = m*m by ring,
    mul_div_mul_left _ _ h.ne']
  apply div_le_div_of_nonneg_right _ h.le
  have f₁ (p) : d p ^ 2 = f p ^ 2 - (2*y)*f p + y^2 := by unfold d;ring
  have j : Integrable (fun p => f p ^ 2 - (2*y)*f p) μ :=
    (tame_int (tame_sq u)).sub ((tame_int u).const_mul _)
  simp_rw [f₁]
  rw [integral_add j (integrable_const _),integral_sub (tame_int (tame_sq u))
    ((tame_int u).const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul]
  unfold y
  nlinarith [sq_nonneg (∫ p, f p ∂μ)]

theorem square_noise (k : ∀ i, Tame (F i)) (r : ∀ p, rowDot F p p ≤ C) :
    let M := fun g => ∫ p, Real.exp (rowNoise F g p) ^ 2 ∂μ
    Integrable M (white ι) ∧ (∫ g, M g ∂white ι) ≤ Real.exp C := by
  intro M
  have w := pair_tame (dot_tame k) (r:=fun p => (p,p)) (measurable_id.prodMk measurable_id)
  have t := exp_swap (μ:=μ) (f:=fun g p => 2*rowNoise F g p)
    ((measurable_const (a:=(2:ℝ))).mul (noise_meas k)) w (fun p => by
      rw [noise_scaled];simp only [Function.uncurry];congr 1;ring)
  have u : M = fun g => expoZ μ (fun p => 2 * rowNoise F g p) := by
    funext g
    simp [M,expoZ,two_mul,Real.exp_add,sq]
  rw [u]
  refine ⟨t.1,t.2.trans_le ?_⟩
  exact (integral_mono (tame_int (μ:=μ) (tame_exp w)) (integrable_const (Real.exp C))
    (fun p => Real.exp_le_exp.mpr (r p))).trans_eq (by simp)

-- REPORTS
end SK
end
end
#check SK.empirical_mass
#print axioms SK.empirical_mass
#check SK.error_int
#print axioms SK.error_int
#check SK.empirical_variance
#print axioms SK.empirical_variance
#check SK.square_noise
#print axioms SK.square_noise
