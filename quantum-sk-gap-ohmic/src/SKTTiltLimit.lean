module
public import SKTMassBudget

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


theorem positive_small : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioc (0:ℝ) 1 := by
  rw [← nhdsWithin_Ioc_eq_nhdsGT (show (0:ℝ) < 1 from one_pos)]
  exact self_mem_nhdsWithin

theorem segment_slope_iff {f : ℝ → ℝ} :
    HasDerivWithinAt f d (Set.Icc (0:ℝ) 1) 0 ↔
    Tendsto (fun t => (f t-f 0)/t) (𝓝[>] 0) (𝓝 d) := by
  have h : Set.Icc (0:ℝ) 1 \ {0} = Set.Ioc 0 1 := by
    ext t
    simp only [Set.mem_sdiff,Set.mem_Icc,Set.mem_singleton_iff,Set.mem_Ioc]
    constructor <;> intro a <;> constructor <;> grind
  rw [hasDerivWithinAt_iff_tendsto_slope,h,nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
  simp only [funext (fun t => slope_def_field f 0 t),sub_zero]

omit [IsProbabilityMeasure μ] in
theorem tilt_test (a : lightLog μ f) (d : ℝ) (u : P → ℝ) :
    (∫ z, u z ∂logTilt μ d f) =
    (∫ z, Real.exp (d*f z) * u z ∂μ) / Real.exp (d*freeMoment μ f d) := by
  rw [logTilt,integral_withDensity_eq_integral_toReal_smul
    (f:=fun y => ENNReal.ofReal (Real.exp (d*(f y-logDraw μ d f))))
    (measurable_const.mul (a.1.sub measurable_const)).exp.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simp only [mul_sub,Real.exp_sub,div_mul_eq_mul_div,integral_div,freeMoment]

theorem moving_tilt (a : lightLog μ f) {w : ℝ → ℝ} {U : ℝ → P → ℝ}
    (e : Tendsto w (𝓝[>] 0) (𝓝 d))
    (h : ∀ t ∈ Set.Ioc (0:ℝ) 1, w t ∈ Set.Icc (0:ℝ) 1)
    (m : ∀ t ∈ Set.Ioc (0:ℝ) 1, Measurable (U t))
    (b : ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ y, |U t y| ≤ B)
    (p : ∀ y, Tendsto (fun t => U t y) (𝓝[>] 0) (𝓝 (g y))) :
    Tendsto (fun t => ∫ y, U t y ∂logTilt μ (w t) f)
      (𝓝[>] 0) (𝓝 (∫ y, g y ∂logTilt μ d f)) := by
  have j := tendsto_integral_filter_of_dominated_convergence (μ:=μ)
    (F:=fun t y => Real.exp (w t*f y)*U t y) (f:=fun y => Real.exp (d*f y)*g y)
    (fun y => (Real.exp (1*f y)+Real.exp (-1*f y))*B)
    (positive_small.mono fun t ht => ((measurable_const.mul a.1).exp.mul
      (m t ht)).aestronglyMeasurable) (positive_small.mono fun t ht =>
      Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs,abs_mul,Real.abs_exp]
        refine mul_le_mul ?_ (b t ht y) (abs_nonneg _) (by positivity)
        have v := (h t ht).1
        have u := (h t ht).2
        rcases le_total 0 (f y) with l|l
        · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right u l)).trans
            (le_add_of_nonneg_right (Real.exp_pos _).le)
        exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (by linarith : -1 ≤ w t) l)).trans
          (le_add_of_nonneg_left (Real.exp_pos _).le))
    (((a.2 1).add (a.2 (-1))).mul_const _)
    (Eventually.of_forall fun y => ((e.mul_const (f y)).rexp.mul (p y)))
  simp_rw [tilt_test a]
  exact j.div (e.mul (((moment_diff a d).continuousAt.tendsto).comp e)).rexp
    (Real.exp_pos _).ne'

-- REPORTS
end SK
end
end
#check SK.positive_small
#print axioms SK.positive_small
#check SK.segment_slope_iff
#print axioms SK.segment_slope_iff
#check SK.tilt_test
#print axioms SK.tilt_test
#check SK.moving_tilt
#print axioms SK.moving_tilt
