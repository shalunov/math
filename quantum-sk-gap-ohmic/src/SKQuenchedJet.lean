module
public import SKGaussianParts

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P : Type} [MeasurableSpace P] {ι : Type} [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {V f g : P → ℝ}
variable {b : P → ℝ} {F : ι → P → ℝ} {a c u v : ι → ℝ}

def gVelocity (F : ι → P → ℝ) (u v g : ι → ℝ) (p : P) :=
  ∑ i, ((u i * g i) * F i p + v i * (F i p * F i p))

def gSlope (μ : Measure P) (b : P → ℝ) (F : ι → P → ℝ) (a c u v g : ι → ℝ) :=
  expoE μ (gScore b F a c g) (gVelocity F u v g)

theorem velocity_tame (k : ∀ i, Tame (F i)) (u v g : ι → ℝ) :
    Tame (gVelocity F u v g) :=
  tame_sum (F:=fun i p => ((u i * g i) * F i p + v i * (F i p * F i p)))
    fun i => tame_add (tame_mul (tame_const _) (k i))
      (tame_mul (tame_const _) (tame_mul (k i) (k i)))

theorem slope_terms (h : Tame b) (k : ∀ i, Tame (F i)) (a c u v g : ι → ℝ) :
    gSlope μ b F a c u v g =
    ∑ i, (u i * (g i * gAvg μ b F a c (F i) g) +
      v i * gAvg μ b F a c (fun p => F i p * F i p) g) := by
  have r := score_tame h k a c g
  unfold gSlope gVelocity
  rw [expo_sum (F:=fun i p => (u i * g i) * F i p + v i * (F i p * F i p))
    r (fun i => tame_add (tame_mul (tame_const _) (k i))
      (tame_mul (tame_const _) (tame_mul (k i) (k i))))]
  refine sum_congr rfl fun i _ => ?_
  rw [expo_plus r (tame_mul (tame_const _) (k i))
      (tame_mul (tame_const _) (tame_mul (k i) (k i))),expo_cmul,expo_cmul,mul_assoc]
  rfl

theorem slope_int (h : Tame b) (k : ∀ i, Tame (F i)) (a c u v : ι → ℝ) :
    Integrable (gSlope μ b F a c u v) (white ι) := by
  rw [funext (slope_terms (μ:=μ) h k a c u v)]
  exact integrable_finsetSum _ fun i _ => ((g_product_int h k a c i).const_mul _).add
    ((tame_int (g_avg_tame h k a c (tame_mul (k i) (k i)))).const_mul _)

variable {A C U W : ℝ → ι → ℝ}

omit [MeasurableSpace P] in
theorem score_derivative (b : P → ℝ) (F : ι → P → ℝ)
    (ha : ∀ t i, HasDerivAt (fun x => A x i) (U t i) t)
    (hc : ∀ t i, HasDerivAt (fun x => C x i) (W t i) t) (t : ℝ) (g : ι → ℝ) (p : P) :
    HasDerivAt (fun x => gScore b F (A x) (C x) g p)
      (gVelocity F (U t) (W t) g p) t :=
  (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    (((ha t i).mul_const (g i)).mul_const (F i p)).add
      ((hc t i).mul_const (F i p * F i p)))).const_add (b p)

theorem g_log_diff (h : Tame b) (k : ∀ i, Tame (F i))
    (ha : ∀ t i, HasDerivAt (fun x => A x i) (U t i) t)
    (hc : ∀ t i, HasDerivAt (fun x => C x i) (W t i) t)
    (hu : ∀ i, Continuous fun t => U t i) (hw : ∀ i, Continuous fun t => W t i)
    (g : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun x => gLog μ b F (A x) (C x) g)
      (gSlope μ b F (A t) (C t) (U t) (W t) g) t := by
  have r : LocalCap (fun x => gVelocity F (U x) (W x) g) :=
    window_sum (F:=fun i x p => ((U x i * g i) * F i p + W x i * (F i p * F i p)))
      fun i => window_add (window_mul (scalar_window ((hu i).mul continuous_const)) (fixed_window (k i)))
        (window_mul (scalar_window (hw i)) (fixed_window (tame_mul (k i) (k i))))
  exact log_expo_diff (g_score_cap h k (A:=A) (C:=C) (G:=fun _ => g)
    (fun i => continuous_iff_continuousAt.mpr fun x => (ha x i).continuousAt)
    (fun i => continuous_iff_continuousAt.mpr fun x => (hc x i).continuousAt)
    (fun _ => continuous_const)) r (fun x => score_derivative b F ha hc x g) t

theorem g_value_diff (h : Tame b) (k : ∀ i, Tame (F i))
    (ha : ∀ t i, HasDerivAt (fun x => A x i) (U t i) t)
    (hc : ∀ t i, HasDerivAt (fun x => C x i) (W t i) t)
    (hu : ∀ i, Continuous fun t => U t i) (hw : ∀ i, Continuous fun t => W t i)
    (t : ℝ) :
    HasDerivAt (fun x => gValue μ b F (A x) (C x))
      (∫ g, gSlope μ b F (A t) (C t) (U t) (W t) g ∂white ι) t := by
  choose R r using fun i => (k i).2
  let D := fun i => |U t i| + 1
  let E := fun i => |W t i| + 1
  have z : ∀ᶠ x in 𝓝 t, ∀ i, |U x i| ≤ |D i| ∧ |W x i| ≤ |E i| :=
    eventually_all.mpr fun i => (((hu i).abs.continuousAt.eventually
      (gt_mem_nhds (lt_add_one _))).and ((hw i).abs.continuousAt.eventually
      (gt_mem_nhds (lt_add_one _)))).mono fun _ h' =>
        ⟨h'.1.le.trans (le_abs_self _),h'.2.le.trans (le_abs_self _)⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun x => gLog μ b F (A x) (C x))
    (F':=fun x => gSlope μ b F (A x) (C x) (U x) (W x)) z
    (Eventually.of_forall fun _ => (g_log_int h k _ _).aestronglyMeasurable)
    (g_log_int h k _ _) (slope_int h k _ _ _ _).aestronglyMeasurable
    ?_ (g_cost_int R D E)
    (Eventually.of_forall fun g x _ => g_log_diff h k ha hc hu hw g x)).2
  filter_upwards with g x hx
  rw [Real.norm_eq_abs]
  exact expo_bound (score_tame h k _ _ g) (velocity_tame k _ _ g)
    (g_cost_cap r (fun i => (hx i).1) (fun i => (hx i).2) g)

-- REPORTS
end SK
end
end
#check SK.velocity_tame
#print axioms SK.velocity_tame
#check SK.slope_terms
#print axioms SK.slope_terms
#check SK.slope_int
#print axioms SK.slope_int
#check SK.score_derivative
#print axioms SK.score_derivative
#check SK.g_log_diff
#print axioms SK.g_log_diff
#check SK.g_value_diff
#print axioms SK.g_value_diff
