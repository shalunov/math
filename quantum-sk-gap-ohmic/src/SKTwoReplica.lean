module
public import SKQuenchedJet

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P : Type} [MeasurableSpace P] {ι : Type} [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {V f g : P → ℝ}
variable {b : P → ℝ} {F : ι → P → ℝ} {a c u v : ι → ℝ}

theorem slope_parts (h : Tame b) (k : ∀ i, Tame (F i)) (a c u v : ι → ℝ) :
    (∫ g, gSlope μ b F a c u v g ∂white ι) =
    ∫ g, ∑ i, (u i * (a i * gVar μ b F a c i g) +
      v i * gAvg μ b F a c (fun p => F i p * F i p) g) ∂white ι := by
  have t (i : ι) := ((tame_int (μ:=white ι)
    (g_avg_tame (μ:=μ) h k a c (tame_mul (k i) (k i)))).const_mul (v i))
  have r (i : ι) := (g_product_int (μ:=μ) h k a c i).const_mul (u i)
  have s (i : ι) := ((tame_int (μ:=white ι)
    (g_var_tame (μ:=μ) h k a c i)).const_mul (a i)).const_mul (u i)
  erw [funext (slope_terms (μ:=μ) h k a c u v),integral_finsetSum Finset.univ (fun i _ => (r i).add (t i)),
    integral_finsetSum Finset.univ (fun i _ => (s i).add (t i))]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  rw [integral_add (r i) (t i),integral_add (s i) (t i)]
  congr 1
  rw [integral_const_mul,gaussian_variance h k,integral_const_mul (u i)]

theorem self_cancel (h : Tame b) (k : ∀ i, Tame (F i)) (a c u v : ι → ℝ)
    (hv : ∀ i, v i = -(u i * a i)) :
    (∫ g, gSlope μ b F a c u v g ∂white ι) =
      ∫ g, ∑ i, v i * gAvg μ b F a c (F i) g * gAvg μ b F a c (F i) g ∂white ι := by
  rw [slope_parts h k]
  apply integral_congr_ae
  filter_upwards with g
  refine sum_congr rfl fun i _ => ?_
  rw [hv,gVar]
  ring

theorem expo_linear (h : Tame V) (k : ∀ i, Tame (F i)) (a : ι → ℝ) :
    expoE μ V (fun p => ∑ i, a i * F i p) = ∑ i, a i * expoE μ V (F i) := by
  rw [expo_sum (F:=fun i p => a i * F i p) h (fun i => tame_mul (tame_const _) (k i))]
  simp only [expo_cmul]

theorem replica_nonneg (h : Tame V) (k : ∀ i, Tame (F i)) (v : ι → ℝ)
    (r : ∀ p q, 0 ≤ ∑ i, v i * F i p * F i q) :
    0 ≤ ∑ i, v i * expoE μ V (F i) * expoE μ V (F i) := by
  have j (q : P) : 0 ≤ ∑ i, (v i * expoE μ V (F i)) * F i q := by
    have t := expo_nonneg (μ:=μ) h (r q)
    rw [expo_linear h k (fun i => v i * F i q)] at t
    simpa only [mul_right_comm (v _) (F _ q)] using t
  have t := expo_nonneg (μ:=μ) h j
  rw [expo_linear h k (fun i => v i * expoE μ V (F i))] at t
  exact t

theorem slope_nonneg (h : Tame b) (k : ∀ i, Tame (F i)) (a c u v : ι → ℝ)
    (hv : ∀ i, v i = -(u i * a i))
    (r : ∀ p q, 0 ≤ ∑ i, v i * F i p * F i q) :
    0 ≤ ∫ g, gSlope μ b F a c u v g ∂white ι := by
  rw [self_cancel h k a c u v hv]
  exact integral_nonneg fun g => replica_nonneg (score_tame h k a c g) k v r

-- REPORTS
end SK
end
end
#check SK.slope_parts
#print axioms SK.slope_parts
#check SK.self_cancel
#print axioms SK.self_cancel
#check SK.expo_linear
#print axioms SK.expo_linear
#check SK.replica_nonneg
#print axioms SK.replica_nonneg
#check SK.slope_nonneg
#print axioms SK.slope_nonneg
