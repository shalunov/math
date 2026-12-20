module
public import SKExpoAvg

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {P : Type} [MeasurableSpace P] {ι : Type} [Fintype ι]
variable {μ : Measure P} [IsProbabilityMeasure μ] {V f g : P → ℝ}
variable {b : P → ℝ} {F : ι → P → ℝ} {a c u v : ι → ℝ}

def gScore (b : P → ℝ) (F : ι → P → ℝ) (a c g : ι → ℝ) (p : P) :=
  b p + ∑ i, ((a i * g i) * F i p + c i * (F i p * F i p))

def gAvg (μ : Measure P) (b : P → ℝ) (F : ι → P → ℝ) (a c : ι → ℝ)
    (f : P → ℝ) (g : ι → ℝ) := expoE μ (gScore b F a c g) f

def gLog (μ : Measure P) (b : P → ℝ) (F : ι → P → ℝ) (a c g : ι → ℝ) :=
  Real.log (expoZ μ (gScore b F a c g))

def gValue (μ : Measure P) (b : P → ℝ) (F : ι → P → ℝ) (a c : ι → ℝ) :=
  ∫ g, gLog μ b F a c g ∂white ι

def gCost (R : ι → ℝ) (a c g : ι → ℝ) :=
  ∑ i, (|a i| * |g i| * R i + |c i| * (R i * R i))

theorem g_cost_int (R a c : ι → ℝ) : Integrable (gCost R a c) (white ι) :=
  integrable_finsetSum _ fun i _ =>
    (((white_int i).abs.const_mul |a i|).mul_const (R i)).add (integrable_const _)

omit [MeasurableSpace P] in
theorem g_cost_cap {R : ι → ℝ} (r : ∀ i p, |F i p| ≤ R i)
    (ha : ∀ i, |a i| ≤ |u i|) (hc : ∀ i, |c i| ≤ |v i|) (g : ι → ℝ) (p : P) :
    |∑ i, ((a i * g i) * F i p + c i * (F i p * F i p))| ≤ gCost R u v g := by
  refine (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => (abs_add_le ..).trans ?_)
  simp only [abs_mul]
  have : 0 ≤ R i := (abs_nonneg _).trans (r i p)
  gcongr ?_ * _ * ?_ + ?_ * (?_ * ?_) <;> first | exact ha i | exact hc i | exact r i p

theorem score_tame (h : Tame b) (k : ∀ i, Tame (F i)) (a c g : ι → ℝ) :
    Tame (gScore b F a c g) :=
  tame_add h (tame_sum (F:=fun i p => ((a i * g i) * F i p + c i * (F i p * F i p)))
    fun i => tame_add (tame_mul (tame_const _) (k i))
      (tame_mul (tame_const _) (tame_mul (k i) (k i))))

theorem g_score_cap (h : Tame b) (k : ∀ i, Tame (F i))
    {A C G : ℝ → ι → ℝ} (ha : ∀ i, Continuous fun t => A t i)
    (hc : ∀ i, Continuous fun t => C t i) (hg : ∀ i, Continuous fun t => G t i) :
    LocalCap (fun t => gScore b F (A t) (C t) (G t)) :=
  window_add (fixed_window h)
    (window_sum (F:=fun i t p => ((A t i * G t i) * F i p + C t i * (F i p * F i p)))
      fun i => window_add (window_mul (scalar_window ((ha i).mul (hg i))) (fixed_window (k i)))
        (window_mul (scalar_window (hc i)) (fixed_window (tame_mul (k i) (k i)))))

theorem score_joint (h : Tame b) (k : ∀ i, Tame (F i)) (a c : ι → ℝ) :
    Measurable (fun z : (ι → ℝ) × P => gScore b F a c z.1 z.2) := by
  unfold gScore
  refine (h.1.comp measurable_snd).add (Finset.measurable_fun_sum _ fun i _ => ?_)
  have m := (k i).1
  exact ((measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).mul
    (m.comp measurable_snd)).add (measurable_const.mul ((m.comp measurable_snd).mul
      (m.comp measurable_snd)))

theorem g_z_m (μ : Measure P) [IsProbabilityMeasure μ]
    (h : Tame b) (k : ∀ i, Tame (F i)) (a c : ι → ℝ) :
    Measurable (fun g => expoZ μ (gScore b F a c g)) :=
  (score_joint h k a c).exp.stronglyMeasurable.integral_prod_right.measurable

theorem g_avg_m (h : Tame b) (k : ∀ i, Tame (F i)) (a c : ι → ℝ) (t : Tame f) :
    Measurable (gAvg μ b F a c f) :=
  ((score_joint h k a c).exp.mul (t.1.comp measurable_snd)).stronglyMeasurable.integral_prod_right.measurable.div
    (g_z_m μ h k a c)

theorem g_avg_tame (h : Tame b) (k : ∀ i, Tame (F i)) (a c : ι → ℝ) (t : Tame f) :
    Tame (gAvg μ b F a c f) := by
  obtain ⟨C,r⟩ := t.2
  exact ⟨g_avg_m h k a c t,C,fun g => expo_bound (score_tame h k a c g) t r⟩

theorem g_log_int (h : Tame b) (k : ∀ i, Tame (F i)) (a c : ι → ℝ) :
    Integrable (gLog μ b F a c) (white ι) := by
  obtain ⟨L,q⟩ := h.2
  choose R r using fun i => (k i).2
  refine ((integrable_const L).add (g_cost_int R a c)).mono' (g_z_m μ h k a c).log.aestronglyMeasurable ?_
  filter_upwards with g
  rw [Real.norm_eq_abs]
  apply log_expo_bound (score_tame h k a c g)
  exact fun p => (abs_add_le ..).trans (add_le_add (q p)
    (g_cost_cap r (a:=a) (c:=c) (fun _ => le_rfl) (fun _ => le_rfl) g p))

-- REPORTS
end SK
end
end
#check SK.g_cost_int
#print axioms SK.g_cost_int
#check SK.g_cost_cap
#print axioms SK.g_cost_cap
#check SK.score_tame
#print axioms SK.score_tame
#check SK.g_score_cap
#print axioms SK.g_score_cap
#check SK.score_joint
#print axioms SK.score_joint
#check SK.g_z_m
#print axioms SK.g_z_m
#check SK.g_avg_m
#print axioms SK.g_avg_m
#check SK.g_avg_tame
#print axioms SK.g_avg_tame
#check SK.g_log_int
#print axioms SK.g_log_int
