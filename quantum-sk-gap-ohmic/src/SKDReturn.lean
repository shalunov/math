module
public import SKDGeometry

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

def shrinkPin (n : ℕ) := (1/2:ℝ)^n

theorem shrinkPin_pos (n : ℕ) : 0 < shrinkPin n := by unfold shrinkPin; positivity

theorem shrinkPin_sum : Summable shrinkPin :=
  summable_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)

theorem shrinkPin_limit {E : Type} [MetricSpace E] {p : E} {v : ℕ → E}
    (e : ∀ n, v n ∈ Metric.ball p (shrinkPin n)) : Tendsto v atTop (𝓝 p) := by
  apply Metric.tendsto_nhds.mpr
  intro ε k
  filter_upwards [shrinkPin_sum.tendsto_atTop_zero.eventually (gt_mem_nhds k)] with n hn
  exact (Metric.mem_ball.mp (e n)).trans hn

theorem stream_hit (μ : Measure GramPoint) [IsProbabilityMeasure μ]
    {r : ℕ → ℕ} (u : Function.Injective r) (b : ∀ k, j ≠ r k) (n : ℕ) :
    ∀ᵐ z ∂iidStream μ, ∃ k, z (r k) ∈ Metric.ball (z j) (shrinkPin n) := by
  have v : MeasurableSet {w : GramPoint × GramSample | ∃ k, w.2 k ∈ Metric.ball w.1 (shrinkPin n)} := by
    rw [Set.ofPred_exists]
    apply MeasurableSet.iUnion
    intro k
    exact measurableSet_lt (show Measurable (fun w : GramPoint × GramSample => dist (w.2 k) w.1) by fun_prop) measurable_const
  have a : ∀ᵐ w ∂μ.prod (iidStream μ), ∃ k, w.2 k ∈ Metric.ball w.1 (shrinkPin n) := by
    rw [Measure.ae_prod_iff_ae_ae v]
    filter_upwards [Measure.support_mem_ae] with y hy
    exact hit_exists μ Metric.isOpen_ball.measurableSet (ENNReal.toReal_pos
      ((Measure.mem_support_iff_forall y).mp hy _ (Metric.ball_mem_nhds y (shrinkPin_pos n))).ne'
      (measure_ne_top _ _))
  rw [← lane_law μ u b] at a
  exact ae_of_ae_map (lane_meas ..).aemeasurable a

theorem stream_radius (μ : Measure GramPoint) [IsProbabilityMeasure μ] (hb : 0 < β) :
    ∀ᵐ z ∂iidStream μ, frameRegular hb (gramBlocks hb z) →
      ∀ j, cloneActualDualRadius hb (blockCompletion (gramBlocks hb z)) j = gramRadius (z j) := by
  have v (j n : ℕ) := stream_hit μ (j:=j) (r:=fun k => j+n+1+k)
    (by intro k l e;exact Nat.add_left_cancel e) (fun k => by dsimp; omega) n
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (v j)] with z h
  intro a j
  choose k b using h j
  refine gram_radius_return hb a j (p:=fun n => j+n+1+k n) ?_ (shrinkPin_limit b)
  apply tendsto_atTop.mpr
  intro l
  filter_upwards [eventually_ge_atTop l] with n hn
  omega

def lane (j i k : ℕ) := j+1+Nat.pair i k

theorem separate_lane {a b i k : ℕ} (e : lane j a i = lane j b k) : a = b ∧ i = k :=
  Nat.pair_eq_pair.mp (Nat.add_left_cancel e)

theorem lane_inj (j i : ℕ) : Function.Injective (lane j i) := fun _ _ h => (separate_lane h).2

theorem lane_after (j i k : ℕ) : j ≠ lane j i k := by unfold lane; omega

def localIndex (j i n : ℕ) (z : GramSample) :=
  lane j i (seek fun k => z (lane j i k) ∈ Metric.ball (z j) (shrinkPin n))

theorem stream_returns (μ : Measure GramPoint) [IsProbabilityMeasure μ] :
    ∀ᵐ z ∂iidStream μ, ∀ j i n, z (localIndex j i n z) ∈ Metric.ball (z j) (shrinkPin n) := by
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => ae_all_iff.mpr fun n => ?_
  filter_upwards [stream_hit μ (lane_inj j i) (lane_after j i) n] with z a
  exact seek_found a

-- REPORTS
end SK
end
end
#check SK.shrinkPin_pos
#print axioms SK.shrinkPin_pos
#check SK.shrinkPin_sum
#print axioms SK.shrinkPin_sum
#check SK.shrinkPin_limit
#print axioms SK.shrinkPin_limit
#check SK.stream_hit
#print axioms SK.stream_hit
#check SK.stream_radius
#print axioms SK.stream_radius
#check SK.separate_lane
#print axioms SK.separate_lane
#check SK.lane_inj
#print axioms SK.lane_inj
#check SK.lane_after
#print axioms SK.lane_after
#check SK.stream_returns
#print axioms SK.stream_returns
