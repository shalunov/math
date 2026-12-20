module
public import SKDSum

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
variable {ξ : Measure T} [IsProbabilityMeasure ξ] {κ : Kernel T GramPoint} [IsMarkovKernel κ]
variable {Y : P → GramPoint → ℝ}

theorem bias_hit_limit (hg : 0 ≤ Γ) (h : Measurable (Function.uncurry Y))
    (v : ∀ᵐ t ∂ξ, fieldMarginals hb (κ t) μ Y) :
    ∀ᵐ z ∂successorMeasure hg hb ξ μ κ h, ∀ j i,
      Tendsto (fun n => Y z.1.2 (z.2 (localIndex j i n z.2))) atTop (𝓝 (Y z.1.2 (z.2 j))) := by
  refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun i => ?_
  have k (n) := search_error_tame T h j i n
  have a (n) (z) : 0 ≤ searchError T Y j i n z := (cost_bound ..).1
  have s := Summable.of_nonneg_of_le (fun n => integral_nonneg (a n))
    (search_L1 hg h v j i) (shrinkPin_sum.mul_right (scanConstant β))
  filter_upwards [summable_hits k a s] with z g
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [g.eventually (gt_mem_nhds (lt_min zero_lt_one e))] with n hn
  change min _ _ < min (1:ℝ) ε at hn
  rw [Real.dist_eq,abs_sub_comm]
  rcases min_lt_iff.mp hn with l|l
  · exact (l.not_ge (min_le_left ..)).elim
  exact l.trans_le (min_le_right ..)

theorem decoded_meas (hb : 0 < β) : MeasurableSet {z | decodedGram hb z} := by
  unfold decodedGram
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => measurableSet_eq_fun
    ((radius_measurable hb j).comp (gram_continuous_blocks hb).measurable)
    (show Measurable (fun z : GramSample => gramRadius (z j)) by unfold gramRadius;fun_prop)

theorem returns_meas : MeasurableSet {z | nearMarked z} := by
  unfold nearMarked
  simp only [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun n => ?_
  have v : Measurable (fun z : GramSample => z (localIndex j i n z)) :=
    variable_eval (K:=fun k z => z k) (local_meas j i n) (fun k => measurable_pi_apply k)
  exact measurableSet_lt (v.dist (measurable_pi_apply _)) measurable_const

theorem successor_return (hg : 0 ≤ Γ) (hb : 0 < β) (ξ : Measure T) [IsProbabilityMeasure ξ]
    (μ : Measure P) [IsProbabilityMeasure μ] (κ : Kernel T GramPoint) [IsMarkovKernel κ]
    (h : Measurable (Function.uncurry Y)) :
    ∀ᵐ z ∂successorMeasure hg hb ξ μ κ h,
      nearMarked z.2 ∧ (frameRegular hb (gramBlocks hb z.2) → decodedGram hb z.2) := by
  apply Measure.ae_compProd_of_ae_ae
  · exact (measurable_snd returns_meas).inter
      (((measurable_snd ((gram_continuous_blocks hb).measurable
        (frame_meas hb))).compl).union (measurable_snd (decoded_meas hb)) |>.congr
          (by ext; simp [imp_iff_not_or];rfl))
  filter_upwards with t
  exact (stream_returns (drawnKernel hg hb κ h t)).and
    (stream_radius (drawnKernel hg hb κ h t) hb)

-- REPORTS
end SK
end
end
#check SK.bias_hit_limit
#print axioms SK.bias_hit_limit
#check SK.decoded_meas
#print axioms SK.decoded_meas
#check SK.returns_meas
#print axioms SK.returns_meas
#check SK.successor_return
#print axioms SK.successor_return
