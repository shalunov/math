module
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import SKDLocalBudget
public import SKDRead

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

variable {ω : Measure GramPoint} [IsProbabilityMeasure ω] {Y : P → GramPoint → ℝ}
variable {b c : GramPoint}


def hitCost (Y : P → GramPoint → ℝ) (g : P) (n : ℕ) (z : GramPoint × GramSample) :=
  firstPay (Metric.ball z.1 (shrinkPin n)) (incCost Y g z.1) z.2

theorem increment_tame (h : Measurable (Function.uncurry Y)) (g : P) (b : GramPoint) :
    Tame (incCost Y g b) := by
  refine ⟨measurable_const.min (measurable_const.sub
    (h.comp (measurable_const.prodMk measurable_id))).abs,1,fun x => ?_⟩
  rw [abs_of_nonneg (cost_bound ..).1]
  exact (cost_bound ..).2

theorem hit_cost_tame (h : Measurable (Function.uncurry Y)) (g : P) (n : ℕ) :
    Tame (hitCost Y g n) := by
  have m : Measurable (Y g) := h.comp (measurable_const.prodMk measurable_id)
  refine ⟨variable_pay (U:=fun b => Metric.ball b (shrinkPin n)) (F:=incCost Y g)
    (fun k => measurableSet_lt (show Measurable
     (fun z : GramPoint × GramSample => dist (z.2 k) z.1) by fun_prop) measurable_const)
    (measurable_const.min ((m.comp measurable_fst).sub (m.comp measurable_snd)).abs),
    1,fun z => pay_cap _ zero_le_one ?_ z.2⟩
  intro c
  rw [abs_of_nonneg (cost_bound ..).1]
  exact (cost_bound ..).2

theorem lane_cost (h : Measurable (Function.uncurry Y)) (g : P) (j i n : ℕ)
    (ω : Measure GramPoint) [IsProbabilityMeasure ω] :
    (∫ z, incCost Y g (z j) (z (localIndex j i n z)) ∂iidStream ω) =
    ∫ b, ∫ w, hitCost Y g n (b,w) ∂iidStream ω ∂ω := by
  have t := hit_cost_tame h g n
  rw [← integral_prod _ (tame_int t),← lane_law ω (lane_inj j i) (lane_after j i),
    integral_map (lane_meas ..).aemeasurable t.1.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [stream_hit ω (lane_inj j i) (lane_after j i) n] with z a
  unfold hitCost firstPay takeLane
  dsimp only
  rw [if_pos a]
  rfl

theorem fixed_weight_hit_bound (hg : 0 ≤ Γ) (hb : 0 < β) (h : Measurable (Function.uncurry Y))
    (g : P) (u : usableWeight ω (rowW Γ hb Y g)) (j i n : ℕ)
    (w : Integrable (chargeAverage Γ hb ω Y (shrinkPin n) g) ω) :
    letI := weight_normalized u
    (∫ z, incCost Y g (z j) (z (localIndex j i n z)) ∂iidStream (weightedDraw ω (rowW Γ hb Y g))) ≤
      ∫ b, chargeAverage Γ hb ω Y (shrinkPin n) g b ∂ω := by
  have := weight_normalized u
  let W := rowW Γ hb Y g
  let L := iidStream (weightedDraw ω W)
  let K := fun b => ∫ z, hitCost Y g n (b,z) ∂L
  have v : Tame K := tame_avg (hit_cost_tame h g n) L
  have z : Integrable (fun b => W b * K b) ω := by
    obtain ⟨m,B,b⟩ := v
    exact (u.2.1.mul_const B).mono' (u.1.mul m).aestronglyMeasurable (.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (rowW_pos hg hb ..)]
      exact mul_le_mul_of_nonneg_left (b x) (rowW_pos hg hb ..).le)
  rw [lane_cost h,weight_integral u]
  apply (div_le_self (integral_nonneg fun b => mul_nonneg (rowW_pos hg hb ..).le
    (integral_nonneg fun y => show 0 ≤ hitCost Y g n (b,y) by
      unfold hitCost firstPay;split;exact (cost_bound ..).1;exact le_rfl)) (weight_mass u)).trans
  apply integral_mono_ae z w
  filter_upwards [Measure.support_mem_ae] with b a
  have p := ENNReal.toReal_pos ((Measure.mem_support_iff_forall b).mp a _
    (Metric.ball_mem_nhds b (shrinkPin_pos n))).ne' (measure_ne_top _ _)
  have q := weighted_lane u Metric.isOpen_ball.measurableSet p (increment_tame h g b)
    (fun c => (cost_bound ..).1)
  unfold chargeAverage pairCharge
  rw [integral_const_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left q (rowW_pos hg hb ..).le

-- REPORTS
end SK
end
end
#check SK.increment_tame
#print axioms SK.increment_tame
#check SK.hit_cost_tame
#print axioms SK.hit_cost_tame
#check SK.lane_cost
#print axioms SK.lane_cost
#check SK.fixed_weight_hit_bound
#print axioms SK.fixed_weight_hit_bound
