import Lipecki2015.Setwise
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal NNReal
open InvariantsAndUniversality.MeasureGeometry InvariantsAndUniversality.StatisticalExperiments Phi26
namespace Lipecki2015
set_option maxHeartbeats 500000
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {μ ν : Measure X} {p : S → X} {b : X → ℝ≥0∞} {v w : Measure S}

def cut (b : X → ℝ≥0∞) (n : ℕ) (x : X) := min (b x) (n : ℝ≥0∞)

def tail (μ : Measure X) (b : X → ℝ≥0∞) (n : ℕ) := ∫⁻ x, b x - n ∂μ

theorem variation_eq (v w : Measure S) [IsFiniteMeasure v] [IsFiniteMeasure w] :
    (v.toSignedMeasure - w.toSignedMeasure).totalVariation univ =
      (v-w) univ + (w-v) univ := by
  rw [SignedMeasure.totalVariation, Measure.toJordanDecomposition_toSignedMeasure_sub]
  rfl

theorem truncate_norm (hp : Measurable p) (m : v.map p = μ)
    (hb : Measurable b) (fin : (∫⁻ x, b x ∂μ) ≠ ∞) (n : ℕ)
    [IsFiniteMeasure (v.withDensity (b ∘ p))] [IsFiniteMeasure (v.withDensity (cut b n ∘ p))] :
    ((v.withDensity (b ∘ p)).toSignedMeasure -
      (v.withDensity (cut b n ∘ p)).toSignedMeasure).totalVariation univ = tail μ b n := by
  have l : v.withDensity (cut b n ∘ p) ≤ v.withDensity (b ∘ p) :=
    withDensity_mono (Eventually.of_forall fun _ => min_le_left _ _)
  rw [variation_eq,Measure.sub_eq_zero_of_le l,Measure.coe_zero,Pi.zero_apply,add_zero]
  exact truncate hp m hb fin n

theorem tail_zero (hb : Measurable b) (fin : (∫⁻ x, b x ∂μ) ≠ ∞) :
    Tendsto (tail μ b) atTop (𝓝 0) := by
  have m (n : ℕ) : Measurable (cut b n) := hb.min measurable_const
  have u : Monotone (cut b) := fun _ _ h x => min_le_min le_rfl (by exact_mod_cast h)
  have e (x : X) : (⨆ n, cut b n x) = b x := by
    have t := (tendsto_const_nhds (x := b x)).min ENNReal.tendsto_nat_nhds_top
    rw [min_eq_left le_top] at t
    exact tendsto_nhds_unique (tendsto_atTop_iSup (f := fun n => cut b n x) fun _ _ h => u h x) t
  have lim : Tendsto (fun n => ∫⁻ x, cut b n x ∂μ) atTop (𝓝 (∫⁻ x, b x ∂μ)) := by
    have l := tendsto_atTop_iSup (f := fun n => ∫⁻ x, cut b n x ∂μ)
      (fun _ _ h => lintegral_mono (u h))
    rwa [← lintegral_iSup m u,funext e] at l
  have l := (ENNReal.tendsto_sub (Or.inl fin)).comp (tendsto_const_nhds.prodMk_nhds lim)
  rw [tsub_self] at l
  refine l.congr (fun n => ?_)
  change (∫⁻ x, b x ∂μ) - (∫⁻ x, cut b n x ∂μ) = _
  have h : cut b n ≤ b := fun _ => min_le_left _ _
  rw [← lintegral_sub (m n) (ne_top_of_le_ne_top fin (lintegral_mono h))
    (Eventually.of_forall h)]
  apply lintegral_congr
  intro x
  unfold cut
  rcases le_total (b x) (n : ℝ≥0∞) with k | k
  · rw [min_eq_left k,tsub_self,tsub_eq_zero_of_le k]
  · rw [min_eq_right k]

omit [MeasurableSpace X] in
theorem cut_le (v : Measure S) (b : X → ℝ≥0∞) (p : S → X) (n : ℕ) :
    v.withDensity (cut b n ∘ p) ≤ (n : ℝ≥0∞) • v := by
  rw [← withDensity_const]
  exact withDensity_mono (Eventually.of_forall fun _ => min_le_right _ _)

omit [MeasurableSpace X] in
theorem cut_finite (v : Measure S) [IsFiniteMeasure v] (b : X → ℝ≥0∞) (p : S → X) (n : ℕ) :
    IsFiniteMeasure (v.withDensity (cut b n ∘ p)) := by
  constructor
  apply (cut_le v b p n univ).trans_lt
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _)

theorem sub_bound [IsFiniteMeasure v] [IsFiniteMeasure w] (hp : Measurable p) (m : v.map p = μ)
    (hb : Measurable b) (fin : (∫⁻ x, b x ∂μ) ≠ ∞) (n : ℕ) :
    (v.withDensity (b ∘ p) - w.withDensity (b ∘ p)) univ ≤
      tail μ b n + n * (v-w) univ := by
  let r := v.withDensity (b ∘ p)
  let s := v.withDensity (cut b n ∘ p)
  let t := w.withDensity (b ∘ p)
  have l : s ≤ r := withDensity_mono (Eventually.of_forall fun _ => min_le_left _ _)
  let := cut_finite v b p n
  have h : s ≤ (n : ℝ≥0∞) • (v-w) + t := by
    have h' : v ≤ (v-w) + w := Measure.sub_le_iff_le_add.mp le_rfl
    apply (source_mono h' (cut b n ∘ p)).trans
    rw [withDensity_add_measure]
    exact add_le_add (cut_le _ b p n)
      (withDensity_mono (Eventually.of_forall fun _ => min_le_left _ _))
  have u : r - t ≤ (r - s) + (n : ℝ≥0∞) • (v-w) := by
    apply Measure.sub_le_of_le_add
    rw [add_assoc]
    exact (Measure.sub_add_cancel_of_le l).symm.le.trans (add_le_add le_rfl h)
  apply (u univ).trans
  rw [Measure.add_apply,Measure.smul_apply,smul_eq_mul,
      show (r-s) univ = tail μ b n from truncate hp m hb fin n]

end Lipecki2015
