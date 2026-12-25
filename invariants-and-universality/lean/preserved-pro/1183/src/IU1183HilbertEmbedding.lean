module
public import IU1183HilbertScales
public import IU1183ProductProperties
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Sequences
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal ENNReal lp Classical RealInnerProductSpace
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
set_option maxHeartbeats 1000000
universe u
variable {Y : Type u} [MetricSpace Y]

/-- Summing the scale maps with geometric coefficients produces a continuous
map with uniformly continuous inverse on its image. Completeness closes the image. -/
theorem hilbert_closed_embedding [CompleteSpace Y] {D : Set Y} (hd : Dense D) :
    ∃ e : Y → ℓ²(ℕ × D, ℝ), IsClosedEmbedding e := by
  obtain ⟨v,hv,hunit,horth⟩ := hilbert_scales hd
  let c (k : ℕ) := (1/2:ℝ)^k
  have hc (k) : 0 < c k := by unfold c; positivity
  have hs : Summable c := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let F (k : ℕ) (x : Y) := c k • v k x
  have hF (k) : Continuous (F k) := (continuous_const (y := c k)).smul (hv k)
  have hbound (k) (x : Y) : ‖F k x‖ ≤ c k := by
    unfold F
    rw [norm_smul,hunit,mul_one,Real.norm_eq_abs,abs_of_pos (hc k)]
  have hsum (x : Y) : Summable (fun k => F k x) :=
    Summable.of_norm_bounded hs (fun k => hbound k x)
  let e (x : Y) := ∑' k, F k x
  have he : Continuous e := continuous_tsum hF hs hbound
  have hinner (k : ℕ) (x y : Y) : ⟪v k x,e y⟫ = c k * ⟪v k x,v k y⟫ := by
    change (innerSL ℝ (v k x)) (∑' n, F n y) = _
    rw [ContinuousLinearMap.map_tsum _ (hsum y),tsum_eq_single k]
    · rw [innerSL_apply_apply]
      exact real_inner_smul_right _ _ _
    · intro n hn
      rw [innerSL_apply_apply]
      unfold F
      rw [real_inner_smul_right,horth k n x y (Or.inl hn.symm),mul_zero]
  have near (k : ℕ) (x y : Y) (hxy : dist (e x) (e y) < c k) :
      dist x y < 1 / ((k:ℝ)+1) := by
    by_contra! h
    have hle := abs_real_inner_le_norm (v k x) (e x - e y)
    rw [inner_sub_right,hinner,hinner,real_inner_self_eq_norm_sq,
      horth k k x y (Or.inr h),hunit,one_pow,mul_one,mul_zero,sub_zero,
      abs_of_pos (hc k),one_mul,← dist_eq_norm] at hle
    exact hxy.not_ge hle
  refine ⟨e,IsClosedEmbedding.of_continuous_injective_isClosedMap he ?_ ?_⟩
  · intro x y h
    by_contra hxy
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hxy)
    exact (near k x y (by rw [h,dist_self]; exact hc k)).not_ge hk.le
  · intro A hA
    apply IsSeqClosed.isClosed
    intro u z hu hz
    choose x hx ex using hu
    have lim : Tendsto (e ∘ x) atTop (𝓝 z) := (show e ∘ x = u from funext ex).symm ▸ hz
    have hcx : CauchySeq x := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp lim.cauchySeq _ (hc k)
      exact ⟨N,fun m hm n hn => (near k (x m) (x n) (hN m hm n hn)).trans hk⟩
    obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hcx
    exact ⟨p,hA.isSeqClosed hx hp,tendsto_nhds_unique ((he.tendsto p).comp hp) lim⟩

/-- The ambient Hilbert space and the embedded copy have the same infinite
density. The absolute extension property gives an actual continuous retraction. -/
theorem HilbertCriteria.ambient_retract {T : Type u} [TopologicalSpace T]
    (H : HilbertCriteria.{u} T) (h : ℵ₀ ≤ metricDensity T) :
    ∃ I : Type u, Infinite I ∧ #I = metricDensity T ∧ metricDensity ℓ²(I, ℝ) = metricDensity T ∧
      ∃ e : T → ℓ²(I, ℝ), IsClosedEmbedding e ∧
        ∃ r : ℓ²(I, ℝ) → T, Continuous r ∧ LeftInverse r e := by
  let : IsCompletelyMetrizableSpace T := H.2.1
  let := upgradeIsCompletelyMetrizable T
  obtain ⟨D,hd,he⟩ := (metricDensity_isLeast T).1
  obtain ⟨e,hemb⟩ := hilbert_closed_embedding hd
  have hi : #(ℕ × D) = metricDensity T := by
    rw [Cardinal.mk_prod,Cardinal.mk_nat,Cardinal.lift_aleph0,Cardinal.lift_uzero,he,
      mul_comm,Cardinal.mul_aleph0_eq h]
  let : Infinite (ℕ × D) := Cardinal.infinite_iff.mpr (h.trans_eq hi.symm)
  exact ⟨ℕ × D,inferInstance,hi,(l2_density _).trans hi,e,hemb,
    MetricExtensor.retraction H.2.2.2.1 hemb⟩

#print axioms hilbert_closed_embedding
#print axioms HilbertCriteria.ambient_retract
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end
