module
public import IUPrintedEntropyL1MidpointGapStock
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp

@[expose] public section
namespace InvariantsUniversality.PrintedMeasurableSetEntropy
open scoped ENNReal NNReal Topology Classical
open MeasureTheory Set Filter
noncomputable section

section CompleteMidpoint
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A uniform quadratic gap gives a strong minimizing sequence. This is
used for the closed L¹ hull, not for a finite-dimensional replacement. -/
theorem exists_denseLimit_minimizer_of_midpointGap
    {C : Set E} (hC : IsClosed C) (hConv : Convex ℝ C) (hne : C.Nonempty)
    {F : E→ℝ} (hF : ContinuousOn F C) (hb : BddBelow (F '' C)) {K : ℝ} (hK : 0<K)
    (hGap : ∀ a ∈ C, ∀ b ∈ C,
      K*(dist a b)^2 ≤ F a+F b-2*F ((1/2:ℝ) • a+(1/2:ℝ) • b)) :
    ∃ a∈C, F a = sInf (F '' C) := by
  let m := sInf (F '' C)
  let e : ℕ→ℝ := fun n => 1/((n:ℝ)+1)
  have he0 (n : ℕ) : 0<e n := by dsimp [e]; positivity
  have heT : Tendsto e atTop (𝓝 0) := by
    simpa only [e,Nat.cast_add_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have hmin (x : E) (hx : x∈C) : m ≤ F x := csInf_le hb ⟨x,hx,rfl⟩
  have hApprox (n : ℕ) : ∃ x∈C, F x < m+e n := by
    obtain ⟨v,⟨x,hx,rfl⟩,hv⟩ := exists_lt_of_csInf_lt (hne.image F)
      (show m < m+e n by linarith [he0 n])
    exact ⟨x,hx,hv⟩
  choose x hx hm using hApprox
  have hCau : CauchySeq x := by
    apply Metric.cauchySeq_iff.mpr
    intro δ hδ
    have hp : 0 < K*δ^2/3 := by positivity
    obtain ⟨N,hN⟩ := eventually_atTop.mp (heT.eventually (gt_mem_nhds hp))
    refine ⟨N,?_⟩
    intro i hi j hj
    have hmid : (1/2:ℝ) • x i+(1/2:ℝ) • x j ∈ C :=
      hConv (hx i) (hx j) (by norm_num) (by norm_num) (by norm_num)
    have hSm := hmin _ hmid
    have hG := hGap _ (hx i) _ (hx j)
    by_contra! hD
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hD 2) hK.le
    linarith [hN i hi,hN j hj,hm i,hm j]
  obtain ⟨a,hT⟩ := cauchySeq_tendsto_of_complete hCau
  have ha : a∈C := hC.mem_of_tendsto hT (Eventually.of_forall hx)
  have hTC : Tendsto x atTop (𝓝[C] a) :=
    tendsto_inf.mpr ⟨hT,tendsto_principal.mpr (Eventually.of_forall hx)⟩
  have hFA : Tendsto (fun n => F (x n)) atTop (𝓝 (F a)) := (hF a ha).tendsto.comp hTC
  have hFM : Tendsto (fun n => F (x n)) atTop (𝓝 m) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using heT.const_add m) (fun n => hmin _ (hx n)) (fun n => (hm n).le)
  exact ⟨a,ha,tendsto_nhds_unique hFA hFM⟩

end CompleteMidpoint

variable {X : Type*} [MeasurableSpace X] (π : Measure X) [IsProbabilityMeasure π]

theorem regularizedLogIntegral_continuousOn_unit {ε : ℝ} (hε : 0<ε) :
    ContinuousOn (regularizedLogIntegral π ε) (entropyUnitInterval π) := by
  let K : NNReal := ⟨ε⁻¹,inv_nonneg.mpr hε.le⟩
  have hl : LipschitzOnWith K (regularizedLogIntegral π ε) (entropyUnitInterval π) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    change |regularizedLogIntegral π ε a-regularizedLogIntegral π ε b| ≤ ε⁻¹*dist a b
    rw [mul_comm,←div_eq_mul_inv]
    exact regularizedLogIntegral_diff_bound π hε ha hb
  exact hl.continuousOn

theorem regularizedLogIntegral_min_on_hull {ε : ℝ} (hε : 0<ε) (he : ε≤1)
    {I : Set {s : Set X // MeasurableSet s}} (hI : I.Nonempty) :
    ∃ a∈entropyClosedHull π I,
      regularizedLogIntegral π ε a = sInf ((regularizedLogIntegral π ε) '' entropyClosedHull π I) := by
  have hB : BddBelow ((regularizedLogIntegral π ε) '' entropyClosedHull π I) := by
    refine ⟨0,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    exact regularizedLogIntegral_nonneg_in_hull π hε ha
  have hF := (regularizedLogIntegral_continuousOn_unit π hε).mono (entropyClosedHull_subset_unit π I)
  refine exists_denseLimit_minimizer_of_midpointGap (entropyClosedHull_closed π I)
    (entropyClosedHull_convex π I) (entropyClosedHull_nonempty π hI) hF hB (by norm_num : 0<(1/16:ℝ)) ?_
  intro a ha b hb
  simpa only [entropyMidpoint,div_eq_mul_inv,mul_comm,one_mul] using
    regularizedLogIntegral_midpointGap π hε he (entropyClosedHull_subset_unit π I ha)
      (entropyClosedHull_subset_unit π I hb)

end
end InvariantsUniversality.PrintedMeasurableSetEntropy

#print axioms InvariantsUniversality.PrintedMeasurableSetEntropy.regularizedLogIntegral_min_on_hull
