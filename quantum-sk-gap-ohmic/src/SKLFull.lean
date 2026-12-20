module
public import SKLUnique

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
open ScalarCascade
variable {Γ β s q t u v a b m δ C : ℝ} {D : Kern} {hg : 0 < Γ} {hb : 0 < β}
variable {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
variable {L : Kernel ℝ (History 1)} [IsMarkovKernel L]
variable {μ ν : Measure ℝ} {F : Filter ℕ} {w : ℕ → ℝ} {P : ℕ → Measure ℝ}

theorem continuation_full_laplace (hg : 0 < Γ) (hb : 0 < β) (D : Kern) (s : ℝ)
    (α : Measure ↥Band) [IsProbabilityMeasure α] (z : ↥Band)
    (hz : AdmissibleTop hb D α z) (hs : 0 ≤ s) (gap : s < z.val)
    (hL : cloneOriginalContinuationCertificate hg.le hb ((β^2/2) • D) α s L) (u : ℝ) :
    let v := β^2*(z.val-s)
    let Z := cloneThermalMeanPartition Γ β D s u
    let P := lPanel hg hb D α s z.val u
    ∃ (ν : Measure ℝ) (C : ℝ),
      0 < C ∧ ν ≤ lBase v u C ∧ IsFiniteMeasure ν ∧
      LapTest P ν (lBase v u C) atTop ∧ AnalyticOnNhd ℂ (complexMGF id ν) univ ∧
      TendstoLocallyUniformly (fun k => complexMGF id (P k)) (complexMGF id ν) atTop ∧
      TendstoLocallyUniformly (fun k => lRatio Z u (β^2*(level k (clockIndex k z.val)-s)) (P k))
        (lRatio Z u v ν) atTop ∧
      AnalyticOnNhd ℝ (lRatio Z u v ν) univ ∧
      (Tendsto (lRatio Z u v ν) atTop (𝓝 0) ∧ Tendsto (lRatio Z u v ν) atBot (𝓝 0)) ∧
      (∫ m, lRatio Z u v ν m ∂meanThermal Γ hb D s u) = 1 ∧
      ∀ S : Set ℝ, MeasurableSet S →
        ((L u).map (timeMean β 0)).real S =
          ∫ m in S, lRatio Z u v ν m ∂meanThermal Γ hb D s u := by
  intro v Z P
  have hq : z.val ∈ Icc 0 1 := ⟨hs.trans gap.le,z.property.2⟩
  have h : s ∈ Icc 0 1 := ⟨hs,gap.le.trans hq.2⟩
  have ha : ∀ᵐ y : ↥Band ∂α, y.val ≤ z.val :=
    (show ∀ᵐ y ∂α, y ∈ α.support from Measure.support_mem_ae).mono fun y hy => (hz.2.1 y hy).2
  have hv : 0 < v := mul_pos (pow_pos hb _) (sub_pos.mpr gap)
  have hw := clone_original_bridge_grid_variance_limit (β:=β) h hq gap
  obtain ⟨δ,hd,C,hc,hp⟩ := clone_original_cut_weighted_gaussian_envelope hg.le hb D h hz.1 hq gap u
  have p : ∀ᶠ k in atTop, P k ≤ lBase v u C := by
    filter_upwards [hp,l_dom hc hd hv hw u] with k pk dk using pk.trans dk
  have := l_base_finite v u C
  obtain ⟨U,ν,j,n,t⟩ := l_extract p
  have eq := l_same_law (hg:=hg) j h hq gap ha hL (p.filter_mono j) n t
  have lt : LapTest P ν (lBase v u C) atTop := by
    apply l_all_tests p
    intro G iG g μ hm l
    apply l_unique_law hg hb D s u v hm n
    intro S hS
    exact (l_same_law (hg:=hg) g h hq gap ha hL (p.filter_mono g) hm l S hS).symm.trans (eq S hS)
  refine ⟨ν,C,hc,n,isFiniteMeasure_of_le _ n,lt,l_entire n,l_local p n lt,
    l_ratio_local p n lt Z (l_floor β s hq),l_ratio_analytic n Z u v,
    l_both hc hd hv hw hp lt (clone_thermal_mean_partition_pos hg.le hb D s u),?_,eq⟩
  have : IsProbabilityMeasure ((L u).map (timeMean β 0)) :=
    ((Measure.isProbabilityMeasure_map_iff (mean_tame β 0).1.aemeasurable).2 inferInstance)
  simpa only [Measure.restrict_univ,probReal_univ] using (eq univ MeasurableSet.univ).symm

-- REPORTS
end SK
end
end
#check SK.continuation_full_laplace
#print axioms SK.continuation_full_laplace
