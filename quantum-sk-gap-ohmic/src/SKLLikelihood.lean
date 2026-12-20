module
public import SKLBorel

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
variable {L : Kernel ℝ (History 1)}
variable {μ ν : Measure ℝ} {F : Filter ℕ} {w : ℕ → ℝ} {P : ℕ → Measure ℝ}

theorem continuation_laplace (hg : 0 < Γ) (hb : 0 < β) (D : Kern) (s : ℝ)
    (α : Measure ↥Band) [IsProbabilityMeasure α] (z : ↥Band)
    (hz : AdmissibleTop hb D α z) (hs : 0 ≤ s) (gap : s < z.val)
    (hL : cloneOriginalContinuationCertificate hg.le hb ((β^2/2) • D) α s L) (u : ℝ) :
    let v := β^2*(z.val-s)
    let Z := cloneThermalMeanPartition Γ β D s u
    let P := lPanel hg hb D α s z.val u
    ∃ (U : Ultrafilter ℕ) (ν : Measure ℝ) (C : ℝ), (U : Filter ℕ) ≤ atTop ∧
      0 < C ∧ ν ≤ lBase v u C ∧ IsFiniteMeasure ν ∧
      LapTest P ν (lBase v u C) U ∧ AnalyticOnNhd ℂ (complexMGF id ν) univ ∧
      TendstoLocallyUniformly (fun k => complexMGF id (P k)) (complexMGF id ν) U ∧
      TendstoLocallyUniformly (fun k => lRatio Z u (β^2*(level k (clockIndex k z.val)-s)) (P k))
        (lRatio Z u v ν) U ∧
      AnalyticOnNhd ℝ (lRatio Z u v ν) univ ∧
      (Tendsto (lRatio Z u v ν) atTop (𝓝 0) ∧ Tendsto (lRatio Z u v ν) atBot (𝓝 0)) ∧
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
  have pU := p.filter_mono j
  refine ⟨U,ν,C,j,hc,n,isFiniteMeasure_of_le _ n,t,l_entire n,l_local pU n t,
    l_ratio_local pU n t Z ((l_floor β s hq).mono_left j),l_ratio_analytic n Z u v,?_,?_⟩
  · exact l_both hc hd hv (hw.mono_left j) (hp.filter_mono j) t
      (clone_thermal_mean_partition_pos hg.le hb D s u)
  · exact l_same_law (hg:=hg) j h hq gap ha hL pU n t

theorem continuation_likelihood (hg : 0 < Γ) (hb : 0 < β) (D : Kern) (s : ℝ)
    (α : Measure ↥Band) [IsProbabilityMeasure α] (z : ↥Band)
    (hz : AdmissibleTop hb D α z) (hs : 0 ≤ s) (gap : s < z.val)
    (L : Kernel ℝ (History 1)) [IsMarkovKernel L]
    (hL : cloneOriginalContinuationCertificate hg.le hb ((β^2/2) • D) α s L)
    (u : ℝ) : vanishingLikelihood ((L u).map (timeMean β 0)) (meanThermal Γ hb D s u) := by
  obtain ⟨_,ν,_,_,_,_,_,_,_,_,_,a,⟨p,b⟩,e⟩ := continuation_laplace hg hb D s α z hz hs gap hL u
  exact ⟨_,a,p,b,e⟩

theorem continuation_separation (hg : 0 < Γ) (hb : 0 < β) (D : Kern) (s : ℝ)
    (α : Measure ↥Band) [IsProbabilityMeasure α] (z : ↥Band)
    (hz : AdmissibleTop hb D α z) (hs : 0 ≤ s) (gap : s < z.val)
    (L : Kernel ℝ (History 1)) [IsMarkovKernel L]
    (hL : cloneOriginalContinuationCertificate hg.le hb ((β^2/2) • D) α s L)
    (u y : ℝ) : (thermalTilt Γ hb D s y).map (timeMean β 0) ≠ (L u).map (timeMean β 0) := by
  intro h
  have a := continuation_likelihood hg hb D s α z hz hs gap L hL u
  rw [← h] at a
  exact thermal_no_two_tails hg hb D s u y a

theorem continuation_top_le (hg : 0 < Γ) (hb : 0 < β)
    (hz : AdmissibleTop hb D α z) (hs : 0 ≤ s) (hit : continuationHit hg.le hb D s α) :
    z.val ≤ s := by
  by_contra! gap
  obtain ⟨f,L,_,i,hL,a⟩ := continuation_obstruction hg hb hit
  obtain ⟨u,hu⟩ := a.exists
  exact hu (continuation_likelihood hg hb D s α z hz hs gap L hL u)

-- REPORTS
end SK
end
end
#check SK.continuation_laplace
#print axioms SK.continuation_laplace
#check SK.continuation_likelihood
#print axioms SK.continuation_likelihood
#check SK.continuation_separation
#print axioms SK.continuation_separation
#check SK.continuation_top_le
#print axioms SK.continuation_top_le
