module
public import SKOriginalGridSignedMGF
public import SKActualRingNonnegative
public import SKCanonicalActualPressureLower

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK.ProjectedOverlap

variable {Γ β : ℝ}

theorem actual_markup_grid_cov_nonnegative (hg : 0<Γ) (hb : 0<β) (K : Kern)
    (hK : ∀ᵐ u ∂clock2,0≤K u) (k : ℕ) (ij : Fin (k+1)×Fin (k+1)) :
    0≤r102GridCov Γ β K k ij := by
  obtain ⟨u,l,hs⟩ := r102_sorted_grid_nonempty k
  have hu : u∈r102GridPinSet k := r102_sort_grid_mem k (by rw [hs];exact List.mem_cons_self)
  have hl : ∀ b∈l,b∈r102GridPinSet k :=
    fun b hm=>r102_sort_grid_mem k (by rw [hs];exact List.mem_cons_of_mem u hm)
  have ho : (u::l).Pairwise (·<·) := by rw [← hs];exact r102_sorted_grid_strict k
  have he := r102_backbone_duration_pos hb k hu hu hl ho
  unfold r102GridCov
  rw [r102_actual_ising_zero_bias hg hb K k hs
    (r102_pin_in_own_cell k ij.1) (r102_pin_in_own_cell k ij.2)]
  exact r102_finite_G_nonnegative hg hK _ he ij.1 ij.2

theorem actual_corrected_strict_mark_from_same_bias (hg : 0<Γ) (hb : 0<β) (K : Kern)
    (hK : ∀ᵐ u ∂clock2,0≤K u) (hcmp : R102GridSameBiasBound Γ β K)
    {d : ℝ} (hd : 0≤d) (hs : β*d<1)
    (hr : ∀ᵐ x ∂clock,(∫ y,r102RingCov Γ β K (x,y) ∂clock)≤d)
    (hc : ∀ᵐ y ∂clock,(∫ x,r102RingCov Γ β K (x,y) ∂clock)≤d) :
    physicalF Γ β K=ringFree Γ β K := by
  apply r102_corrected_eq_ring_from_finite_MGF hg.le hb K hd hs _ hr hc
    (actual_markup_grid_cov_nonnegative hg hb K hK)
    (actual_grid_rail_MGF_of_same_bias hg hb K hK hcmp)
  filter_upwards [ae_clock] with z hz
  exact ActualTerminal.actual_ring_cov_nonnegative hg hb K hK hz.1 hz.2

/-- Actual thermodynamic pressure lower at the canonical strict mark.
    No pressure optimizer, selected field law or change of Hamiltonian
    is used. The remaining same-interaction finite premise is isolated. -/
theorem actual_amp_one_canonical_lower_from_same_bias (hg : 0<Γ) (hb : 0<β) (C : Kern)
    (hC : ∀ᵐ u ∂clock2,0≤ringField β 1 C u)
    (hcmp : R102GridSameBiasBound Γ β (ringField β 1 C))
    {d : ℝ} (hd : 0≤d) (hs : β*d<1)
    (hr : ∀ᵐ x ∂clock,(∫ y,r102RingCov Γ β (ringField β 1 C) (x,y) ∂clock)≤d)
    (hc : ∀ᵐ y ∂clock,(∫ x,r102RingCov Γ β (ringField β 1 C) (x,y) ∂clock)≤d) :
    ringFree Γ β (ringField β 1 C)-circleScale β 1*‖C‖^2 ≤ ampLimit Γ β 1 :=
  actual_amp_one_lower_of_ring_touch hg.le hb C
    (actual_corrected_strict_mark_from_same_bias hg hb _ hC hcmp hd hs hr hc).ge

end SK.ProjectedOverlap
end
end
#print axioms SK.ProjectedOverlap.actual_markup_grid_cov_nonnegative
#print axioms SK.ProjectedOverlap.actual_corrected_strict_mark_from_same_bias
#print axioms SK.ProjectedOverlap.actual_amp_one_canonical_lower_from_same_bias
