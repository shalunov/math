module
public import SKCanonicalMGFPressureJoin
public import SKCurrentGhostMixture

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK.ProjectedOverlap
open SK.RandomCurrent

variable {Γ β : ℝ}

/-- Same-interaction domination on every original finite pin grid,
    with arbitrary nonnegative fields, not just a constant bias. -/
theorem actual_grid_same_bias_of_ferromagnetic (hg : 0<Γ) (hb : 0<β) (K : Kern)
    (hK : ∀ᵐ u ∂clock2,0≤K u) : R102GridSameBiasBound Γ β K := by
  intro k u l hs
  let : DecidableEq (Fin (k+1)) := instDecidableEqFin (k+1)
  let E := r102BackboneEdges β k u u l
  have hu : u∈r102GridPinSet k := r102_sort_grid_mem k (by rw [hs];exact List.mem_cons_self)
  have hl : ∀ b∈l,b∈r102GridPinSet k :=
    fun b hm=>r102_sort_grid_mem k (by rw [hs];exact List.mem_cons_of_mem u hm)
  have ho : (u::l).Pairwise (·<·) := by rw [← hs];exact r102_sorted_grid_strict k
  have he := r102_backbone_duration_pos hb k hu hu hl ho
  let a := r102IsingLeft E
  let b := r102IsingRight E
  let J := r102IsingCoupling Γ K E
  have hJ : ∀ e,0≤J e := r102_actual_ising_coupling_nonneg hg hK E he
  dsimp only
  intro h hh x y
  change biasedConnected a b J h x y≤r102FiniteG Γ K E x y
  have eq : r102FiniteG Γ K E x y=currentMoment a b J (pairSource x y) := by
    unfold r102FiniteG
    change weightedBiasAvg a b J (0:Fin (k+1)→ℝ)
      (fun σ=>RandomCurrent.sign (σ x)*RandomCurrent.sign (σ y)) = _
    rw [biased_bond_eq_ghost_current a b hJ (h:=0) (fun _=>le_rfl),zero_ghost_current_bond a b hJ]
  rw [eq]
  exact actual_biased_cov_dominated a b hJ hh x y

/-- Actual corrected pressure equals the one-site ring at every
    ferromagnetic mark with strictly subcritical actual susceptibility.
    No selected optimizer, scalar cascade, or prior canonical equality
    enters. Both row bounds refer to the literal original one-site covariance. -/
theorem actual_corrected_strict_ferromagnetic (hg : 0<Γ) (hb : 0<β) (K : Kern)
    (hK : ∀ᵐ u ∂clock2,0≤K u)
    {d : ℝ} (hd : 0≤d) (hs : β*d<1)
    (hr : ∀ᵐ x ∂clock,(∫ y,r102RingCov Γ β K (x,y) ∂clock)≤d)
    (hc : ∀ᵐ y ∂clock,(∫ x,r102RingCov Γ β K (x,y) ∂clock)≤d) :
    physicalF Γ β K=ringFree Γ β K :=
  actual_corrected_strict_mark_from_same_bias hg hb K hK (actual_grid_same_bias_of_ferromagnetic hg hb K hK)
    hd hs hr hc

theorem actual_amp_one_strict_ferromagnetic_lower (hg : 0<Γ) (hb : 0<β) (C : Kern)
    (hC : ∀ᵐ u ∂clock2,0≤ringField β 1 C u)
    {d : ℝ} (hd : 0≤d) (hs : β*d<1)
    (hr : ∀ᵐ x ∂clock,(∫ y,r102RingCov Γ β (ringField β 1 C) (x,y) ∂clock)≤d)
    (hc : ∀ᵐ y ∂clock,(∫ x,r102RingCov Γ β (ringField β 1 C) (x,y) ∂clock)≤d) :
    ringFree Γ β (ringField β 1 C)-circleScale β 1*‖C‖^2 ≤ ampLimit Γ β 1 :=
  actual_amp_one_lower_of_ring_touch hg.le hb C
    (actual_corrected_strict_ferromagnetic hg hb _ hC hd hs hr hc).ge

end SK.ProjectedOverlap
end
end
#print axioms SK.ProjectedOverlap.actual_grid_same_bias_of_ferromagnetic
#print axioms SK.ProjectedOverlap.actual_corrected_strict_ferromagnetic
#print axioms SK.ProjectedOverlap.actual_amp_one_strict_ferromagnetic_lower
