module

public import SKClonePrimalMarkedSampledCap

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral ProbabilityTheory
open scoped ENNReal Topology Classical
namespace SK

set_option maxHeartbeats 1200000

/-- At the fixed unique original generic phase the marked sample itself
has exactly the target D. This gives the same-X cap without a repeated
sequence of physical grid points; it does not weaken the cap or transfer
a top from an auxiliary array. -/
theorem r102_original_fixed_unique_marked_cap_of_thermal
    {Γ β : ℝ} (hg : 0<Γ) (hb : 0<β) {K Y : Kern} (hK : positiveClock K)
    (hRP : R102MarkedFiniteHalfReflection Γ β 0 K)
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (i : ∀ k,Fin (N k))
    {ρ : ProbabilityMeasure CloneRetained}
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg.le hb 0 K (i k)) atTop (𝓝 ρ))
    (uniq : ∀ Z∈optimizerSet β (physicalF Γ β) K,Z=Y)
    (H : ℝ→ℝ)
    (hClock : ∀ᵐ x ∂ρ.toMeasure,R102MarkedRetainedClock hb x (fun _=>H))
    (hStatic : RayPhysicalStatic Γ β K) (j : ℕ)
    (hThermal : R102PrimalMarkedThermalWords (Γ:=Γ) hb K ρ j) :
    ∃ (α : ProbabilityMeasure ↥Band) (z : ↥Band),
      AdmissibleTop hb Y α.toMeasure z ∧
      continuumPrice Γ β (shiftedMark (β^2/4) K Y) α.toMeasure =
        physicalF Γ β (shiftedMark (β^2/4) K Y) ∧ z.val≤H (β/2) := by
  have h : ∀ᵐ x ∂ρ.toMeasure, ∃ (α : ProbabilityMeasure ↥Band) (z : ↥Band),
      AdmissibleTop hb Y α.toMeasure z ∧
      continuumPrice Γ β (shiftedMark (β^2/4) K Y) α.toMeasure =
        physicalF Γ β (shiftedMark (β^2/4) K Y) ∧ z.val≤H (β/2) := by
    filter_upwards [hThermal,clone_primal_marked_on_fiber hρ,r102_retained_marked_norm hg.le hb N i hρ,
      clone_primal_marked_group_geometry hRP hN hρ (fun _ _=>H) hClock,
      r102_original_retained_marked_sampled_price hg.le hb K N hN i hρ hStatic] with x hT hF hNorm hGeom hPrice
    obtain ⟨τ,r,hr⟩ := hT
    obtain ⟨hs,hm,hResidual,_,_⟩ := hGeom j
    obtain ⟨hOpt,α,z,hα,hX,_⟩ := hPrice j
    let s := cloneActualDualRadius hb x j
    let T := max s z.val
    have hR : positiveClock (x.1 (j,j)-T • probeMark hb 0) := by
      unfold T
      rcases le_total s z.val with e|e
      · rw [max_eq_right e]; exact hα.2.2
      · rw [max_eq_left e]; exact hResidual
    have hT0 : T∈Icc (0:ℝ) 1 :=
      ⟨hs.1.trans (le_max_left _ _),(clone_static_terminal_norm_floor hb _ hR).trans (hNorm (j,j))⟩
    have hz : z.val≤s := clone_primal_marked_top_of_restored_thermal hg hb hK hN hρ hF j
      hα hs hT0 (le_max_left _ _) (le_max_right _ _) hR hOpt hX τ r hr
    have dy : x.1 (j,j)=Y := uniq _ hOpt
    change AdmissibleTop hb (x.1 (j,j)) α.toMeasure z at hα
    change continuumPrice Γ β (shiftedMark (β^2/4) K (x.1 (j,j))) α.toMeasure =
      physicalF Γ β (shiftedMark (β^2/4) K (x.1 (j,j))) at hX
    exact ⟨α,z,dy ▸ hα,dy ▸ hX,hz.trans hm⟩
  obtain ⟨_,w⟩ := h.exists
  exact w

end SK
end
#print axioms SK.r102_original_fixed_unique_marked_cap_of_thermal
