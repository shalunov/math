module

public import SKR102GenericComplementTruncation

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Micro WardSpectral
open scoped Topology RealInnerProductSpace
namespace SK
open SKPressureContact

/-- Finite Hamiltonian/tape implementations may give vanishing rather than
 exactly zero excess at finite cutoff. At each fixed (n,ε), an explicit
 error tending to zero suffices. The cutoff and error are allowed to
 depend on n, the probe strength and ε; only the displayed order is used. -/
theorem r102_generic_original_two_slab_of_finite_residuals
    {Γ β α : ℝ} (hg : 0≤Γ) (hb : 0<β) {K : Kern}
    (f : R102DensePresentGenericFamily (Γ:=Γ) hb K α) (i : ℕ) (b : ℝ)
    (fin : ∀ᶠ ε : ℝ in 𝓝 0,∀ᶠ n : ℕ in atTop,∃ E:ℕ→ℝ,Tendsto E atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop,
      r102GenericTwoSlabExcess n Γ hb (f.strength i) (f.freq i) b ε (f.finiteOther i N)≤E N) :
    R102OriginalTwoSlabPressureBound Γ β hb (f.other i) (f.strength i) (f.freq i) b := by
  filter_upwards [fin] with ε hε
  filter_upwards [hε,eventually_gt_atTop 0] with n hN hn
  obtain ⟨E,hE,bound⟩ := hN
  have c := r102_generic_two_slab_excess_continuous hg hb hn (f.strength i) (f.freq i) b ε
  exact sub_nonpos.mp (le_of_tendsto_of_tendsto
    (c.continuousAt.tendsto.comp (r102_generic_finite_other_tendsto f i)) hE bound)

#print axioms r102_generic_original_two_slab_of_finite_residuals
end SK
