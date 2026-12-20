module
public import SKColdOriginalOpenMeshMajorant

@[expose] public section
noncomputable section
open MeasureTheory Passive Transfer Marked Set
open scoped ENNReal Classical
namespace SKCold.Current
open Winding

/-- The actual original finite free-window covariance is bounded by the
ordinary-time source renewal H_h on every sufficiently fine mesh, uniformly
over the finite window and both marked sites. The strict physical mass
condition is the source ∫K<Γ, not an extra discrete smallness assumption. -/
theorem original_open_mesh_majorant_all_fine {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) {K : ℝ → ℝ}
    (hI : Integrable K) (he : Function.Even K) (hn : ∀ t,0≤K t)
    (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ) :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ (h : ℝ), 0<h → h≤h₀ →
      ∀ (n : ℕ) (a b : Fin (n+1)),
        ENNReal.ofReal (originalMeshPair Γ h K (fun i => h*(i.val:ℝ)) a b) ≤
          physicalRenewal Γ K h ((b.val:ℤ)-(a.val:ℤ)) / ENNReal.ofReal h := by
  obtain ⟨h₀,h₀p,_,A,ρ,hA,hρ,hM⟩ := physical_strict_mesh_margin hΓ hI he hn hm hs
  refine ⟨h₀,h₀p,?_⟩
  intro h hh hh₀ n a b
  let F := physicalFree Γ h
  let P := latticeConv (physicalBath K h) F
  obtain ⟨hF,hP⟩ := hM h hh hh₀
  have hF₀ : mass F≠∞ := ne_top_of_le_ne_top hA hF
  have hp : mass P<1 := hP.trans_lt hρ
  have hl := original_open_mesh_majorant prior hΓ hh hI he hn hm hp n a b
  let z : ℤ := (b.val:ℤ)-(a.val:ℤ)
  let H := physicalRenewal Γ K h z
  have hHB : H ≤ mass F*(1-mass P)⁻¹ := by
    have ht : seriesRenewal F P 1 z=H := by simp [H,seriesRenewal,physicalRenewal,renewalKernel,F,P]
    rw [←ht]
    exact seriesRenewal_le_mass le_rfl z
  have hH₀ : H≠∞ := ne_top_of_le_ne_top (seriesRenewal_bound_ne_top hF₀ hp) hHB
  have hr : originalMeshPair Γ h K (fun i => h*(i.val:ℝ)) a b≤H.toReal/h := by
    apply (le_div_iff₀ hh).mpr
    rw [mul_comm]
    exact hl
  refine (ENNReal.ofReal_le_ofReal hr).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos hh,ENNReal.ofReal_toReal hH₀]

end SKCold.Current
end
#print axioms SKCold.Current.original_open_mesh_majorant_all_fine
