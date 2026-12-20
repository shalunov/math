module
public import SKColdPhysicalRenewalTightness
public import SKColdWindingPhysicalBlocks

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory Set
open scoped ENNReal Classical
namespace SKCold.Winding

/-- Mesh-uniform winding of the unscaled source renewal profile H_h. Both
terminal rays can start at arbitrary lattice residues: it suffices that
their preceding disjoint beta-blocks start beyond one common physical
radius. At the application, these starts exceed (M-3/2) beta for the
centered representative and the ±M tails. No statement about G_h being
dominated by H_h is included in this analytic theorem. -/
theorem physicalUniform_wind {Γ β : ℝ} (hΓ : 0<Γ) (hβ : 0<β)
    {K : ℝ → ℝ} (hI : Integrable K) (he : Function.Even K) (hn : ∀ t,0≤K t)
    (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ) :
    ∃ h₀ : ℝ, 0<h₀ ∧ ∀ ε : ℝ≥0∞, 0<ε →
      ∃ R : ℝ, 0≤R ∧ ∀ (h : ℝ) (r b c : ℕ), 0<h → h≤h₀ →
        0<r → 0<c → β=h*r → R<h*(b:ℝ) → R<h*(c:ℝ) →
        (∑' k : ℕ, physicalRenewal Γ K h ((b+r*k+(r-1):ℕ):ℤ) / ENNReal.ofReal h) +
        (∑' k : ℕ, physicalRenewal Γ K h (-((c+r*k+(r-1):ℕ):ℤ)) / ENNReal.ofReal h) ≤ ε := by
  obtain ⟨h₁,hh₁,hT⟩ := physicalRenewal_uniform_tight hΓ hI he hn hm hs
  obtain ⟨h₂,hh₂,_,A,ρ,hA,hρ,hM⟩ := physical_strict_mesh_margin hΓ hI he hn hm hs
  refine ⟨min h₁ h₂,lt_min hh₁ hh₂,?_⟩
  intro ε hε
  have hp : 0<ENNReal.ofReal β := ENNReal.ofReal_pos.mpr hβ
  obtain ⟨R,hR,hT'⟩ := hT (ENNReal.ofReal β*ε) (ENNReal.mul_pos hp.ne' hε.ne')
  refine ⟨R,hR,?_⟩
  intro h r b c hh hh₀ hr hc hscale hbR hcR
  obtain ⟨hF,hP⟩ := hM h hh (hh₀.trans (min_le_right _ _))
  have hF₀ := ne_top_of_le_ne_top hA hF
  have hP₀ := ne_top_of_le_ne_top (hρ.trans (by norm_num : (1:ℝ≥0∞)<∞)).ne hP
  have hBc : Centered (physicalBath K h) := sample_centered hh fun _ ha _ hb hab =>
    ENNReal.ofReal_le_ofReal (hm ha hb hab)
  have hFc : Centered (physicalFree Γ h) := sample_centered hh ((freeProfile_anti hΓ).antitoneOn _)
  have hB₀ : mass (physicalBath K h)≠∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (physicalBath_mass hh hI he hn hm)
  have hPc := centered_conv hBc hFc hB₀ hF₀
  have hC : Centered (physicalRenewal Γ K h) := centered_renewal hFc hPc hF₀ hP₀
  have hW := twoRayTerminalBlocks hh hr hc hscale hbR hcR (physicalRenewal Γ K h) hC
  exact (ENNReal.mul_le_mul_iff_right hp.ne' ENNReal.ofReal_ne_top).mp
    (hW.trans (hT' h hh (hh₀.trans (min_le_left _ _))))

end SKCold.Winding
end
#print axioms SKCold.Winding.physicalUniform_wind
