module
public import SKColdPhysicalCutMajorant

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold

/-- The actual fixed-circle inequality with the entire physical
    renewal majorant connected to the literal covering interval.
    Only the two fixed-window comparison gates and the cyclic limit
    remain as original-model inputs. -/
theorem actual_continuum_cover_from_crop_and_exterior
    {μ : Measure PathP} [IsProbabilityMeasure μ]
    (g : Grid) (r : ℕ→ℕ) (hr : ∀ m,0<r m)
    {Γ β : ℝ} (hΓ : 0<Γ) (hβ : 0<β) (prior : RateP Γ μ)
    {K : ℝ→ℝ} (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hn : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ)
    (z : ℕ→ℤ) (t : ℝ) (hsc : ∀ m,β=g.step m*r m)
    (hz : Tendsto (fun m=>g.step m*(z m:ℝ)) atTop (𝓝 t))
    (hcent : ∀ᶠ m in atTop, |(z m:ℝ)|≤(r m:ℝ)/2)
    {L : ℝ≥0∞}
    (hcyc : Tendsto (windingCircleMesh g r hr Γ K z) atTop (𝓝 L))
    (crop : ∀ (k : ℤ) (T : ℕ), ∀ᶠ m in atTop, ∃ n,
      ENNReal.ofReal (freeMeshPair g m T Γ K 0 (t+(k:ℝ)*β)) ≤
        fixedWindingLineCut g r hr Γ K (windingSequence r z k) m n)
    (exterior : ∀ (k : ℤ) (T : ℕ), ∀ᶠ m in atTop, ∀ n,
      fixedWindingLineCut g r hr Γ K (windingSequence r z k) m n ≤
        ENNReal.ofReal (freeMeshPair g m T Γ K 0 (t+(k:ℝ)*β))+
          windingExteriorError g Γ K (windingSequence r z k) T m) :
    L≤∑' k : ℤ,freeWindowSup μ K (t+(k:ℝ)*β) :=
  actual_continuum_cover_from_open_comparisons g r hr hΓ hβ prior hC hI he hn hm hs
    z t hsc hz hcent hcyc (physicalFixedWinding_cut_majorant hΓ prior g r hr hI he hn hm hs z)
    crop exterior

end SKCold
end

#print axioms SKCold.actual_continuum_cover_from_crop_and_exterior
