module
public import SKColdContinuumWindingComposition

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold
open Winding Current

theorem actual_winding_mark_limit (g : Grid) (r : ℕ→ℕ) (z : ℕ→ℤ)
    {β t : ℝ} (hsc : ∀ m, β=g.step m*r m)
    (hz : Tendsto (fun m=>g.step m*(z m:ℝ)) atTop (𝓝 t)) (k : ℤ) :
    Tendsto (fun m=>g.step m*(windingSequence r z k m:ℝ))
      atTop (𝓝 (t+(k:ℝ)*β)) := by
  apply (hz.add_const ((k:ℝ)*β)).congr
  intro m
  unfold windingSequence
  push_cast
  rw [hsc m]
  ring

/-- Original R102 fixed-circle cover after identifying the actual cyclic
    mesh and its exact comparison with the finite free-window cuts.
    The renewal majorant at a finite cut suffices, with no separate
    assumption on a free-volume limit. The open input names expose
    precisely which original finite comparisons are still necessary. -/
theorem actual_continuum_cover_from_open_comparisons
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
    (cutMajor : ∀ᶠ m in atTop, ∀ (k : ℤ) (n : ℕ),
      fixedWindingLineCut g r hr Γ K (windingSequence r z k) m n ≤
        physicalRenewal Γ K (g.step m) (windingSequence r z k m)/ENNReal.ofReal (g.step m))
    (crop : ∀ (k : ℤ) (T : ℕ), ∀ᶠ m in atTop, ∃ n,
      ENNReal.ofReal (freeMeshPair g m T Γ K 0 (t+(k:ℝ)*β)) ≤
        fixedWindingLineCut g r hr Γ K (windingSequence r z k) m n)
    (exterior : ∀ (k : ℤ) (T : ℕ), ∀ᶠ m in atTop, ∀ n,
      fixedWindingLineCut g r hr Γ K (windingSequence r z k) m n ≤
        ENNReal.ofReal (freeMeshPair g m T Γ K 0 (t+(k:ℝ)*β))+
          windingExteriorError g Γ K (windingSequence r z k) T m) :
    L≤∑' k : ℤ,freeWindowSup μ K (t+(k:ℝ)*β) := by
  apply actual_continuum_cover_of_winding_limits g r hr hΓ hβ hI he hn hm hs z t hsc hcent hcyc
  · exact cutMajor.mono fun m h k=>iSup_le (h k)
  · intro k
    exact fixedWinding_to_actual_freeLine hΓ prior g r hr hC hI he hn hm hs
      (actual_winding_mark_limit g r z hsc hz k) (crop k) (exterior k)

end SKCold
end

#print axioms SKCold.actual_winding_mark_limit
#print axioms SKCold.actual_continuum_cover_from_open_comparisons
