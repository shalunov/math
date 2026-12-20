module
public import SKColdPhysicalLineExteriorJoin
public import SKColdWindingPinsAligned

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold
open Winding Current

/-- Only the literal normalized free Markov crop comparison and the
true cyclic mesh limit remain. All exterior retarded bonds have
already been removed with their original quantified two-tail error.
The reference zero pin is precisely zero, not a right-cell surrogate. -/
theorem actual_continuum_cover_from_root_crop
    {μ : Measure PathP} [IsProbabilityMeasure μ]
    (g : Grid) (r : ℕ→ℕ) (hr : ∀ m,0<r m)
    {Γ β : ℝ} (hΓ : 0<Γ) (hβ : 0<β) (prior : RateP Γ μ)
    {K : ℝ→ℝ} (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hn : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ)
    (t : ℝ) (hsc : ∀ m,β=g.step m*r m)
    (hcent : ∀ᶠ m in atTop, |(rightSampleDisp g m t:ℝ)|≤(r m:ℝ)/2)
    {L : ℝ≥0∞}
    (hcyc : Tendsto (windingCircleMesh g r hr Γ K (fun m=>rightSampleDisp g m t)) atTop (𝓝 L))
    (lowerCrop : ∀ (k : ℤ) (T : ℕ), ∀ᶠ m in atTop, ∃ D,
      ENNReal.ofReal (freeMeshPairAt g m T Γ K (sampleIndex g m (t+(k:ℝ)*β))) ≤
      fixedWindingLineCut g r hr Γ K (windingSequence r (fun m=>rightSampleDisp g m t) k) m D)
    (upperCrop : ∀ (k : ℤ) (T : ℕ), ∀ᶠ m in atTop, ∀ D,
      letI : NeZero (r m) := ⟨(hr m).ne'⟩
      finiteCropLine (r:=r m) Γ (g.step m) K D
          (windingSequence r (fun m=>rightSampleDisp g m t) k m) T ≤
        ENNReal.ofReal (freeMeshPairAt g m T Γ K (sampleIndex g m (t+(k:ℝ)*β)))) :
    L≤∑' k : ℤ,freeWindowSup μ K (t+(k:ℝ)*β) := by
  let z (m : ℕ) := rightSampleDisp g m t
  have hz : Tendsto (fun m=>g.step m*(z m:ℝ)) atTop (𝓝 t) :=
    (timeLimit g t).congr (fun m=>(rightSampleDisp_time g m t).symm)
  have hB (s : ℝ) : |K s|≤K 0 := by
    rw [abs_of_nonneg (hn s)]
    by_cases hb : 0≤s
    · exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hb) hb
    · have hs' : 0≤-s := neg_nonneg.mpr (le_of_not_ge hb)
      rw [← he s]
      exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs') hs'
  obtain ⟨h₀,hh₀,hdel⟩ := physical_line_exterior_all_fine prior hΓ hI he hn hm hs
  apply actual_continuum_cover_of_winding_limits g r hr hΓ hβ hI he hn hm hs z t hsc hcent hcyc
  · exact (physicalFixedWinding_cut_majorant hΓ prior g r hr hI he hn hm hs z).mono
      (fun m h k=>iSup_le (h k))
  · intro k
    have hw := actual_winding_mark_limit g r z hsc hz k
    have hLim (T : ℕ) := (winding_exact_root_and_right_limit prior g r hsc T t k hC (hn 0) hB).2
    apply tendsto_order.mpr
    constructor
    · intro l hl
      obtain ⟨T,hT⟩ := lt_iSup_iff.mp hl
      have hL := (hLim T).eventually (lt_mem_nhds hT)
      filter_upwards [hL,lowerCrop k T] with m hm' hcp
      obtain ⟨D,h⟩ := hcp
      exact hm'.trans_le (h.trans (le_iSup (fixedWindingLineCut g r hr Γ K (windingSequence r z k) m) D))
    · intro u hu
      obtain ⟨a,ha,hau⟩ := exists_between hu
      obtain ⟨b,hb,hba⟩ := exists_between ha
      let ε := a-b
      have hε : 0<ε := tsub_pos_of_lt hba
      obtain ⟨T,hT⟩ := fixedWindingExteriorError_small g hΓ hI he hn hm hs hw hε
      have hW : ENNReal.ofReal
          (freeResponse μ T K (fun y=>signP y 0*signP y (t+(k:ℝ)*β)))<b :=
        (le_iSup (fun T : ℕ=>ENNReal.ofReal
          (freeResponse μ T K (fun y=>signP y 0*signP y (t+(k:ℝ)*β)))) T).trans_lt hb
      have hL := (hLim T).eventually (gt_mem_nhds hW)
      filter_upwards [hT,hL,upperCrop k T,g.fine.eventually (gt_mem_nhds hh₀)] with m hεm hb' hc hf
      let : NeZero (r m) := ⟨(hr m).ne'⟩
      apply lt_of_le_of_lt _ hau
      apply iSup_le
      intro D
      calc
        _ ≤ finiteCropLine (r:=r m) Γ (g.step m) K D (windingSequence r z k m) T+
              windingExteriorError g Γ K (windingSequence r z k) T m :=
          hdel (g.step m) (g.pos m) hf.le (r m) D (windingSequence r z k m) T
        _ ≤ b+ε := add_le_add ((hc D).trans hb'.le) hεm
        _ = a := add_tsub_cancel_of_le hba.le

end SKCold
end

#print axioms SKCold.actual_continuum_cover_from_root_crop
