module
public import SKColdActualCyclicContinuum
public import SKColdRootCoverJoin

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold

/-- Actual fixed-period winding cover. The normalized physical cyclic
limit and true exterior-only removal are both proved. Only the original
normalized free window crop comparisons remain as explicit inputs. -/
theorem actual_fixed_period_cover_from_free_crop
    {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β t : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {K : ℝ→ℝ} (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ s,0≤K s) (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ s,K s)<Γ)
    (g : Grid) (q : ℕ→ℕ) (hq : ∀ m,0<q m) (hsc : ∀ m,β=g.step m*((2*q m:ℕ):ℝ))
    (ht : t∈Ioo (-β/2) (β/2))
    (lowerCrop : ∀ (k : ℤ) (T : ℕ), ∀ᶠ m in atTop, ∃ D,
      ENNReal.ofReal (freeMeshPairAt g m T Γ K (sampleIndex g m (t+(k:ℝ)*β))) ≤
      fixedWindingLineCut g (fun m=>2*q m) (fun m=>by have h:=hq m; omega) Γ K
        (windingSequence (fun m=>2*q m) (fun m=>rightSampleDisp g m t) k) m D)
    (upperCrop : ∀ (k : ℤ) (T : ℕ), ∀ᶠ m in atTop, ∀ D,
      letI : NeZero (2*q m) := ⟨by have h:=hq m; omega⟩
      finiteCropLine (r:=2*q m) Γ (g.step m) K D
          (windingSequence (fun m=>2*q m) (fun m=>rightSampleDisp g m t) k m) T ≤
        ENNReal.ofReal (freeMeshPairAt g m T Γ K (sampleIndex g m (t+(k:ℝ)*β)))) :
    ENNReal.ofReal (physicalCyclicResponse μ β K t) ≤ ∑' k : ℤ,freeWindowSup μ K (t+(k:ℝ)*β) := by
  let r (m : ℕ) := 2*q m
  have hInside : ∀ᶠ m in atTop,sampleTime g m t∈Ioo (-β/2) (β/2) :=
    (timeLimit g t).eventually (Ioo_mem_nhds ht.1 ht.2)
  have hcent : ∀ᶠ m in atTop, |(rightSampleDisp g m t:ℝ)|≤(r m:ℝ)/2 := by
    filter_upwards [hInside] with m h
    apply (mul_le_mul_iff_right₀ (g.pos m)).mp
    have hh : g.step m*((r m:ℝ)/2)=β/2 := by rw [hsc m]; dsimp [r]; ring
    rw [hh,←abs_of_pos (g.pos m),←abs_mul]
    rw [rightSampleDisp_time]
    exact abs_le.mpr ⟨by linarith [h.1],h.2.le⟩
  exact actual_continuum_cover_from_root_crop g r (fun m=>by have h:=hq m; dsimp [r]; omega)
    hΓ hβ prior hC hI he hp hm hs t hsc hcent
    (actual_cyclic_winding_continuum prior hΓ hβ hC hI he hp hm g q hq hsc ht) lowerCrop upperCrop

end SKCold
end

#print axioms SKCold.actual_fixed_period_cover_from_free_crop
