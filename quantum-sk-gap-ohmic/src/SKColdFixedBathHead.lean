module
public import SKColdContainingReferenceCover
public import SKColdFixedBathWindingBound

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold
open Winding Current

/-- Extract the exact one-image physical comparison from the checked
containing-reference cover; useful when only the zero image is retained. -/
theorem fixedWindingLine_eventual_le_containing_reference
    {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β t : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) {K : ℝ→ℝ}
    (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ s,0≤K s) (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ s,K s)<Γ)
    (g : Grid) (r : ℕ→ℕ) (hr : ∀ m,0<r m) (hsc : ∀ m,β=g.step m*(r m:ℝ))
    (k : ℤ) (G : ℝ≥0∞)
    (hRef : ∀ (T : ℕ), |t+(k:ℝ)*β|<T →
      ENNReal.ofReal (freeResponse μ T K (fun y=>signP y 0*signP y (t+(k:ℝ)*β)))≤G)
    (upperCrop : ∀ (T : ℕ), ∀ᶠ m in atTop, ∀ D,
      letI : NeZero (r m) := ⟨(hr m).ne'⟩
      finiteCropLine (r:=r m) Γ (g.step m) K D
          (windingSequence r (fun m=>rightSampleDisp g m t) k m) T ≤
        ENNReal.ofReal (freeMeshPairAt g m T Γ K (sampleIndex g m (t+(k:ℝ)*β))))
    {ε : ℝ≥0∞} (hε : 0<ε) :
    ∀ᶠ m in atTop,
      fixedWindingLine g r hr Γ K (windingSequence r (fun m=>rightSampleDisp g m t) k) m≤G+ε := by
  let z (m : ℕ) := rightSampleDisp g m t
  have hz : Tendsto (fun m=>g.step m*(z m:ℝ)) atTop (𝓝 t) :=
    (timeLimit g t).congr (fun m=>(rightSampleDisp_time g m t).symm)
  by_cases hG : G=∞
  · exact Eventually.of_forall fun m=>by simp [hG]
  let δ := ε/2
  have hδ : 0<δ := ENNReal.div_pos_iff.mpr ⟨hε.ne',by norm_num⟩
  obtain ⟨T₀,hT₀⟩ := fixedWindingExteriorError_small g hΓ hI he hp hm hs
    (actual_winding_mark_limit g r z hsc hz k) hδ
  obtain ⟨Ta,hTa⟩ := exists_nat_gt |t+(k:ℝ)*β|
  let T := max T₀ Ta
  have hTref : |t+(k:ℝ)*β|<T := hTa.trans_le (by exact_mod_cast le_max_right T₀ Ta)
  have hTT : (T₀:ℝ)≤T := by exact_mod_cast le_max_left T₀ Ta
  have hT : ∀ᶠ m in atTop,windingExteriorError g Γ K (windingSequence r z k) T m≤δ := by
    filter_upwards [hT₀] with m hm
    apply le_trans _ hm
    unfold windingExteriorError
    exact mul_le_mul_of_nonneg_left
      (add_le_add (tail_mono_radius hTT _) (tail_mono_radius (sub_le_sub_right hTT _) _)) zero_le
  obtain ⟨h₀,hh₀,hDel⟩ := physical_line_exterior_all_fine prior hΓ hI he hp hm hs
  have hK (s : ℝ) : |K s|≤K 0 := by
    rw [abs_of_nonneg (hp s)]
    by_cases h : 0≤s
    · exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
    · have hh : 0≤-s := neg_nonneg.mpr (le_of_not_ge h)
      rw [←he s]
      exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hh) hh
  have hlim := (winding_exact_root_and_right_limit prior g r hsc T t k hC (hp 0) hK).2
  have hW : ENNReal.ofReal (freeResponse μ T K (fun y=>signP y 0*signP y (t+(k:ℝ)*β))) < G+δ :=
    (hRef T hTref).trans_lt (ENNReal.lt_add_right hG hδ.ne')
  filter_upwards [hT,hlim.eventually (gt_mem_nhds hW),upperCrop T,
    g.fine.eventually (gt_mem_nhds hh₀)] with m hTm hLm hCrop hf
  let : NeZero (r m) := ⟨(hr m).ne'⟩
  apply iSup_le
  intro D
  calc
    _ ≤ finiteCropLine (r:=r m) Γ (g.step m) K D (windingSequence r z k m) T+
          windingExteriorError g Γ K (windingSequence r z k) T m :=
      hDel (g.step m) (g.pos m) hf.le (r m) D (windingSequence r z k m) T
    _ ≤ (G+δ)+δ := add_le_add ((hCrop D).trans hLm.le) hTm
    _ = _ := by rw [add_assoc,ENNReal.add_halves]

/-- Finite zero-image head and the complete nonzero image tail. No
input is made about convergence or regularity of the physical line
observable on those nonzero images. -/
theorem continuum_cover_zero_image {lim L E : ℝ≥0∞}
    {A : ℕ→ℝ≥0∞} {F : ℕ→ℤ→ℝ≥0∞}
    (hA : Tendsto A atTop (𝓝 lim))
    (hcover : ∀ᶠ m in atTop,A m≤∑' k : ℤ,F m k)
    (hHead : ∀ ε : ℝ≥0∞,0<ε → ∀ᶠ m in atTop,F m 0≤L+ε)
    (hTail : ∀ᶠ m in atTop,
      (∑' k : ℕ,F m ((k+1:ℕ):ℤ))+(∑' k : ℕ,F m (-((k+1:ℕ):ℤ)))≤E) :
    lim≤L+E := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  apply le_of_tendsto hA
  have hne : 0<(ε:ℝ≥0∞) := by exact_mod_cast hε
  filter_upwards [hcover,hHead ε hne,hTail] with m hm hH hT
  have hsplit :
      (∑' k : ℤ,F m k)=F m 0+((∑' k : ℕ,F m ((k+1:ℕ):ℤ))+(∑' k : ℕ,F m (-((k+1:ℕ):ℤ)))) := by
    rw [tsum_of_nat_of_neg_add_one (f:=F m) ENNReal.summable ENNReal.summable,
      tsum_eq_zero_add' (f:=fun k : ℕ=>F m (k:ℤ)) ENNReal.summable]
    simp only [Int.cast_ofNat_Int,Int.natCast_succ,add_assoc]
  calc
    _ ≤ _ := hm
    _ = _ := hsplit
    _ ≤ (L+ε)+E := add_le_add hH hT
    _ = _ := by ac_rfl

end SKCold
end
#print axioms SKCold.fixedWindingLine_eventual_le_containing_reference
#print axioms SKCold.continuum_cover_zero_image
