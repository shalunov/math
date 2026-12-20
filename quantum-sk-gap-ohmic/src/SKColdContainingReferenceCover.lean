module
public import SKColdActualFixedPeriodUnconditional

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold
open Winding Current

/-- Physical fixed-period winding cover with just the exact upper free
crop comparison. The periodized actual Gibbs limit, exterior derivative,
and lower-crop omission are all verified. -/
theorem actual_cover_into_containing_reference_from_upper_crop
    {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β t : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {K : ℝ→ℝ} (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ s,0≤K s) (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ s,K s)<Γ)
    (g : Grid) (q : ℕ→ℕ) (hq : ∀ m,0<q m) (hsc : ∀ m,β=g.step m*((2*q m:ℕ):ℝ))
    (ht : t∈Ioo (-β/2) (β/2))
    (G : ℤ→ℝ≥0∞)
    (hRef : ∀ (k : ℤ) (T : ℕ), |t+(k:ℝ)*β|<T →
      ENNReal.ofReal (freeResponse μ T K (fun y=>signP y 0*signP y (t+(k:ℝ)*β)))≤G k)
    (upperCrop : ∀ (k : ℤ) (T : ℕ), ∀ᶠ m in atTop, ∀ D,
      letI : NeZero (2*q m) := ⟨by have h:=hq m; omega⟩
      finiteCropLine (r:=2*q m) Γ (g.step m) K D
          (windingSequence (fun m=>2*q m) (fun m=>rightSampleDisp g m t) k m) T ≤
        ENNReal.ofReal (freeMeshPairAt g m T Γ K (sampleIndex g m (t+(k:ℝ)*β)))) :
    ENNReal.ofReal (physicalCyclicResponse μ β K t)≤∑' k : ℤ,G k := by
  let r (m : ℕ) := 2*q m
  let hr (m : ℕ) : 0<r m := by have h:=hq m; dsimp [r]; omega
  let z (m : ℕ) := rightSampleDisp g m t
  have hz : Tendsto (fun m=>g.step m*(z m:ℝ)) atTop (𝓝 t) :=
    (timeLimit g t).congr (fun m=>(rightSampleDisp_time g m t).symm)
  let F (m : ℕ) (k : ℤ) := fixedWindingLine g r hr Γ K (windingSequence r z k) m
  have hcyc := actual_cyclic_winding_continuum prior hΓ hβ hC hI he hp hm g q hq hsc ht
  have hCycCover := windingCircleMesh_cover g r hr hΓ hI he hp hm z
  apply continuum_cover_of_fixed_upper_images (F:=F) (G:=G) hcyc
    (Eventually.of_forall hCycCover)
  · intro k ε hε
    by_cases hG : G k=∞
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
    have hW : ENNReal.ofReal (freeResponse μ T K (fun y=>signP y 0*signP y (t+(k:ℝ)*β))) <
        G k+δ :=
      (hRef k T hTref).trans_lt (ENNReal.lt_add_right hG hδ.ne')
    filter_upwards [hT,hlim.eventually (gt_mem_nhds hW),upperCrop k T,
      g.fine.eventually (gt_mem_nhds hh₀)] with m hTm hLm hCrop hf
    let : NeZero (r m) := ⟨(hr m).ne'⟩
    apply iSup_le
    intro D
    calc
      _ ≤ finiteCropLine (r:=r m) Γ (g.step m) K D (windingSequence r z k m) T+
            windingExteriorError g Γ K (windingSequence r z k) T m :=
        hDel (g.step m) (g.pos m) hf.le (r m) D (windingSequence r z k m) T
      _ ≤ (G k+δ)+δ := add_le_add ((hCrop D).trans hLm.le) hTm
      _ = _ := by rw [add_assoc,ENNReal.add_halves]
  · intro ε hε
    obtain ⟨h₀,hh₀,hWind⟩ := physicalCenteredWinding_uniform hΓ hβ hI he hp hm hs
    obtain ⟨M,hM⟩ := hWind ε hε
    have hInside : ∀ᶠ m in atTop,sampleTime g m t∈Ioo (-β/2) (β/2) :=
      (timeLimit g t).eventually (Ioo_mem_nhds ht.1 ht.2)
    have hcent : ∀ᶠ m in atTop, |(z m:ℝ)|≤(r m:ℝ)/2 := by
      filter_upwards [hInside] with m h
      apply (mul_le_mul_iff_right₀ (g.pos m)).mp
      have hh : g.step m*((r m:ℝ)/2)=β/2 := by rw [hsc m]; dsimp [r]; ring
      rw [hh,←abs_of_pos (g.pos m),←abs_mul]
      change |g.step m*(rightSampleDisp g m t:ℝ)|≤_
      rw [rightSampleDisp_time]
      exact abs_le.mpr ⟨by linarith [h.1],h.2.le⟩
    have hd := physicalFixedWinding_cut_majorant hΓ prior g r hr hI he hp hm hs z
    refine ⟨M,?_⟩
    filter_upwards [hcent,hd,g.fine.eventually (gt_mem_nhds hh₀)] with m hzm hdm hf
    have hApp := hM (g.step m) (r m) (z m) (g.pos m) hf.le (hr m) (hsc m) hzm
    have hpos := ENNReal.tsum_le_tsum fun k : ℕ=>iSup_le (hdm ((M+k:ℕ):ℤ))
    have hneg := ENNReal.tsum_le_tsum fun k : ℕ=>iSup_le (hdm (-((M+k:ℕ):ℤ)))
    exact (add_le_add hpos hneg).trans
      (by simpa only [windingSequence,mul_neg,←sub_eq_add_neg] using hApp)

/-- Exact interior physical fixed-period cover into the cofinal
containing-window free-line update used in the cold iteration. -/
theorem actual_fixed_period_cover_into_free_line
    {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β t : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (K : ColdIterBath) (hC : Continuous K.val) (hI : Integrable K.val) (he : Function.Even K.val)
    (hp : ∀ s,0≤K.val s) (hm : AntitoneOn K.val (Ici (0:ℝ))) (hs : (∫ s,K.val s)<Γ)
    (ht : t∈Ioo (-β/2) (β/2)) :
    ENNReal.ofReal (physicalCyclicResponse μ β K.val t)≤
      ∑' k : ℤ,ENNReal.ofReal ((physicalFreeLineUpdate μ K).val (t+(k:ℝ)*β)) := by
  let g := physicalPeriodGrid β hβ
  let q (m : ℕ) := m+1
  let r (m : ℕ) := 2*q m
  have hq (m : ℕ) : 0<q m := Nat.succ_pos m
  have hscl (m : ℕ) : β=g.step m*(r m:ℝ) := physicalPeriodGrid_scale β hβ m
  apply actual_cover_into_containing_reference_from_upper_crop prior hΓ hβ hC hI he hp hm hs g q hq hscl ht
    (fun k=>ENNReal.ofReal ((physicalFreeLineUpdate μ K).val (t+(k:ℝ)*β)))
  · intro k T hT
    apply ENNReal.ofReal_le_ofReal
    have hB :
        BddAbove (range fun T : ℕ=>containedFreeWindowResponse μ K T (t+(k:ℝ)*β)) := by
      refine ⟨1,?_⟩
      intro v hv
      obtain ⟨s,rfl⟩ := hv
      exact (abs_le.mp (containedFreeWindowResponse_abs K s _)).2
    have hw := le_ciSup hB T
    simpa only [physicalFreeLineUpdate,containedFreeWindowResponse,if_pos hT] using hw
  · intro k T
    filter_upwards [g.left.eventually (eventually_ge_atTop (T:ℝ)),
      g.right.eventually (eventually_ge_atTop (T:ℝ)),
      winding_rightSampleDisp_eventually g r hscl k t] with m hL hR hpin D
    let : NeZero (r m) := ⟨by have h:=hq m; dsimp [r]; omega⟩
    exact finite_line_crop_le_original_reference prior hΓ hp g m (r m) D T
      (windingSequence r (fun m=>rightSampleDisp g m t) k m) (sampleIndex g m (t+(k:ℝ)*β))
      hL hR (by
        change sampleTime g m (t+(k:ℝ)*β)=_
        rw [←rightSampleDisp_time,hpin])

end SKCold
end

#print axioms SKCold.actual_cover_into_containing_reference_from_upper_crop
#print axioms SKCold.actual_fixed_period_cover_into_free_line
