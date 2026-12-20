module
public import SKColdFixedBathHead
public import SKColdUncappedFreeLineValue

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked
open scoped ENNReal Classical
namespace SKCold
open Winding Current

private theorem periodizedBath_leading_image {β : ℝ} (hβ : 0<β) {K : ℝ→ℝ}
    (hI : Integrable K) (he : Function.Even K) (hn : ∀ t,0≤K t)
    (hm : AntitoneOn K (Ici (0:ℝ))) (u : ℝ) :
    K u≤periodizedBath β K u := by
  let s := centeredPhysicalLag β u
  let j : ℤ := ⌊u/β+1/2⌋
  have hj : u=s+(j:ℝ)*β := by dsimp [s,j,centeredPhysicalLag]; ring
  have hSum := periodizedBath_summable_centered hβ hI he hn hm (centeredPhysicalLag_mem hβ u)
  calc
    K u = K (s+(j:ℝ)*β) := congrArg K hj
    _ ≤ periodizedBath β K s := hSum.le_tsum j (fun k _=>hn _)
    _ = periodizedBath β K u := periodizedBath_centered β K u

private theorem fixedBath_peak_bound {K : ℝ → ℝ} (he : Function.Even K)
    (hp : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) (s : ℝ) :
    |K s|≤K 0 := by
  rw [abs_of_nonneg (hp s)]
  by_cases h : 0≤s
  · exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
  · have hh : 0≤-s := neg_nonneg.mpr (le_of_not_ge h)
    rw [←he s]
    exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hh) hh

/-- Exact upper with fixed input K. Only the zero winding image passes
to the true continuum free-line reference. Every nonzero winding is
controlled together by a single finite renewal mass constant, uniformly
in period and with no premise on the spectrum or shape of T_line K. -/
theorem physicalFixedBath_uncapped_circle_upper {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (K : ℝ → ℝ)
    (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ) :
    ∃ B : ℝ, 0≤B ∧ ∀ β>0,∀ t∈Ioo (-(β/2)) (β/2),
      physicalCyclicResponse μ β K t≤uncappedFreeLineValue μ K t+B/(β/2) := by
  obtain ⟨h₀,hh₀,B,hB,hMass⟩ := physicalRenewal_uniform_mass_centered hΓ hI he hp hm hs
  refine ⟨B.toReal,ENNReal.toReal_nonneg,?_⟩
  intro β hβ t ht
  let g := physicalPeriodGrid β hβ
  let q (m : ℕ) := m+1
  let r (m : ℕ) := 2*q m
  let hr (m : ℕ) : 0<r m := by dsimp [r,q]; omega
  have hq (m : ℕ) : 0<q m := Nat.succ_pos m
  have hsc (m : ℕ) : β=g.step m*(r m:ℝ) := physicalPeriodGrid_scale β hβ m
  let z (m : ℕ) := rightSampleDisp g m t
  let F (m : ℕ) (k : ℤ) := fixedWindingLine g r hr Γ K (windingSequence r z k) m
  let E := B/ENNReal.ofReal (β/2)
  let L := ENNReal.ofReal (uncappedFreeLineValue μ K t)
  have hβp : 0<ENNReal.ofReal (β/2) := ENNReal.ofReal_pos.mpr (half_pos hβ)
  have hE : E≠∞ := by
    unfold E
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top hB (ENNReal.inv_ne_top.mpr hβp.ne')
  have hA := actual_cyclic_winding_continuum prior hΓ hβ hC hI he hp hm g q hq hsc
    (by simpa only [neg_div] using ht)
  have hCut := windingCircleMesh_cover g r hr hΓ hI he hp hm z
  have hImage (ε : ℝ≥0∞) (hε : 0<ε) : ∀ᶠ m in atTop,F m 0≤L+ε := by
    apply fixedWindingLine_eventual_le_containing_reference prior hΓ hC hI he hp hm hs g r hr hsc 0 L ?_ ?_ hε
    · intro T hT
      have hTa : |t|<(T:ℝ) := by simpa only [Int.cast_zero,zero_mul,add_zero] using hT
      have hLe := uncappedFreeWindowResponse_le (μ:=μ) hC.measurable (fixedBath_peak_bound he hp hm) T t
      simpa only [L,Int.cast_zero,zero_mul,add_zero,uncappedFreeWindowResponse,if_pos hTa] using
        ENNReal.ofReal_le_ofReal hLe
    · intro T
      filter_upwards [g.left.eventually (eventually_ge_atTop (T:ℝ)),
        g.right.eventually (eventually_ge_atTop (T:ℝ)),
        winding_rightSampleDisp_eventually g r hsc 0 t] with m hL hR hpin D
      let : NeZero (r m) := ⟨(hr m).ne'⟩
      exact finite_line_crop_le_original_reference prior hΓ hp g m (r m) D T
        (windingSequence r z 0 m) (sampleIndex g m (t+((0:ℤ):ℝ)*β))
        hL hR (by
          change sampleTime g m (t+((0:ℤ):ℝ)*β)=_
          rw [←rightSampleDisp_time,hpin])
  have hInside : ∀ᶠ m in atTop,sampleTime g m t∈Ioo (-(β/2)) (β/2) :=
    (timeLimit g t).eventually (Ioo_mem_nhds ht.1 ht.2)
  have hcent : ∀ᶠ m in atTop, |(z m:ℝ)|≤(q m:ℝ) := by
    filter_upwards [hInside] with m hu
    apply (mul_le_mul_iff_right₀ (g.pos m)).mp
    have hqβ : g.step m*(q m:ℝ)=β/2 := by
      rw [hsc m]
      dsimp only [r]
      push_cast
      ring
    rw [hqβ,←abs_of_pos (g.pos m),←abs_mul]
    change |g.step m*(rightSampleDisp g m t:ℝ)|≤_
    rw [rightSampleDisp_time]
    exact abs_le.mpr ⟨hu.1.le,hu.2.le⟩
  have hd := physicalFixedWinding_cut_majorant hΓ prior g r hr hI he hp hm hs z
  have hTail : ∀ᶠ m in atTop,
      (∑' k : ℕ,F m ((k+1:ℕ):ℤ))+(∑' k : ℕ,F m (-((k+1:ℕ):ℤ)))≤E := by
    filter_upwards [hcent,hd,g.fine.eventually (gt_mem_nhds hh₀)] with m hZ hM hFine
    obtain ⟨hCentered,hBound⟩ := hMass (g.step m) (g.pos m) hFine.le
    apply (ENNReal.mul_le_mul_iff_right hβp.ne' ENNReal.ofReal_ne_top).mp
    have hBE : ENNReal.ofReal (β/2)*E=B := by
      rw [mul_comm]
      exact ENNReal.div_mul_cancel hβp.ne' ENNReal.ofReal_ne_top
    rw [hBE]
    have hh := nonzeroWinding_halfPeriod_mass (g.pos m) (hq m) (hsc m) (z m) hZ
      (physicalRenewal Γ K (g.step m)) hCentered
    have hP := ENNReal.tsum_le_tsum (fun k : ℕ => iSup_le (hM ((k+1:ℕ):ℤ)))
    have hN := ENNReal.tsum_le_tsum (fun k : ℕ => iSup_le (hM (-((k+1:ℕ):ℤ))))
    have hT :=
      mul_le_mul_of_nonneg_left (add_le_add hP hN) (show (0:ℝ≥0∞)≤ENNReal.ofReal (β/2) from zero_le)
    exact hT.trans ((by simpa only [windingSequence,mul_neg,←sub_eq_add_neg,r] using hh :
      ENNReal.ofReal (β/2)*_≤mass (physicalRenewal Γ K (g.step m))).trans hBound)
  have hFinal := continuum_cover_zero_image hA (Eventually.of_forall hCut) hImage hTail
  have hLF : L≠∞ := ENNReal.ofReal_ne_top
  have hF := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hLF,hE⟩) hFinal
  obtain ⟨D,hD,hDB⟩ := periodizedBath_uniform_bounded hβ hI he hp hm
  have hPn (u : ℝ) : 0≤periodizedBath β K u := tsum_nonneg (fun _=>hp _)
  have h0 : (0:ℝ)∈Icc (-(β/2)) (β/2) := ⟨by linarith,by linarith⟩
  have hAn : 0≤physicalCyclicResponse μ β K t :=
    physicalLoopWindow_pair_nonneg μ prior hΓ hβ h0 ⟨ht.1.le,ht.2.le⟩
      (periodizedBath_continuous hβ hC hI he hp hm).measurable hD hDB hPn
  have hLn := uncappedFreeLineValue_nonneg prior hΓ hC.measurable (hp 0) (fixedBath_peak_bound he hp hm) hp t
  rw [ENNReal.toReal_ofReal hAn,ENNReal.toReal_add hLF hE] at hF
  simpa only [L,E,ENNReal.toReal_ofReal hLn,ENNReal.toReal_div,ENNReal.toReal_ofReal (half_pos hβ).le] using hF

/-- Fixed actual nonnegative bath: the physical conditioned loop of the
periodization converges at every fixed lag, along all real periods up to
infinity, to the original zero-bias open telegraph covariance exhaustion.
No positivity/spectral assumption is made on the line output. -/
theorem physicalFixedBath_uncapped_circle_to_line {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (K : ℝ → ℝ)
    (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) (hs : (∫ t,K t)<Γ)
    (t : ℝ) :
    Tendsto (fun β : ℝ => physicalCyclicResponse μ β K t) atTop
      (𝓝 (uncappedFreeLineValue μ K t)) := by
  obtain ⟨B,hBn,hUpper⟩ := physicalFixedBath_uncapped_circle_upper prior hΓ K hC hI he hp hm hs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨T,hT,hLo⟩ := uncappedFreeLineValue_has_window (μ:=μ) hC.measurable (fixedBath_peak_bound he hp hm) t hε
  filter_upwards [eventually_ge_atTop (2*(T:ℝ)+1),eventually_ge_atTop (2*B/ε+1)] with β hβ₁ hβ₂
  have hN : 0≤(T:ℝ) := Nat.cast_nonneg T
  have hβ : 0<β := by linarith
  have hW : (T:ℝ)<β/2 := by linarith
  have htW := abs_lt.mp hT
  have ht : t∈Ioo (-(β/2)) (β/2) := ⟨by linarith [htW.1],htW.2.trans hW⟩
  obtain ⟨D,hD,hDB⟩ := periodizedBath_uniform_bounded hβ hI he hp hm
  have hLow : freeResponse μ T K (fun y => signP y 0*signP y t)≤
      physicalCyclicResponse μ β K t :=
    physicalCircle_freeWindow_crop μ prior hΓ hβ hW
      ⟨neg_nonpos.mpr hN,hN⟩ ⟨htW.1.le,htW.2.le⟩
      hC.measurable (periodizedBath_continuous hβ hC hI he hp hm).measurable
      (hp 0) hD (fixedBath_peak_bound he hp hm) hDB hp (periodizedBath_leading_image hβ hI he hp hm)
  have hU := hUpper β hβ t ht
  have hR : B/(β/2)<ε := by
    apply (div_lt_iff₀ (half_pos hβ)).mpr
    have hMult : (2*B/ε)*ε<β*ε := mul_lt_mul_of_pos_right (by linarith only [hβ₂]) hε
    rw [div_mul_cancel₀ _ hε.ne'] at hMult
    linarith
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hLo,hLow],by linarith only [hU,hR]⟩


/-- Adapter for canonical and oscillator input baths already packaged in
the unit-bounded actual iteration class. The underlying theorem imposes
no unit bound on the fixed bath. -/
theorem physicalFixedBath_circle_to_line {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (K : ColdIterBath)
    (hC : Continuous K.val) (hI : Integrable K.val) (he : Function.Even K.val)
    (hp : ∀ t,0≤K.val t) (hm : AntitoneOn K.val (Ici (0:ℝ))) (hs : (∫ t,K.val t)<Γ)
    (t : ℝ) :
    Tendsto (fun β : ℝ => physicalCyclicResponse μ β K.val t) atTop
      (𝓝 ((physicalFreeLineUpdate μ K).val t)) := by
  rw [←uncappedFreeLineValue_eq K t]
  exact physicalFixedBath_uncapped_circle_to_line prior hΓ K.val hC hI he hp hm hs t

/-- Exact unit mark of the actual conditioned finite circle, before taking
any cold limit, for the literal periodization of the fixed-input bath. -/
theorem physicalFixedBath_circle_at_zero {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) {K : ℝ → ℝ}
    (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ))) :
    physicalCyclicResponse μ β K 0=1 := by
  let _ : IsProbabilityMeasure (physicalLoopPrior μ β) := physicalLoopPrior_probability prior hΓ hβ
  obtain ⟨B,_hB,hKb⟩ := periodizedBath_uniform_bounded hβ hI he hp hm
  have ht (y : PathP) : signP y 0*signP y 0=1 := by
    unfold signP
    cases bitP y 0 <;> norm_num [sg]
  unfold physicalCyclicResponse freeResponse ratioP
  simp only [ht,mul_one]
  exact div_self (freeWeight_pos (μ:=physicalLoopPrior μ β)
    (periodizedBath_continuous hβ hC hI he hp hm).measurable hKb (β/2)).ne'

end SKCold
end
#print axioms SKCold.physicalFixedBath_uncapped_circle_upper
#print axioms SKCold.physicalFixedBath_uncapped_circle_to_line

#print axioms SKCold.physicalFixedBath_circle_to_line
#print axioms SKCold.physicalFixedBath_circle_at_zero
