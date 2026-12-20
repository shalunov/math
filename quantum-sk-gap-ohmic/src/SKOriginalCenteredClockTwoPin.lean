module

public import SKColdPhysicalTwoPinTranslation
public import SKOriginalCommonRatePRing

@[expose] public section


noncomputable section
open Set MeasureTheory Filter Topology Marked Transfer
open scoped ENNReal Classical BigOperators
namespace SK.PhysicalRenewal.Mehl
open SKCold SKCold.Winding

/-- The actual centered finite clock prior and the original centered
RateP prior have the same continuous, fully normalized two-pin Gibbs
response under the very same folded bath. Both moving mesh marks
approach from above, so no global RateP premise on the source clock
law and no left-continuity assumption on its tapes is needed. -/
theorem original_centered_clock_pair_ratio_eq_RateP
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β s t : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {K : ℝ→ℝ} (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ x,0≤K x) (hm : AntitoneOn K (Ici (0:ℝ)))
    (hs : |s|<β/2) (ht : |t|<β/2) :
    freeResponse (physicalLoopPrior (originalCenteredClockMeasure Γ β) β) (β/2)
      (periodizedBath β K) (fun y=>signP y s*signP y t)=
      physicalCyclicPairResponse μ β K s t := by
  let g := physicalPeriodGrid β hβ
  let q (m : ℕ) := m+1
  let r (m : ℕ) := 2*q m
  let x (m : ℕ) := centeredCycleGrid (q m) (g.step m)
  let z (m : ℕ) (v : ℝ) := rightSampleDisp g m v
  let u (m : ℕ) (v : ℝ) := g.step m*(z m v:ℝ)
  let P := periodizedBath β K
  let V := physicalLoopPrior (originalCenteredClockMeasure Γ β) β
  let U := physicalLoopPrior μ β
  let _ : IsProbabilityMeasure V := original_centered_loop_prior_probability prior hΓ hβ
  let _ : IsProbabilityMeasure U := physicalLoopPrior_probability prior hΓ hβ
  let W := centeredDistinctWeight hβ K
  let F (m : ℕ) := fun y=>signP y (u m s)*signP y (u m t)
  have hu (v : ℝ) : Tendsto (fun m=>u m v) atTop (𝓝 v) :=
    (timeLimit g v).congr (fun m=>(rightSampleDisp_time g m v).symm)
  have hr (v : ℝ) : ∀ᶠ m in atTop,v≤u m v := by
    filter_upwards [cellEvent g v] with m h
    change v≤g.step m*(rightSampleDisp g m v:ℝ)
    rw [rightSampleDisp_time]
    exact h.2.le
  have hPin (y : PathP) (v : ℝ) :
      Tendsto (fun m=>signP y (u m v)) atTop (𝓝 (signP y v)) := by
    apply tendsto_const_nhds.congr'
    exact (bitRight y (hu v) (hr v)).mono (fun m hm=>by simp only [signP,hm])
  have hF (m : ℕ) : Measurable (F m) := (signCoordP _).mul (signCoordP _)
  have hBound (m : ℕ) (y : PathP) : |F m y|≤1 := by unfold F; rw [abs_mul,signUnitP,signUnitP,one_mul]
  have hLim (y : PathP) : Tendsto (fun m=>F m y) atTop (𝓝 (signP y s*signP y t)) :=
    (hPin y s).mul (hPin y t)
  have hV := centered_distinct_mesh_bounded_test_limit (ν:=V) hβ hC hI he hp hm hF hBound hLim
  have hU := centered_distinct_mesh_bounded_test_limit (ν:=U) hβ hC hI he hp hm hF hBound hLim
  have hsc (m : ℕ) : β=g.step m*(r m:ℝ) := physicalPeriodGrid_scale β hβ m
  have hqR (m : ℕ) : g.step m*(q m:ℝ)=β/2 := by
    rw [hsc m]
    simp only [r,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hx (m : ℕ) : StrictMono (x m) := by
    intro i j hij
    unfold x centeredCycleGrid
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (by exact_mod_cast hij) _) (g.pos m)
  have hLeft (m : ℕ) : x m 0= -β/2 := by
    unfold x centeredCycleGrid
    simp only [Fin.val_zero,Nat.cast_zero,zero_sub,mul_neg,hqR]
    ring
  have hRight (m : ℕ) : x m (Fin.last (r m))=β/2 := by
    unfold x centeredCycleGrid
    simp only [Fin.val_last]
    rw [←hqR m]
    change g.step m*(((2*q m:ℕ):ℝ)-(q m:ℝ))=g.step m*(q m:ℝ)
    push_cast
    ring
  have hEq : (fun m=>ratioP V (W m) (F m))=ᶠ[atTop] (fun m=>ratioP U (W m) (F m)) := by
    filter_upwards [(hu s).eventually (Ioo_mem_nhds (abs_lt.mp hs).1 (abs_lt.mp hs).2),
      (hu t).eventually (Ioo_mem_nhds (abs_lt.mp ht).1 (abs_lt.mp ht).2)] with m hs' ht'
    have hTag (v : ℝ) (h : u m v∈Ioo (-(β/2)) (β/2)) :
        ∃ j : Fin (r m+1),x m j=u m v := by
      have hL : g.step m*(-(q m:ℝ))≤g.step m*(z m v:ℝ) := by
        rw [mul_neg,hqR]
        exact h.1.le
      have hR : g.step m*(z m v:ℝ)<g.step m*(q m:ℝ) := by rw [hqR]; exact h.2
      have hl : -(q m:ℤ)≤z m v := by exact_mod_cast (mul_le_mul_iff_right₀ (g.pos m)).mp hL
      have hh : z m v<(q m:ℤ) := by exact_mod_cast (mul_lt_mul_iff_right₀ (g.pos m)).mp hR
      let j : Fin (r m+1) := ⟨((q m:ℤ)+z m v).toNat,by dsimp [r]; omega⟩
      have hv' : ((j.val:ℕ):ℤ)=(q m:ℤ)+z m v := Int.toNat_of_nonneg (by omega)
      have hvR : (j.val:ℝ)=(q m:ℝ)+(z m v:ℝ) := by exact_mod_cast hv'
      refine ⟨j,?_⟩
      change g.step m*((j.val:ℝ)-(q m:ℝ))=g.step m*(z m v:ℝ)
      rw [hvR]
      ring
    obtain ⟨i,hi⟩ := hTag s hs'
    obtain ⟨j,hj⟩ := hTag t ht'
    have h0 := centered_clock_weighted_cycle_sample_matches (h:=g.step m)
      prior hΓ hβ (r m) (x m) (hx m) (hLeft m) (hRight m) P i j
    rw [hi,hj] at h0
    exact h0
  exact tendsto_nhds_unique (hV.congr' hEq) hU

/-- The original normalized finite clock pair becomes the actual rooted
RateP response at its signed principal lag. This combines the separate
V/U same-two-marks comparison and the same-RateP finite translation. -/
theorem original_centered_clock_pair_mod_eq_source
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β s t : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {K : ℝ→ℝ} (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ x,0≤K x) (hm : AntitoneOn K (Ici (0:ℝ)))
    (k : ℤ) (hs : |s|<β/2) (ht : |t|<β/2) (hΔ : |t-s-β*(k:ℝ)|<β/2) :
    freeResponse (physicalLoopPrior (originalCenteredClockMeasure Γ β) β) (β/2)
      (periodizedBath β K) (fun y=>signP y s*signP y t)=
      physicalCyclicResponse μ β K (t-s-β*(k:ℝ)) :=
  (original_centered_clock_pair_ratio_eq_RateP prior hΓ hβ hC hI he hp hm hs ht).trans
    (physicalCyclicResponse_interior_two_pin_translate_mod prior hΓ hβ hC hI he hp hm k hs ht hΔ)

end SK.PhysicalRenewal.Mehl
#print axioms SK.PhysicalRenewal.Mehl.original_centered_clock_pair_ratio_eq_RateP
#print axioms SK.PhysicalRenewal.Mehl.original_centered_clock_pair_mod_eq_source
