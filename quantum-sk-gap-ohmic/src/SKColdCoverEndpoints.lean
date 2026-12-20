module
public import SKColdPhysicalCircleUpperAdapter

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer Marked SKCold.Winding
open scoped Classical
namespace SKCold

theorem freeResponse_lag_from_right {μ : Measure PathP} [IsProbabilityMeasure μ]
    (T s t : ℝ) {K : ℝ → ℝ} {B : ℝ} (hK : Measurable K) (hKb : ∀ x,|K x|≤B)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 t)) (hb : ∀ᶠ m in atTop,t≤u m) :
    Tendsto (fun m => freeResponse μ T K (fun y => signP y s*signP y (u m))) atTop
      (𝓝 (freeResponse μ T K (fun y => signP y s*signP y t))) := by
  unfold freeResponse ratioP
  apply Tendsto.div_const
  refine tendsto_integral_of_dominated_convergence (bound:=freeWeight T K)
    (fun m => ((Real.measurable_exp.comp (freeAction_meas hK T)).mul
      ((signCoordP s).mul (signCoordP (u m)))).aestronglyMeasurable)
    (freeWeight_int hK hKb T) (fun m => Eventually.of_forall fun y => ?_) ?_
  · rw [Real.norm_eq_abs,abs_mul,abs_mul,signUnitP,signUnitP,mul_one,mul_one]
    exact (abs_of_nonneg (Real.exp_pos _).le).le
  · exact Eventually.of_forall fun y => tendsto_const_nhds.congr'
      ((bitRight y hu hb).mono fun m h => by simp only [signP,h])

theorem physicalLoop_freeResponse_endpoints (μ : Measure PathP) (β s : ℝ) (K : ℝ→ℝ) :
    freeResponse (physicalLoopPrior μ β) (β/2) K (fun y => signP y s*signP y (β/2)) =
      freeResponse (physicalLoopPrior μ β) (β/2) K (fun y => signP y s*signP y (-(β/2))) := by
  unfold freeResponse ratioP
  congr 1
  apply integral_congr_ae
  filter_upwards [physicalLoopEvent_ae μ β] with y hy
  have he : bitP y (-(β/2))=bitP y (β/2) := by
    simpa only [physicalLoopEvent,mem_ofPred_eq,neg_div] using hy
  simp only [signP,he]

/-- Extend the literal weighted-cover inequality from the open centered
period to both endpoints. At the lower endpoint use the physical
right-continuous path prior and bounded DCT; at the upper endpoint use
the exact conditioned trace closure, not a left-continuity assumption. -/
theorem physicalUncutCover_closed {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {C : ColdIterBath} (hC : Continuous C.val) (hI : Integrable C.val)
    (he : Function.Even C.val) (hn : ∀ t,0≤C.val t) (hm : AntitoneOn C.val (Ici (0:ℝ)))
    (hP : Measurable (periodizedBath β C.val))
    (cover : ∀ u∈Ioo (-(β/2)) (β/2),
      freeResponse (physicalLoopPrior μ β) (β/2) (periodizedBath β C.val)
        (fun y => signP y 0*signP y u)≤periodizedBath β C.val u) :
    ∀ u∈Icc (-(β/2)) (β/2),
      freeResponse (physicalLoopPrior μ β) (β/2) (periodizedBath β C.val)
        (fun y => signP y 0*signP y u)≤periodizedBath β C.val u := by
  let _ : IsProbabilityMeasure (physicalLoopPrior μ β) := physicalLoopPrior_probability prior hΓ hβ
  let P := periodizedBath β C.val
  let B : ℝ := 1+(∫ x,C.val x)/(β/2)
  have hPb (t : ℝ) : |P t|≤B := by
    have hp : 0≤P t := tsum_nonneg (fun _ => hn _)
    have hc := (periodizedBath_centered_residual hβ hI he hn hm (centeredPhysicalLag_mem hβ t)).2
    have hCt := (abs_le.mp (C.property.2 (centeredPhysicalLag β t))).2
    rw [abs_of_nonneg hp]
    change periodizedBath β C.val t ≤ B
    rw [←periodizedBath_centered β C.val t]
    change periodizedBath β C.val (centeredPhysicalLag β t)≤1+(∫ x,C.val x)/(β/2)
    linarith
  have hL : freeResponse (physicalLoopPrior μ β) (β/2) P
      (fun y=>signP y 0*signP y (-(β/2)))≤P (-(β/2)) := by
    let u : ℕ→ℝ := fun m=> -(β/2)+circleCellStep β (m+1)
    have hu (m : ℕ) : u m∈Ioo (-(β/2)) (β/2) := by
      have hp := circleCellStep_pos hβ (m+1)
      have htt : circleCellStep β (m+1)<β := by
        apply (div_lt_iff₀ (by positivity : 0<((m+1:ℕ):ℝ)+1)).mpr
        have htwo : (2:ℝ)≤((m+1:ℕ):ℝ)+1 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) m]
        nlinarith [mul_le_mul_of_nonneg_left htwo hβ.le]
      exact ⟨by dsimp [u]; linarith,by dsimp [u]; linarith⟩
    have hs : Tendsto (fun n : ℕ => n+1) atTop atTop :=
      tendsto_atTop.mpr (fun n => (eventually_ge_atTop n).mono (fun m hm' => by omega))
    have hl : Tendsto u atTop (𝓝 (-(β/2))) := by
      simpa only [u,add_zero,Function.comp_def] using ((circleCellStep_tendsto β).comp hs).const_add (-(β/2))
    have hR := freeResponse_lag_from_right (μ:=physicalLoopPrior μ β) (β/2) 0 (-(β/2))
      hP hPb hl (Eventually.of_forall fun m => (hu m).1.le)
    have hPC := periodizedBath_continuousOn hβ hC hI he hn hm
    have hPC' : ContinuousWithinAt P (Icc (-(β/2)) (β/2)) (-(β/2)) := by
      have hh : -(β/2)∈Icc (-β/2) (β/2) := by constructor <;> linarith
      simpa only [P,neg_div] using hPC _ hh
    have hP' := hPC'.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hl,Eventually.of_forall fun m => ⟨(hu m).1.le,(hu m).2.le⟩⟩)
    exact le_of_tendsto_of_tendsto' hR hP' (fun m => cover (u m) (hu m))
  intro t ht
  by_cases hl : t=-(β/2)
  · simpa only [hl] using hL
  by_cases hr : t=β/2
  · subst t
    rw [physicalLoop_freeResponse_endpoints]
    have hQ : P (β/2)=P (-(β/2)) := by
      have h := periodizedBath_add_integer β C.val (-(β/2)) 1
      simpa only [P,Int.cast_one,one_mul,show -(β/2)+β=β/2 by ring] using h
    change freeResponse (physicalLoopPrior μ β) (β/2) P (fun y => signP y 0*signP y (-(β/2))) ≤ P (β/2)
    rw [hQ]
    exact hL
  · exact cover t ⟨lt_of_le_of_ne ht.1 (Ne.symm hl),lt_of_le_of_ne ht.2 hr⟩

end SKCold
end
#print axioms SKCold.freeResponse_lag_from_right
#print axioms SKCold.physicalLoop_freeResponse_endpoints
#print axioms SKCold.physicalUncutCover_closed
