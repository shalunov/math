module

public import SKOriginalCountingMixtureLaw
public import SKNativeOpenTimeShift
public import SKColdDistinctCyclicQuadrature
public import SKColdActualFixedPeriodUnconditional
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import SKOriginalRealClockAction
public import SKOriginalUnmarkedWeightSegment

@[expose] public section



-- SOURCE SEGMENT SKOriginalCenteredLoopSampleEquality


noncomputable section
open Set MeasureTheory Filter Finset Marked
open scoped ENNReal BigOperators

namespace SK.PhysicalRenewal.Mehl

def originalCenteredClockMeasure (Γ β : ℝ) : Measure PathP :=
  Measure.map (SKCold.translateTape (β/2)) (originalFairClockMeasure Γ β)

theorem originalCenteredClockMeasure_sample_tests {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0≤Γ) (n : ℕ) {β : ℝ} (hβ : 0≤β)
    (x : Fin (n+1)→ℝ) (hx : StrictMono x) (h₀ : x 0= -β/2) (hβx : x (Fin.last n)=β/2)
    (F : (Fin (n+1)→Bool)→ℝ≥0∞) :
    (∫⁻ y,F (sampleP x y) ∂originalCenteredClockMeasure Γ β)=
      ∫⁻ y,F (sampleP x y) ∂μ := by
  let X (i : Fin (n+1)) := x i+β/2
  have hX : StrictMono X := by
    intro i j h
    change x i+β/2 < x j+β/2
    linarith only [hx h]
  have hX₀ : X 0=0 := by unfold X; rw [h₀]; ring
  have hXβ : X (Fin.last n)=β := by unfold X; rw [hβx]; ring
  have hFm : Measurable (fun y=>F (sampleP x y)) :=
    (show Measurable F from Measurable.of_discrete).comp (sampleMeas x)
  rw [originalCenteredClockMeasure,lintegral_map hFm (SKCold.translateTape_meas (β/2))]
  change (∫⁻ y,F (sampleP X y) ∂originalFairClockMeasure Γ β)=_
  rw [original_fair_clock_all_sample_tests_match_RateP prior hΓ n hβ X hX hX₀ hXβ (-β/2) F]
  have he : (fun i => (-β/2)+X i)=x := funext (fun i=>by unfold X; ring)
  rw [he]

theorem original_centered_loop_mass_matches_RateP {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0≤Γ) (hβ : 0<β) :
    originalCenteredClockMeasure Γ β (SKCold.physicalLoopEvent β)=μ (SKCold.physicalLoopEvent β) := by
  let C := SKCold.physicalLoopEvent β
  let x : Fin 2→ℝ := ![-β/2,β/2]
  let F (a : Fin 2→Bool) := if a 0=a 1 then (1:ℝ≥0∞) else 0
  have hx : StrictMono x := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hi : i=0 := by apply Fin.ext; have := i.isLt; omega
    subst i
    change -β/2<β/2
    linarith
  have h := originalCenteredClockMeasure_sample_tests prior hΓ 1 hβ.le x hx rfl rfl F
  have he (y : PathP) : F (sampleP x y)=C.indicator (fun _=>1) y := by
    by_cases hc : y∈C
    · rw [Set.indicator_of_mem hc]
      exact if_pos hc
    · rw [Set.indicator_of_notMem hc]
      exact if_neg hc
  simp_rw [he] at h
  rw [lintegral_indicator (SKCold.physicalLoopEvent_meas β),
    lintegral_indicator (SKCold.physicalLoopEvent_meas β),lintegral_const,lintegral_const,
    one_mul,one_mul,Measure.restrict_apply_univ,Measure.restrict_apply_univ] at h
  exact h

theorem original_centered_loop_prior_probability {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) :
    IsProbabilityMeasure (SKCold.physicalLoopPrior (originalCenteredClockMeasure Γ β) β) where
  measure_univ := by
    rw [SKCold.physicalLoopPrior,Measure.smul_apply,Measure.restrict_apply_univ,
      smul_eq_mul,original_centered_loop_mass_matches_RateP prior hΓ.le hβ]
    exact ENNReal.inv_mul_cancel
      (SKCold.physicalLoopEvent_ne_zero prior hΓ hβ) (measure_ne_top μ _)

/-- Conditioning the physical and source priors on exactly equal
endpoints keeps every finite sample test equal, including an arbitrary
joint test of a finite winding action and two independently retained
spin readings. -/
theorem original_centered_closed_loop_sample_tests {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (n : ℕ) (x : Fin (n+1)→ℝ) (hx : StrictMono x) (h₀ : x 0= -β/2)
    (hβx : x (Fin.last n)=β/2) (F : (Fin (n+1)→Bool)→ℝ≥0∞) :
    (∫⁻ y,F (sampleP x y) ∂SKCold.physicalLoopPrior (originalCenteredClockMeasure Γ β) β)=
      ∫⁻ y,F (sampleP x y) ∂SKCold.physicalLoopPrior μ β := by
  let C := SKCold.physicalLoopEvent β
  let G (a : Fin (n+1)→Bool) := if a 0=a (Fin.last n) then F a else 0
  have h := originalCenteredClockMeasure_sample_tests prior hΓ.le n hβ.le x hx h₀ hβx G
  have hC (y : PathP) : y∈C ↔ sampleP x y 0=sampleP x y (Fin.last n) := by
    change Marked.bitP y (-β/2)=Marked.bitP y (β/2) ↔
      Marked.bitP y (x 0)=Marked.bitP y (x (Fin.last n))
    rw [h₀,hβx]
  have he (y : PathP) : G (sampleP x y)=C.indicator (fun z=>F (sampleP x z)) y := by
    by_cases hc : y∈C
    · rw [Set.indicator_of_mem hc]
      exact if_pos ((hC y).mp hc)
    · rw [Set.indicator_of_notMem hc]
      exact if_neg (fun w=>hc ((hC y).mpr w))
  simp_rw [he] at h
  dsimp only [C] at h
  simp_rw [lintegral_indicator (SKCold.physicalLoopEvent_meas β)] at h
  simp only [SKCold.physicalLoopPrior,lintegral_smul_measure,smul_eq_mul]
  rw [original_centered_loop_mass_matches_RateP prior hΓ.le hβ]
  exact congrArg (fun Z => (μ C)⁻¹*Z) h


/-- Signed real test version on the same retained finite sample list.
The physical covariance sign is not pushed through ENNReal as though
it were a positive observable. -/
theorem original_centered_closed_loop_real_sample_tests {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (n : ℕ) (x : Fin (n+1)→ℝ) (hx : StrictMono x) (h₀ : x 0= -β/2)
    (hβx : x (Fin.last n)=β/2) (F : (Fin (n+1)→Bool)→ℝ) :
    (∫ y,F (sampleP x y) ∂SKCold.physicalLoopPrior (originalCenteredClockMeasure Γ β) β)=
      ∫ y,F (sampleP x y) ∂SKCold.physicalLoopPrior μ β := by
  let U := SKCold.physicalLoopPrior (originalCenteredClockMeasure Γ β) β
  let V := SKCold.physicalLoopPrior μ β
  let hProbU : IsProbabilityMeasure U := original_centered_loop_prior_probability prior hΓ hβ
  let hProbV : IsProbabilityMeasure V := SKCold.physicalLoopPrior_probability prior hΓ hβ
  let C := ∑ a : Fin (n+1)→Bool, |F a|
  have hF : Measurable (fun y=>F (sampleP x y)) :=
    (show Measurable F from Measurable.of_discrete).comp (sampleMeas x)
  have hI (ν : Measure PathP) [IsFiniteMeasure ν] :
      Integrable (fun y=>F (sampleP x y)) ν := by
    apply (integrable_const C).mono' hF.aestronglyMeasurable
    exact ae_of_all _ (fun y=>by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (s:=Finset.univ) (fun a _=>abs_nonneg (F a)) (Finset.mem_univ _))
  change (∫ y,F (sampleP x y) ∂U)=∫ y,F (sampleP x y) ∂V
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hI U),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hI V)]
  rw [original_centered_closed_loop_sample_tests prior hΓ hβ n x hx h₀ hβx
      (fun a=>ENNReal.ofReal (F a)),
    original_centered_closed_loop_sample_tests prior hΓ hβ n x hx h₀ hβx
      (fun a=>ENNReal.ofReal (-F a))]

#print axioms original_centered_closed_loop_real_sample_tests

#print axioms originalCenteredClockMeasure_sample_tests
#print axioms original_centered_loop_prior_probability
#print axioms original_centered_closed_loop_sample_tests

end SK.PhysicalRenewal.Mehl


-- SOURCE SEGMENT SKOriginalAnchoredCircleQuadrature


noncomputable section
open Set Filter Topology MeasureTheory Marked Transfer
open scoped ENNReal Classical BigOperators
namespace SKCold

/-- This is the source's exact terminal-duplicate estimate for any
fixed recorded first point, including the physical endpoint. No new
finiteness or continuity assumption on the telegraph path is added. -/
private theorem distinctCyclicAction_meas_for_anchor {r : ℕ} (h : ℝ) (P : ℝ→ℝ) (x : Fin (r+1)→ℝ) :
    Measurable (distinctCyclicAction h P x) := by
  unfold distinctCyclicAction
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro i _
  apply Finset.measurable_sum
  intro j _
  exact measurable_const.mul ((signCoordP _).mul (signCoordP _))

/-- Bounded actual cyclic quadrature with the duplicated terminal mark
removed. The only grid-identification input is the literal inclusive
rectangular sum in the original fixed-period window. -/
theorem distinct_cyclic_mesh_ratio_limit_anchor {ν : Measure PathP} [IsProbabilityMeasure ν]
    (s : ℝ) (g : Transfer.Grid) (r : ℕ→ℕ) {β t : ℝ} (hsc : ∀ m,β=g.step m*r m)
    (x : ∀ m,Fin (r m+1)→ℝ)
    {u : ℕ→ℝ} (hu : Tendsto u atTop (𝓝 t)) (hr : ∀ᶠ m in atTop,t≤u m)
    {P : ℝ→ℝ} {B : ℝ} (hC : Continuous P) (hB : 0≤B) (hK : ∀ s,|P s|≤B)
    (hGrid : ∀ᶠ m in atTop,∀ y,
      freeMeshAction g m (β/2) P y=inclusiveCyclicAction (g.step m) P (x m) y) :
    Tendsto (fun m=>ratioP ν (fun y=>Real.exp (distinctCyclicAction (g.step m) P (x m) y))
      (fun y=>signP y s*signP y (u m))) atTop
      (𝓝 (freeResponse ν (β/2) P (fun y=>signP y s*signP y t))) := by
  let T := β/2
  let err (m : ℕ) := (β*g.step m+(g.step m)^2/2)*B
  have herr : Tendsto err atTop (𝓝 0) := by
    have he := ((g.fine.const_mul β).add ((g.fine.pow 2).div_const 2)).mul_const B
    simpa only [err,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0),zero_div,add_zero,zero_mul] using he
  have hErr : ∀ᶠ m in atTop,∀ y,
      |freeMeshAction g m T P y-distinctCyclicAction (g.step m) P (x m) y|≤err m := by
    filter_upwards [hGrid] with m hm y
    rw [hm y]
    exact cyclic_duplicate_error _ _ (hsc m) hK (x m) y
  have hA (y : PathP) : Tendsto (fun m=>distinctCyclicAction (g.step m) P (x m) y) atTop
      (𝓝 (freeAction T P y)) := by
    have h1 := boundedMeshAction_limit g T hC hB hK y
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [sub_zero] using h1.sub herr)
      (by simpa only [add_zero] using h1.add herr)
    · filter_upwards [hErr] with m hm
      have he := (abs_le.mp (hm y)).2
      linarith only [he]
    · filter_upwards [hErr] with m hm
      have he := (abs_le.mp (hm y)).1
      linarith only [he]
  have hE (y : PathP) : Tendsto (fun m=>Real.exp (distinctCyclicAction (g.step m) P (x m) y))
      atTop (𝓝 (freeWeight T P y)) := (Real.continuous_exp.tendsto _).comp (hA y)
  have hW (m : ℕ) : Measurable (fun y=>Real.exp (distinctCyclicAction (g.step m) P (x m) y)) :=
    Real.measurable_exp.comp (distinctCyclicAction_meas_for_anchor _ _ _)
  have hBd : ∀ᶠ m in atTop,∀ y, Real.exp (distinctCyclicAction (g.step m) P (x m) y)≤
      Real.exp (meshLocalCap T B+1) := by
    filter_upwards [hErr,herr.eventually (gt_mem_nhds zero_lt_one),
      g.fine.eventually (gt_mem_nhds zero_lt_one)] with m hDm hSm hHm
    intro y
    apply Real.exp_le_exp.mpr
    have hp := boundedMeshAction_cap g T hB hK hHm.le y
    have hd := (abs_le.mp (hDm y)).1
    linarith only [hd,hSm,hp,le_abs_self (freeMeshAction g m T P y)]
  have hS (y : PathP) : Tendsto (fun m=>signP y (u m)) atTop (𝓝 (signP y t)) := by
    apply tendsto_const_nhds.congr'
    exact (bitRight y hu hr).mono (fun _ hm=>by simp only [signP,hm])
  unfold freeResponse ratioP
  refine Tendsto.div ?_ ?_ (freeWeight_pos hC.measurable hK T).ne'
  · refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (meshLocalCap T B+1))
      (Eventually.of_forall fun m => ((hW m).mul ((signCoordP _).mul (signCoordP _))).aestronglyMeasurable)
      ?_ (integrable_const _) (Eventually.of_forall fun y => (hE y).mul ((hS y).const_mul _))
    exact hBd.mono fun m hm => Eventually.of_forall fun y=>by
      rw [Real.norm_eq_abs,abs_mul,abs_mul,signUnitP,signUnitP,mul_one,mul_one,
        abs_of_nonneg (Real.exp_pos _).le]
      exact hm y
  · exact tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (meshLocalCap T B+1))
      (Eventually.of_forall fun m => (hW m).aestronglyMeasurable)
      (hBd.mono fun m hm => Eventually.of_forall fun y=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]; exact hm y)
      (integrable_const _) (Eventually.of_forall hE)

end SKCold

#print axioms SKCold.distinct_cyclic_mesh_ratio_limit_anchor


-- SOURCE SEGMENT SKOriginalFiniteCenteredWindingClients


noncomputable section
open Set Filter Topology MeasureTheory Marked Transfer
open scoped ENNReal Classical BigOperators
namespace SK.PhysicalRenewal.Mehl
open SKCold SKCold.Winding SKCold.Current

/-- The source finite winding comparison when the first observer is at
the actual (closed) left endpoint rather than the arbitrary center. -/
theorem actual_left_cyclic_sample {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β h : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (hh : 0<h)
    {K : ℝ→ℝ} (hi : Integrable K) (he : Function.Even K)
    (hp : ∀ t,0≤K t) (hm : AntitoneOn K (Ici (0:ℝ)))
    (r q : ℕ) [NeZero r] (hq : r=2*q) (hb : β=h*r)
    (z : ℤ) (hzL : 0≤z) (hzR : z<(r:ℤ)) :
    spinExpect (summablePeriodAction physicalDisp (physicalDispJ Γ h K))
      (endpointParity (0:ZMod r) (project r z)) =
      ratioP (physicalLoopPrior μ β)
        (fun y=>Real.exp (distinctCyclicAction h (periodizedBath β K)
          (fun i : Fin (r+1)=>h*((i.val:ℝ)-q)) y))
        (fun y=>signP y (-β/2)*signP y (-β/2+h*(z:ℝ))) := by
  cases r with
  | zero => exact False.elim (NeZero.ne 0 rfl)
  | succ n =>
    let x (i : Fin (n+2)) := h*((i.val:ℝ)-q)
    let i : Fin (n+1) := 0
    let j : Fin (n+1) := ⟨z.toNat,by omega⟩
    have hqR : ((n+1:ℕ):ℝ)=2*q := by exact_mod_cast hq
    have hxc : regular h x := by intro a b; dsimp [x]; ring
    have hxl : x 0= -β/2 := by
      simp only [x,Fin.val_zero,Nat.cast_zero]
      rw [hb,hqR]
      ring
    have hxr : x (Fin.last (n+1))=β/2 := by
      change h*(((n+1:ℕ):ℝ)-q)=_
      rw [hb,hqR]
      ring
    have hi' : x i.castSucc= -β/2 := hxl
    have hj' : x j.castSucc= -β/2+h*(z:ℝ) := by
      have hz : ((j.val:ℕ):ℤ)=z := Int.toNat_of_nonneg hzL
      have hzr : (j.val:ℝ)=(z:ℝ) := by exact_mod_cast hz
      change h*((j.val:ℝ)-q)=_
      rw [hzr,hb,hqR]
      ring
    let E := finResidue n
    have hEi : E i=0 := by rw [finResidue_apply]; rfl
    have hEj : E j=project (n+1) z := by
      have hz : ((j.val:ℕ):ℤ)=z := Int.toNat_of_nonneg hzL
      rw [finResidue_apply]
      change (j.val:ZMod (n+1))=(z:ZMod (n+1))
      simpa only [Int.cast_natCast] using
        congrArg (fun i : ℤ => (i:ZMod (n+1))) hz
    rw [← hEi,← hEj]
    have hbn : β=h*((n:ℝ)+1) := by simpa only [Nat.cast_add,Nat.cast_one] using hb
    rw [original_cyclic_winding_samples n prior hΓ hβ hh hbn hi he hp hm hxc hxl hxr]
    simp only [E,Equiv.symm_apply_apply]
    simp_rw [←distinctCyclicAction_exact n hxc K]
    congr 1
    funext y
    change signP y (x i.castSucc)*signP y (x j.castSucc)=_
    rw [hi',hj']

/-- Finite source/physical comparison for the actual weighted ratio,
with the same distinct-cycle action and both retained readouts. -/
theorem centered_clock_weighted_cycle_sample_matches {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β h : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (n : ℕ) (x : Fin (n+1)→ℝ) (hx : StrictMono x) (h₀ : x 0= -β/2)
    (hβx : x (Fin.last n)=β/2) (P : ℝ→ℝ) (a b : Fin (n+1)) :
    ratioP (physicalLoopPrior (originalCenteredClockMeasure Γ β) β)
      (fun y=>Real.exp (distinctCyclicAction h P x y)) (fun y=>signP y (x a)*signP y (x b)) =
    ratioP (physicalLoopPrior μ β)
      (fun y=>Real.exp (distinctCyclicAction h P x y)) (fun y=>signP y (x a)*signP y (x b)) := by
  let F (z : Fin (n+1)→Bool) :=
    Real.exp ((h^2/2)*∑ i : Fin n,∑ j : Fin n,
      P (x j.castSucc-x i.castSucc)*(Marked.sg (z i.castSucc)*Marked.sg (z j.castSucc)))
  let W (z : Fin (n+1)→Bool) := F z*(Marked.sg (z a)*Marked.sg (z b))
  unfold ratioP
  change ((∫ y,W (sampleP x y) ∂physicalLoopPrior (originalCenteredClockMeasure Γ β) β)/
    (∫ y,F (sampleP x y) ∂physicalLoopPrior (originalCenteredClockMeasure Γ β) β)) =
      ((∫ y,W (sampleP x y) ∂physicalLoopPrior μ β)/(∫ y,F (sampleP x y) ∂physicalLoopPrior μ β))
  rw [original_centered_closed_loop_real_sample_tests prior hΓ hβ n x hx h₀ hβx W,
    original_centered_closed_loop_real_sample_tests prior hΓ hβ n x hx h₀ hβx F]

#print axioms actual_left_cyclic_sample
#print axioms centered_clock_weighted_cycle_sample_matches

end SK.PhysicalRenewal.Mehl


-- SOURCE SEGMENT SKOriginalCenteredLoopContinuousCovariance


noncomputable section
open Set Filter Topology MeasureTheory Marked Transfer
open scoped ENNReal Classical BigOperators

namespace SK.PhysicalRenewal.Mehl
open SKCold SKCold.Winding SKCold.Current

/-- All finite samples may now be passed to the genuine continuous
tilt. The physical observer at the left endpoint sees the same
positive-lag covariance as the source's centered observer, by exact
finite winding translation before taking the mesh limit. -/
theorem original_centered_loop_left_continuum_eq_source
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β t : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {K : ℝ→ℝ} (hC : Continuous K) (hI : Integrable K) (he : Function.Even K)
    (hp : ∀ x,0≤K x) (hm : AntitoneOn K (Ici (0:ℝ)))
    (ht : t∈Ioo 0 (β/2)) :
    freeResponse (physicalLoopPrior (originalCenteredClockMeasure Γ β) β) (β/2)
      (periodizedBath β K) (fun y=>signP y (-β/2)*signP y (-β/2+t)) =
        physicalCyclicResponse μ β K t := by
  let g := physicalPeriodGrid β hβ
  let q (m : ℕ) := m+1
  let r (m : ℕ) := 2*q m
  let X (m : ℕ) := centeredCycleGrid (q m) (g.step m)
  let z (m : ℕ) := rightSampleDisp g m t
  let u (m : ℕ) := g.step m*(z m:ℝ)
  let v (m : ℕ) := -β/2+u m
  let P := periodizedBath β K
  let V := physicalLoopPrior (originalCenteredClockMeasure Γ β) β
  let U := physicalLoopPrior μ β
  let hProbV : IsProbabilityMeasure V := original_centered_loop_prior_probability prior hΓ hβ
  let hProbU : IsProbabilityMeasure U := physicalLoopPrior_probability prior hΓ hβ
  have hsc (m : ℕ) : β=g.step m*(r m:ℝ) := physicalPeriodGrid_scale β hβ m
  have hqR (m : ℕ) : g.step m*(q m:ℝ)=β/2 := by
    rw [hsc m]
    change g.step m*(q m:ℝ)=g.step m*((2*q m:ℕ):ℝ)/2
    push_cast
    ring
  have h₀ (m : ℕ) : X m 0= -β/2 := by
    unfold X centeredCycleGrid
    simp only [Fin.val_zero,Nat.cast_zero,zero_sub,mul_neg,hqR]
    ring
  have hR (m : ℕ) : X m (Fin.last (r m))=β/2 := by
    unfold X centeredCycleGrid
    simp only [Fin.val_last]
    rw [←hqR m]
    change g.step m*(((2*q m:ℕ):ℝ)-(q m:ℝ))=g.step m*(q m:ℝ)
    push_cast
    ring
  have hX (m : ℕ) : StrictMono (X m) := by
    intro i j hij
    unfold X centeredCycleGrid
    exact mul_lt_mul_of_pos_left (sub_lt_sub_right (by exact_mod_cast hij) _) (g.pos m)
  have hu : Tendsto u atTop (𝓝 t) :=
    (timeLimit g t).congr (fun m=>(rightSampleDisp_time g m t).symm)
  have hru : ∀ᶠ m in atTop,t≤u m := by
    filter_upwards [cellEvent g t] with m h
    change t≤g.step m*(rightSampleDisp g m t:ℝ)
    rw [rightSampleDisp_time]
    exact h.2.le
  have hv : Tendsto v atTop (𝓝 (-β/2+t)) := hu.const_add _
  have hrv : ∀ᶠ m in atTop,-β/2+t≤v m := hru.mono (fun m h=>by change -β/2+t≤ -β/2+u m; linarith)
  obtain ⟨B,hB,hBK⟩ := periodizedBath_uniform_bounded hβ hI he hp hm
  have hPC : Continuous P := periodizedBath_continuous hβ hC hI he hp hm
  have hGrid : ∀ᶠ m in atTop,∀ y,
      freeMeshAction g m (β/2) P y=inclusiveCyclicAction (g.step m) P (X m) y := by
    filter_upwards [g.left.eventually (eventually_ge_atTop (β/2)),
      g.right.eventually (eventually_ge_atTop (β/2))] with m hL hR y
    rw [←hqR m] at hL hR ⊢
    have h₁ : q m≤(g.root m).val := by
      have hh := (mul_le_mul_iff_right₀ (g.pos m)).mp hL
      exact_mod_cast hh
    have h₂ : (g.root m).val+q m≤g.edges m := by
      have hh := (mul_le_mul_iff_right₀ (g.pos m)).mp hR
      have hh' : ((g.root m).val:ℝ)+q m≤g.edges m := by linarith
      exact_mod_cast hh'
    exact inclusive_cyclic_action_eq g m (q m) h₁ h₂ _ y
  have hLeft := distinct_cyclic_mesh_ratio_limit_anchor (ν:=V) (-β/2) g r hsc X hv hrv hPC hB hBK hGrid
  have hMid := distinct_cyclic_mesh_ratio_limit_anchor (ν:=U) 0 g r hsc X hu hru hPC hB hBK hGrid
  have hInside : ∀ᶠ m in atTop, u m∈Ioo 0 (β/2) := hu.eventually (Ioo_mem_nhds ht.1 ht.2)
  have hEq : (fun m=>ratioP V (fun y=>Real.exp (distinctCyclicAction (g.step m) P (X m) y))
        (fun y=>signP y (-β/2)*signP y (v m))) =ᶠ[atTop]
      (fun m=>ratioP U (fun y=>Real.exp (distinctCyclicAction (g.step m) P (X m) y))
        (fun y=>signP y 0*signP y (u m))) := by
    filter_upwards [hInside] with m hmU
    let hNeZero : NeZero (r m) := ⟨by dsimp [r,q]; omega⟩
    have hz₀ : 0≤z m := by
      have hh : 0≤(z m:ℝ) := nonneg_of_mul_nonneg_right hmU.1.le (g.pos m)
      exact_mod_cast hh
    have hzq : z m<(q m:ℤ) := by
      have hh : (z m:ℝ)<q m := (mul_lt_mul_iff_right₀ (g.pos m)).mp (hmU.2.trans_eq (hqR m).symm)
      exact_mod_cast hh
    have hzr : z m<(r m:ℤ) := by dsimp [r]; omega
    let j : Fin (r m+1) := ⟨(z m).toNat,by omega⟩
    have hj : X m j=v m := by
      have hz : ((j.val:ℕ):ℤ)=z m := Int.toNat_of_nonneg hz₀
      have hzr' : (j.val:ℝ)=(z m:ℝ) := by exact_mod_cast hz
      unfold X centeredCycleGrid v u
      rw [hzr']
      linear_combination - (hqR m)
    have hcomp := centered_clock_weighted_cycle_sample_matches (h:=g.step m) prior hΓ hβ (r m)
      (X m) (hX m) (h₀ m) (hR m) P 0 j
    rw [h₀ m,hj] at hcomp
    have hleft := actual_left_cyclic_sample prior hΓ hβ (g.pos m) hI he hp hm
      (r m) (q m) rfl (hsc m) (z m) hz₀ hzr
    have hzlow : -(q m:ℤ)≤z m := by omega
    have hcenter := actual_centered_cyclic_sample prior hΓ hβ (g.pos m) hI he hp hm
      (r m) (q m) rfl (hsc m) (z m) hzlow hzq
    exact hcomp.trans (hleft.symm.trans hcenter)
  exact tendsto_nhds_unique hLeft (hMid.congr' hEq.symm)

#print axioms original_centered_loop_left_continuum_eq_source

end SK.PhysicalRenewal.Mehl


-- SOURCE SEGMENT SKOriginalPhysicalClockBochner


noncomputable section
open Set MeasureTheory Finset Marked
open scoped ENNReal BigOperators

namespace SK.PhysicalRenewal.Mehl

theorem bounded_shape_integrable (Γ β : ℝ) (hΓ : 0≤Γ) (hβ : 0≤β)
    (s : Bool) {F : PathP→ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ y,|F y|≤M) :
    Integrable F (originalFixedSpinClockMeasure Γ β s) := by
  let hClockProb : IsProbabilityMeasure (originalFixedSpinClockMeasure Γ β s) :=
    originalFixedSpinClockMeasure_probability Γ β hΓ hβ s
  apply (integrable_const M).mono' hF.aestronglyMeasurable
  exact ae_of_all _ (fun y=>by rw [Real.norm_eq_abs]; exact hM y)

/-- Actual Bochner (signed) expectation under the checked original
physical clock, with exact Poisson normalization and absolute
summability inherited from the bona fide finite probability measure. -/
theorem original_fixed_clock_physical_hasSum (Γ β : ℝ) (hΓ : 0≤Γ) (hβ : 0≤β)
    (s : Bool) {F : PathP→ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ y,|F y|≤M) :
    HasSum (fun n => (Real.exp (-Γ*β)*Γ^n)*
        (∫ d in strictAbsoluteCalendar n β,F (physicalAbsoluteClockPath s d)))
      (∫ y,F y ∂originalFixedSpinClockMeasure Γ β s) := by
  let ν (n : ℕ) := ENNReal.ofReal (Real.exp (-Γ*β)*Γ^n) •
    ((volume : Measure (Fin n→ℝ)).restrict (strictAbsoluteCalendar n β)).map
      (physicalAbsoluteClockPath s)
  have hh : Integrable F (Measure.sum ν) := bounded_shape_integrable Γ β hΓ hβ s hF hM
  have hS := hasSum_integral_measure hh
  have ht (n : ℕ) :
      (∫ y,F y ∂ν n)=(Real.exp (-Γ*β)*Γ^n)*
        (∫ d in strictAbsoluteCalendar n β,F (physicalAbsoluteClockPath s d)) := by
    unfold ν
    rw [integral_smul_measure,ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le
      (pow_nonneg hΓ n)),integral_map (physicalAbsoluteClockPath_measurable n s).aemeasurable
      hF.aestronglyMeasurable]
    rfl
  simp_rw [ht] at hS
  exact hS

theorem original_fair_clock_physical_integral (Γ β : ℝ) (hΓ : 0≤Γ) (hβ : 0≤β)
    {F : PathP→ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ y,|F y|≤M) :
    (∫ y,F y ∂originalFairClockMeasure Γ β) =
      ((1/2)*Real.exp (-Γ*β))*
        ∑' n,Γ^n*∑ s : Bool,∫ d in strictAbsoluteCalendar n β,F (physicalAbsoluteClockPath s d) := by
  have h₀ := original_fixed_clock_physical_hasSum Γ β hΓ hβ false hF hM
  have h₁ := original_fixed_clock_physical_hasSum Γ β hΓ hβ true hF hM
  have hA := h₀.add h₁
  have he (n : ℕ) :
      ((fun n => (Real.exp (-Γ*β)*Γ^n)*
          (∫ d in strictAbsoluteCalendar n β,F (physicalAbsoluteClockPath false d))) +
        (fun n => (Real.exp (-Γ*β)*Γ^n)*
          (∫ d in strictAbsoluteCalendar n β,F (physicalAbsoluteClockPath true d)))) n =
        Real.exp (-Γ*β)*
          (Γ^n*∑ s : Bool,∫ d in strictAbsoluteCalendar n β,F (physicalAbsoluteClockPath s d)) := by
    simp only [Pi.add_apply,Fintype.sum_bool]
    ring
  have hA' := hA.congr_fun (fun n => (he n).symm)
  rw [originalFairClockMeasure,integral_smul_measure,integral_add_measure
    (bounded_shape_integrable Γ β hΓ hβ false hF hM)
    (bounded_shape_integrable Γ β hΓ hβ true hF hM),
    ←hA'.tsum_eq,tsum_mul_left]
  have hc : ((2:ℝ≥0∞)⁻¹).toReal=(1/2:ℝ) := by norm_num
  rw [hc]
  change (1/2:ℝ)*(Real.exp (-Γ*β)*_)=_
  ring

/-- The exact nested two-interval Hamiltonian calendar is the two
ordinary absolute ordered simplices, for every continuous source test.
No partition matching across external Markov clocks is needed here. -/
theorem twoSlabCalendarIntegral_eq_absolute_simplices (p q : ℕ)
    {τ r : ℝ} (hτ : 0≤τ) (hr : 0≤r)
    {F : (Fin (p+1)→ℝ)→(Fin (q+1)→ℝ)→ℝ}
    (hF : Continuous (Function.uncurry F)) :
    twoSlabCalendarIntegral p q τ r F =
      ∫ x in strictAbsoluteCalendar p τ,∫ y in strictAbsoluteCalendar q r,
        F (absoluteCalendarGaps p τ x) (absoluteCalendarGaps q r y) := by
  have hC : Continuous (fun d => gapCalendarIntegral q r (F d)) :=
    continuous_gapCalendarIntegral q hF continuous_const
  unfold twoSlabCalendarIntegral
  rw [gapCalendarIntegral_eq_absolute_simplex p hτ hC]
  have hJ (x : Fin p→ℝ) :
      gapCalendarIntegral q r (F (absoluteCalendarGaps p τ x)) =
        ∫ y in strictAbsoluteCalendar q r,F (absoluteCalendarGaps p τ x) (absoluteCalendarGaps q r y) :=
    gapCalendarIntegral_eq_absolute_simplex q hr (hF.comp (continuous_const.prodMk continuous_id))
  simp_rw [hJ]

#print axioms original_fair_clock_physical_integral
#print axioms twoSlabCalendarIntegral_eq_absolute_simplices

end SK.PhysicalRenewal.Mehl


-- SOURCE SEGMENT SKOriginalClockCutBochnerLaw


noncomputable section
open Set MeasureTheory Finset Marked
open scoped ENNReal BigOperators

namespace SK.PhysicalRenewal.Mehl

/-- Direct law of the same original physical clock expressed as a
superposition of actual cut count cells. Each term is the jointly
translated product of the two true physical time simplices. -/
def originalFixedSpinClockCutSummand (Γ β τ : ℝ) (s : Bool) (w : ℕ×ℕ) :
    Measure PathP :=
  (ENNReal.ofReal (Real.exp (-Γ*τ)*Γ^w.1)*
      ENNReal.ofReal (Real.exp (-Γ*(β-τ))*Γ^w.2)) •
    ((((volume : Measure (Fin w.1→ℝ)).restrict (strictAbsoluteCalendar w.1 τ)).prod
      ((volume : Measure (Fin w.2→ℝ)).restrict (strictAbsoluteCalendar w.2 (β-τ)))).map
        (fun d=>physicalAbsoluteClockPath s (joinedPhysicalCutClock w.1 w.2 τ d)))

/-- Equality of actual count-mixture measures, not merely a positive
test formalism. This makes the signed genuine response movable through
the exact same two physical clock pieces. -/
theorem originalFixedSpinClockMeasure_eq_cut_sum (Γ β τ : ℝ) (hΓ : 0≤Γ)
    (hτ : 0≤τ) (hτβ : τ≤β) (s : Bool) :
    originalFixedSpinClockMeasure Γ β s =
      Measure.sum (originalFixedSpinClockCutSummand Γ β τ s) := by
  ext S hS
  let F : PathP→ℝ≥0∞ := S.indicator (fun _=>1)
  have hF : Measurable F := measurable_const.indicator hS
  have hMeas (n : ℕ) : Measurable (fun d : Fin n→ℝ => F (physicalAbsoluteClockPath s d)) :=
    hF.comp (physicalAbsoluteClockPath_measurable n s)
  have h := originalFixedSpinClockMeasure_lintegral Γ β s F hF
  rw [normalized_physical_clock_cut Γ β τ hΓ hτ hτβ _ hMeas] at h
  have he :
      (∫⁻ y,F y ∂Measure.sum (originalFixedSpinClockCutSummand Γ β τ s)) =
        ∫⁻ y,F y ∂originalFixedSpinClockMeasure Γ β s := by
    rw [lintegral_sum_measure,h]
    apply tsum_congr
    intro w
    unfold originalFixedSpinClockCutSummand
    have hm : Measurable (fun d : (Fin w.1→ℝ)×(Fin w.2→ℝ) =>
        physicalAbsoluteClockPath s (joinedPhysicalCutClock w.1 w.2 τ d)) :=
      (physicalAbsoluteClockPath_measurable (w.1+w.2) s).comp
        (joinedPhysicalCutClock_preserves_restricted w.1 w.2 hτ hτβ).measurable
    rw [lintegral_smul_measure,lintegral_map hF hm]
    rfl
  unfold F at he
  simp only [lintegral_indicator hS,lintegral_const,one_mul,Measure.restrict_apply_univ] at he
  exact he.symm

/-- Exact signed two-slab expectation with absolute summability. It is
obtained from the preceding measure identity, never by rearranging a
conditionally convergent spin correlation expansion. -/
theorem original_fixed_clock_cut_physical_hasSum (Γ β τ : ℝ) (hΓ : 0≤Γ)
    (hτ : 0≤τ) (hτβ : τ≤β) (s : Bool)
    {F : PathP→ℝ} (hF : Measurable F) {M : ℝ} (hM : ∀ y,|F y|≤M) :
    HasSum (fun w : ℕ×ℕ =>
      ((Real.exp (-Γ*τ)*Γ^w.1)*(Real.exp (-Γ*(β-τ))*Γ^w.2))*
        (∫ v, F (physicalAbsoluteClockPath s (joinedPhysicalCutClock w.1 w.2 τ v))
          ∂(((volume : Measure (Fin w.1→ℝ)).restrict (strictAbsoluteCalendar w.1 τ)).prod
              ((volume : Measure (Fin w.2→ℝ)).restrict (strictAbsoluteCalendar w.2 (β-τ))))))
      (∫ y,F y ∂originalFixedSpinClockMeasure Γ β s) := by
  have hβ : 0≤β := hτ.trans hτβ
  let hClockProb : IsProbabilityMeasure (originalFixedSpinClockMeasure Γ β s) :=
    originalFixedSpinClockMeasure_probability Γ β hΓ hβ s
  have hB : Integrable F (originalFixedSpinClockMeasure Γ β s) := by
    apply (integrable_const M).mono' hF.aestronglyMeasurable
    exact ae_of_all _ (fun y => by rw [Real.norm_eq_abs]; exact hM y)
  rw [originalFixedSpinClockMeasure_eq_cut_sum Γ β τ hΓ hτ hτβ s] at hB ⊢
  have hS := hasSum_integral_measure hB
  have he (w : ℕ×ℕ) :
      (∫ y,F y ∂originalFixedSpinClockCutSummand Γ β τ s w) =
        ((Real.exp (-Γ*τ)*Γ^w.1)*(Real.exp (-Γ*(β-τ))*Γ^w.2))*
          (∫ v,F (physicalAbsoluteClockPath s (joinedPhysicalCutClock w.1 w.2 τ v))
            ∂(((volume : Measure (Fin w.1→ℝ)).restrict (strictAbsoluteCalendar w.1 τ)).prod
                ((volume : Measure (Fin w.2→ℝ)).restrict (strictAbsoluteCalendar w.2 (β-τ))))) := by
    unfold originalFixedSpinClockCutSummand
    have hm : Measurable (fun d : (Fin w.1→ℝ)×(Fin w.2→ℝ) =>
        physicalAbsoluteClockPath s (joinedPhysicalCutClock w.1 w.2 τ d)) :=
      (physicalAbsoluteClockPath_measurable (w.1+w.2) s).comp
        (joinedPhysicalCutClock_preserves_restricted w.1 w.2 hτ hτβ).measurable
    rw [integral_smul_measure,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (pow_nonneg hΓ _)),
      ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (pow_nonneg hΓ _)),
      integral_map hm.aemeasurable hF.aestronglyMeasurable,smul_eq_mul]
  simp_rw [he] at hS
  exact hS

#print axioms originalFixedSpinClockMeasure_eq_cut_sum
#print axioms original_fixed_clock_cut_physical_hasSum

end SK.PhysicalRenewal.Mehl


-- SOURCE SEGMENT SKOriginalClockTiltDefinitions


noncomputable section
open Set MeasureTheory Filter Finset Marked
open scoped ENNReal BigOperators

namespace SK.PhysicalRenewal.Mehl

def originalPhysicalLoopEvent (β : ℝ) : Set PathP :=
  {y | bitP y 0=bitP y β}

theorem originalPhysicalLoopEvent_measurable (β : ℝ) :
    MeasurableSet (originalPhysicalLoopEvent β) :=
  measurableSet_eq_fun (bitMeas 0) (bitMeas β)

def originalPhysicalLoopWeight (β : ℝ) (K : ℝ→ℝ) (y : PathP) : ℝ :=
  (originalPhysicalLoopEvent β).indicator (fun z=>Real.exp (originalUncenteredSpinAction β K z)) y

def originalPhysicalLoopSignedWeight (β : ℝ) (K : ℝ→ℝ) (t : ℝ) (y : PathP) : ℝ :=
  originalPhysicalLoopWeight β K y*(signP y 0*signP y t)

theorem originalUncenteredSpinAction_measurable (β : ℝ) {K : ℝ→ℝ} (hK : Measurable K) :
    Measurable (originalUncenteredSpinAction β K) := by
  have hm := SKCold.measuredSampleAction_meas (τ:=SKCold.patchTime 0 β)
    (K:=fun x=>K (-x)) (S:=signP) (hK.comp measurable_neg) (signJointP proofGridP)
  have he : SKCold.measuredSampleAction (SKCold.patchTime 0 β) (fun x=>K (-x)) signP =
      originalUncenteredSpinAction β K := by
    funext y
    unfold SKCold.measuredSampleAction SKCold.patchTime originalUncenteredSpinAction
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun w => by simp only [neg_sub]
  rw [he] at hm
  exact hm

theorem originalPhysicalLoopWeight_measurable (β : ℝ) {K : ℝ→ℝ} (hK : Measurable K) :
    Measurable (originalPhysicalLoopWeight β K) :=
  (Real.measurable_exp.comp (originalUncenteredSpinAction_measurable β hK)).indicator
    (originalPhysicalLoopEvent_measurable β)

theorem originalPhysicalLoopSignedWeight_measurable (β : ℝ) {K : ℝ→ℝ} (hK : Measurable K) (t : ℝ) :
    Measurable (originalPhysicalLoopSignedWeight β K t) :=
  (originalPhysicalLoopWeight_measurable β hK).mul ((signCoordP 0).mul (signCoordP t))

theorem originalUncenteredSpinAction_bound (β : ℝ) {K : ℝ→ℝ} {B : ℝ}
    (hB : ∀ t,|K t|≤B) (y : PathP) :
    |originalUncenteredSpinAction β K y| ≤
      B*((SKCold.patchTime 0 β).prod (SKCold.patchTime 0 β)).real univ/2 := by
  unfold originalUncenteredSpinAction
  rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [←Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (ae_of_all _ (fun w=>by
    simpa only [Real.norm_eq_abs,abs_mul,signUnitP,one_mul,mul_one] using hB (w.2-w.1)))

theorem originalPhysicalLoopWeight_bound (β : ℝ) {K : ℝ→ℝ} {B : ℝ}
    (hB : ∀ t,|K t|≤B) (y : PathP) :
    |originalPhysicalLoopWeight β K y| ≤
      Real.exp (B*((SKCold.patchTime 0 β).prod (SKCold.patchTime 0 β)).real univ/2) := by
  unfold originalPhysicalLoopWeight
  by_cases hp : y∈originalPhysicalLoopEvent β
  · rw [Set.indicator_of_mem hp,abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (originalUncenteredSpinAction_bound β hB y))
  · rw [Set.indicator_of_notMem hp,abs_zero]
    exact (Real.exp_pos _).le

theorem originalPhysicalLoopSignedWeight_bound (β : ℝ) {K : ℝ→ℝ} {B : ℝ}
    (hB : ∀ t,|K t|≤B) (t : ℝ) (y : PathP) :
    |originalPhysicalLoopSignedWeight β K t y| ≤
      Real.exp (B*((SKCold.patchTime 0 β).prod (SKCold.patchTime 0 β)).real univ/2) := by
  unfold originalPhysicalLoopSignedWeight
  rw [abs_mul,abs_mul,signUnitP,signUnitP,one_mul,mul_one]
  exact originalPhysicalLoopWeight_bound β hB y

end SK.PhysicalRenewal.Mehl


-- SOURCE SEGMENT SKOriginalUnmarkedTiltTrace


noncomputable section
open Set MeasureTheory Finset Marked
open scoped ENNReal BigOperators

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J]

theorem physical_periodized_bare_uniform {Ω : J→ℝ} (hΩ : ∀l,0<Ω l)
    (g : J→ℝ) {β : ℝ} (hβ : 0<β) :
    ∃ B : ℝ,0≤B ∧ ∀ t,|SKCold.Winding.periodizedBath β (originalBareTime Ω g) t|≤B :=
  SKCold.Winding.periodizedBath_uniform_bounded hβ (original_bare_time_integrable hΩ g)
    (original_bare_time_even Ω g) (original_bare_time_nonneg Ω g)
    (original_bare_time_antitone hΩ g)

theorem extendedPhysicalClock_sum {n : ℕ} (d : Fin (n+1)→ℝ) (hd : ∀i,0<d i) :
    orderedClockSum (fun k=>(extendPositiveClock d hd k:ℝ)) n=∑ i,d i := by
  unfold orderedClockSum
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  have hi := Finset.mem_range.mp hk
  simpa only [dif_pos hi] using extendPositiveClock_apply d hd (⟨k,hi⟩ : Fin (n+1))

/-- The exact old original full unmarked partition equals the true
continuous loop weight average with just the explicit physical
oscillator and Poisson normalization scalar. -/
theorem original_unmarked_partition_eq_continuous_loop_weight {Ω : J→ℝ}
    (hΩ : ∀l,0<Ω l) (Γ : ℝ) (hΓ : 0≤Γ) (g : J→ℝ) {β : ℝ} (hβ : 0<β) :
    let K := SKCold.Winding.periodizedBath β (originalBareTime Ω g)
    (∑' n,gapCalendarIntegral n β (closedPhysicalGapCoefficient hΩ Γ g n)) =
      (2*Real.exp (Γ*β)*originalCommonRingNormalizer Ω β)*
        (∫ y,originalPhysicalLoopWeight β K y ∂originalFairClockMeasure Γ β) := by
  intro K
  obtain ⟨B,_,hBK⟩ := physical_periodized_bare_uniform hΩ g hβ
  have hK : Continuous K := by
    rw [show K=originalFoldedBath Ω g β from periodized_original_bare_time hΩ g hβ]
    exact original_foldedBath_continuous hΩ g hβ
  have hF := original_fair_clock_physical_integral Γ β hΓ hβ.le
    (originalPhysicalLoopWeight_measurable β hK.measurable)
    (originalPhysicalLoopWeight_bound β hBK)
  rw [hF]
  let C := originalCommonRingNormalizer Ω β
  let T (n : ℕ) (s : Bool) := ∫ d in strictAbsoluteCalendar n β,
    originalPhysicalLoopWeight β K (physicalAbsoluteClockPath s d)
  have hN : (2*Real.exp (Γ*β)*C)*((1/2)*Real.exp (-Γ*β))=C := by
    have he : Real.exp (Γ*β)*Real.exp (-Γ*β)=1 := by
      rw [←Real.exp_add,show Γ*β+ -Γ*β=0 by ring,Real.exp_zero]
    calc
      _ = C*(Real.exp (Γ*β)*Real.exp (-Γ*β)) := by ring
      _ = _ := by rw [he,mul_one]
  change _=(2*Real.exp (Γ*β)*C)*(((1/2)*Real.exp (-Γ*β))*
    (∑' n,Γ^n*∑ s : Bool,T n s))
  rw [←mul_assoc,hN,←tsum_mul_left]
  apply tsum_congr
  intro n
  let G (s : Bool) (d : Fin (n+1)→ℝ) :=
    Real.exp (commonPhysicalSpinCalendarAction K d (fun i=>spinAfter s i))
  let Q (d : Fin (n+1)→ℝ) := if Even n then (Γ^n*C)*∑ s : Bool,G s d else 0
  have hG (s : Bool) : Continuous (G s) :=
    Real.continuous_exp.comp (commonPhysicalSpinCalendarAction_continuous hK _)
  have hQ : Continuous Q := by
    unfold Q
    split
    · exact continuous_const.mul (continuous_finsetSum _ (fun s _=>hG s))
    · exact continuous_const
  have hPos (d : Fin (n+1)→ℝ) (hd : ∀ i,0<d i) (hs : (∑ i,d i)=β) :
      closedPhysicalGapCoefficient hΩ Γ g n d=Q d := by
    have h := original_closedGap_coefficient_common_ring hΩ Γ g n d hd
    dsimp only at h
    rw [extendedPhysicalClock_sum d hd,hs] at h
    have hX : (fun i : Fin (n+1)=>(extendPositiveClock d hd i:ℝ))=d :=
      funext (extendPositiveClock_apply d hd)
    rw [hX] at h
    exact h
  rw [gapCalendarIntegral_congr_positive n hβ hPos,gapCalendarIntegral_eq_absolute_simplex n hβ.le hQ]
  have hpoint (d : Fin n→ℝ) (hd : d∈strictAbsoluteCalendar n β) (s : Bool) :
      originalPhysicalLoopWeight β K (physicalAbsoluteClockPath s d) =
        if Even n then G s (absoluteCalendarGaps n β d) else 0 := by
    have he : physicalAbsoluteClockPath s d∈originalPhysicalLoopEvent β ↔ Even n := by
      change bitP (physicalAbsoluteClockPath s d) 0=bitP (physicalAbsoluteClockPath s d) β ↔ _
      rw [physicalAbsoluteClockPath_initial s d hd,physicalAbsoluteClockPath_final s d hd]
      exact exact_spin_calendar_closes_iff_even s n
    by_cases hp : Even n
    · rw [originalPhysicalLoopWeight,Set.indicator_of_mem (he.mpr hp),if_pos hp,
        ←original_absolute_clock_action_eq_continuous hβ hd s hK.measurable hBK]
    · rw [originalPhysicalLoopWeight,Set.indicator_of_notMem (fun h=>hp (he.mp h)),if_neg hp]
  have hS (s : Bool) : T n s =
      if Even n then ∫ d in strictAbsoluteCalendar n β,G s (absoluteCalendarGaps n β d) else 0 := by
    unfold T
    rw [integral_congr_ae ((ae_restrict_mem (strictAbsoluteCalendar_measurable n β)).mono
      (fun d hd=>hpoint d hd s))]
    split_ifs <;> simp
  change (∫ d in strictAbsoluteCalendar n β,Q (absoluteCalendarGaps n β d))=
    C*(Γ^n*∑ s : Bool,T n s)
  by_cases hn : Even n
  · simp only [Q,hS,if_pos hn]
    rw [integral_const_mul]
    have hGi (s : Bool) : Integrable (fun d => G s (absoluteCalendarGaps n β d))
        ((volume : Measure (Fin n→ℝ)).restrict (strictAbsoluteCalendar n β)) := by
      have hCont : Continuous (fun x : Fin n→ℝ => G s (absoluteCalendarGaps n β x)) :=
        (hG s).comp ((absoluteCalendarGaps_continuous n).comp
          (continuous_const.prodMk continuous_id))
      exact (hCont.continuousOn.integrableOn_compact
        (isCompact_Icc (a:=(fun _ : Fin n=>(0:ℝ))) (b:=fun _=>β))).mono_set
          (fun _ h=>strictAbsoluteCalendar_mem_closed_box n h)
    rw [integral_finsetSum _ (fun s _ => hGi s)]
    ring
  · simp [hS,hn,Q]

#print axioms original_unmarked_partition_eq_continuous_loop_weight

end SK.PhysicalRenewal.Mehl


-- SOURCE SEGMENT SKOriginalMarkedTiltTrace


noncomputable section
open Set MeasureTheory Finset Marked
open scoped ENNReal BigOperators

namespace SK.PhysicalRenewal.Mehl

variable {J : Type*} [Fintype J]

private def joinedGaps {p q : ℕ} (d : Fin (p+1)→ℝ) (e : Fin (q+1)→ℝ) : Fin (p+1+q+1)→ℝ :=
  appendAbsoluteClock (p+1) (q+1) (d,e)

private theorem joinedGaps_continuous (p q : ℕ) :
    Continuous (Function.uncurry (@joinedGaps p q)) := by
  apply continuous_pi
  intro i
  refine Fin.addCases (m:=p+1) (n:=q+1) (motive:=fun i=>Continuous (fun w : (Fin (p+1)→ℝ)×(Fin (q+1)→ℝ) =>
    joinedGaps w.1 w.2 i)) (fun j=>?_) (fun j=>?_) i
  · simp only [joinedGaps,appendAbsoluteClock_start]
    exact (continuous_apply j).comp continuous_fst
  · simp only [joinedGaps,appendAbsoluteClock_tail]
    exact (continuous_apply j).comp continuous_snd

private def joinedSpinShape (p q : ℕ) (s : Bool) : Fin (p+1+q+1)→Bool :=
  fun i=>twoSlabLengths (spinAfter s) (spinAfter (spinAfter s p)) p i

private theorem joinedGaps_eq_from_natural {p q : ℕ} (d e : ℕ→ℝ) :
    (fun i : Fin (p+1+q+1)=>twoSlabLengths d e p i)=
      joinedGaps (fun i=>d i) (fun i=>e i) := by
  funext i
  refine Fin.addCases (m:=p+1) (n:=q+1) (motive:=fun i=>twoSlabLengths d e p i=joinedGaps (fun j=>d j) (fun j=>e j) i)
    (fun j=>?_) (fun j=>?_) i
  · rw [joinedGaps,appendAbsoluteClock_start]
    simp only [twoSlabLengths,Fin.val_castAdd,if_pos (Nat.lt_succ_iff.mp j.isLt)]
  · rw [joinedGaps,appendAbsoluteClock_tail]
    have h : ¬p+1+j.val≤p := by omega
    simp only [twoSlabLengths,Fin.val_natAdd,if_neg h,show p+1+j.val-(p+1)=j.val by omega]

private theorem joined_calendar_mark_bits {p q : ℕ} {τ r : ℝ}
    (hτ : 0≤τ) (hr : 0≤r)
    {d : Fin p→ℝ} {e : Fin q→ℝ}
    (hd : d∈strictAbsoluteCalendar p τ) (he : e∈strictAbsoluteCalendar q r)
    (s : Bool) :
    let Y := physicalAbsoluteClockPath s (joinedPhysicalCutClock p q τ (d,e))
    bitP Y 0=s ∧ bitP Y τ=spinAfter s p ∧ bitP Y (τ+r)=spinAfter s (p+q) := by
  intro Y
  have hl (i : Fin p) : d i<τ := (((strictAbsoluteCalendar_iff p τ d).mp hd).1 i).2
  have hr' (i : Fin q) : 0<e i := (((strictAbsoluteCalendar_iff q r e).mp he).1 i).1
  constructor
  · change physicalClockSpinAt s (joinedPhysicalCutClock p q τ (d,e)) 0=s
    rw [physicalClockSpinAt_join_before hτ (d,e) hr' s]
    exact physicalAbsoluteClockPath_initial s d hd
  constructor
  · change physicalClockSpinAt s (joinedPhysicalCutClock p q τ (d,e)) τ=spinAfter s p
    rw [physicalClockSpinAt_join_before le_rfl (d,e) hr' s]
    exact physicalAbsoluteClockPath_final s d hd
  · change physicalClockSpinAt s (joinedPhysicalCutClock p q τ (d,e)) (τ+r)=spinAfter s (p+q)
    rw [physicalClockSpinAt_join_after (le_add_of_nonneg_right hr) (d,e) hl s,add_sub_cancel_left]
    exact (physicalAbsoluteClockPath_final (spinAfter s p) e he).trans (spinAfter_join_exact s p q)

/-- Exact original marked numerator equals the signed expectations of
the physically constructed closed clock under the full continuous
winding action, with the same scalar as the unmarked normalizer. -/
theorem original_two_spin_raw_eq_continuous_loop {Ω : J→ℝ} (hΩ : ∀l,0<Ω l)
    (Γ : ℝ) (hΓ : 0≤Γ) (g : J→ℝ) {τ r : ℝ} (hτ : 0<τ) (hr : 0<r) :
    let β := τ+r
    let K := SKCold.Winding.periodizedBath β (originalBareTime Ω g)
    actualPhysicalTwoSpinRaw hΩ Γ g τ r =
      (2*Real.exp (Γ*β)*originalCommonRingNormalizer Ω β)*
        (∫ y,originalPhysicalLoopSignedWeight β K τ y ∂originalFairClockMeasure Γ β) := by
  intro β K
  have hβ : 0<β := add_pos hτ hr
  obtain ⟨B,_,hBK⟩ := physical_periodized_bare_uniform hΩ g hβ
  have hK : Continuous K := by
    rw [show K=originalFoldedBath Ω g β from periodized_original_bare_time hΩ g hβ]
    exact original_foldedBath_continuous hΩ g hβ
  let F := originalPhysicalLoopSignedWeight β K τ
  have hFm : Measurable F := originalPhysicalLoopSignedWeight_measurable β hK.measurable τ
  have hFb := originalPhysicalLoopSignedWeight_bound β hBK τ
  let C := originalCommonRingNormalizer Ω β
  let T (s : Bool) (w : ℕ×ℕ) := ∫ z,F (physicalAbsoluteClockPath s
      (joinedPhysicalCutClock w.1 w.2 τ z))
    ∂(((volume : Measure (Fin w.1→ℝ)).restrict (strictAbsoluteCalendar w.1 τ)).prod
      ((volume : Measure (Fin w.2→ℝ)).restrict (strictAbsoluteCalendar w.2 r)))
  have hTerm (p q : ℕ) :
      twoSlabCalendarIntegral p q τ r (originalTwoSlabPhysicalCoefficient hΩ Γ g p q) =
        (Γ^(p+q)*C)*(T false (p,q)+T true (p,q)) := by
    let G (s : Bool) (d : Fin (p+1)→ℝ) (e : Fin (q+1)→ℝ) :=
      Real.exp (commonPhysicalSpinCalendarAction K (joinedGaps d e) (joinedSpinShape p q s))
    let S (s : Bool) := physicalSpinSign s*physicalSpinSign (spinAfter s p)
    let Q (d : Fin (p+1)→ℝ) (e : Fin (q+1)→ℝ) :=
      if Even (p+q) then (Γ^(p+q)*C)*∑ s : Bool,S s*G s d e else 0
    have hG (s : Bool) : Continuous (Function.uncurry (G s)) :=
      Real.continuous_exp.comp ((commonPhysicalSpinCalendarAction_continuous hK _).comp
        (joinedGaps_continuous p q))
    have hQ : Continuous (Function.uncurry Q) := by
      unfold Function.uncurry Q
      split
      · apply continuous_const.mul
        exact continuous_finsetSum _ (fun s _=>continuous_const.mul (hG s))
      · exact continuous_const
    have hpos (d : Fin (p+1)→ℝ) (e : Fin (q+1)→ℝ) (hd : ∀i,0<d i) (he : ∀i,0<e i)
        (hsd : (∑ i,d i)=τ) (hse : (∑ i,e i)=r) :
        originalTwoSlabPhysicalCoefficient hΩ Γ g p q d e=Q d e := by
      have h :=
        original_twoSlab_exact_folded_spin_weight hΩ Γ g p q d e hd he
      dsimp only at h
      rw [extendedPhysicalClock_sum d hd,extendedPhysicalClock_sum e he,hsd,hse] at h
      have hd' : (fun i : Fin (p+1)=>(extendPositiveClock d hd i:ℝ))=d :=
        funext (extendPositiveClock_apply d hd)
      have he' : (fun i : Fin (q+1)=>(extendPositiveClock e he i:ℝ))=e :=
        funext (extendPositiveClock_apply e he)
      rw [joinedGaps_eq_from_natural,hd',he'] at h
      unfold Q G S joinedSpinShape
      by_cases hx : Even (p+q)
      · simpa only [if_pos hx,C,K,β] using h
      · simpa only [if_neg hx,Finset.sum_const_zero,mul_zero] using h
    have hCalendar :
        twoSlabCalendarIntegral p q τ r (originalTwoSlabPhysicalCoefficient hΩ Γ g p q) =
          twoSlabCalendarIntegral p q τ r Q := by
      unfold twoSlabCalendarIntegral
      apply gapCalendarIntegral_congr_positive p hτ
      intro d hd hsd
      apply gapCalendarIntegral_congr_positive q hr
      intro e he hse
      exact hpos d e hd he hsd hse
    rw [hCalendar,twoSlabCalendarIntegral_eq_absolute_simplices p q hτ.le hr.le hQ]
    let Ap := (volume : Measure (Fin p→ℝ)).restrict (strictAbsoluteCalendar p τ)
    let Bq := (volume : Measure (Fin q→ℝ)).restrict (strictAbsoluteCalendar q r)
    let P (d : Fin p→ℝ) (e : Fin q→ℝ) (s : Bool) :=
      F (physicalAbsoluteClockPath s (joinedPhysicalCutClock p q τ (d,e)))
    have hPoint (d : Fin p→ℝ) (e : Fin q→ℝ) (hd : d∈strictAbsoluteCalendar p τ)
        (he : e∈strictAbsoluteCalendar q r) :
        Q (absoluteCalendarGaps p τ d) (absoluteCalendarGaps q r e) =
          (Γ^(p+q)*C)*(P d e false+P d e true) := by
      have hF (s : Bool) :
          P d e s=if Even (p+q) then S s*G s (absoluteCalendarGaps p τ d)
            (absoluteCalendarGaps q r e) else 0 := by
        let Y := physicalAbsoluteClockPath s (joinedPhysicalCutClock p q τ (d,e))
        obtain ⟨h0,ht,hβ'⟩ := joined_calendar_mark_bits hτ.le hr.le hd he s
        have hL : Y∈originalPhysicalLoopEvent β ↔ Even (p+q) := by
          change bitP Y 0=bitP Y (τ+r) ↔ _
          rw [h0,hβ']
          exact exact_spin_calendar_closes_iff_even s (p+q)
        by_cases hc : Even (p+q)
        · rw [if_pos hc]
          change (originalPhysicalLoopEvent β).indicator
            (fun y=>Real.exp (originalUncenteredSpinAction β K y)) Y*(signP Y 0*signP Y τ)=_
          rw [Set.indicator_of_mem (hL.mpr hc)]
          have hAction := original_joined_spin_path_action_exact hτ hr hd he s hK.measurable hBK
          dsimp only at hAction
          rw [joinedGaps_eq_from_natural] at hAction
          have hd' : (fun i : Fin (p+1)=>extendRealCalendar (absoluteCalendarGaps p τ d) i)=
              absoluteCalendarGaps p τ d := funext (extendRealCalendar_on _)
          have he' : (fun i : Fin (q+1)=>extendRealCalendar (absoluteCalendarGaps q r e) i)=
              absoluteCalendarGaps q r e := funext (extendRealCalendar_on _)
          rw [hd',he'] at hAction
          rw [←hAction]
          change _*(Marked.sg (bitP Y 0)*Marked.sg (bitP Y τ))=_
          rw [h0,ht,←physical_spin_sign_product_eq_source]
          unfold S G joinedSpinShape
          ring
        · change (originalPhysicalLoopEvent β).indicator
            (fun y=>Real.exp (originalUncenteredSpinAction β K y)) Y*(signP Y 0*signP Y τ)=_
          rw [if_neg hc,Set.indicator_of_notMem (fun hy=>hc (hL.mp hy)),zero_mul]
      simp only [Q,hF]
      split_ifs
      · simp only [Fintype.sum_bool]
        ring
      · simp
    have hFprod (s : Bool) : Integrable (fun w : (Fin p→ℝ)×(Fin q→ℝ) => P w.1 w.2 s)
        (Ap.prod Bq) := by
      have hM : Measurable (fun w : (Fin p→ℝ)×(Fin q→ℝ) => P w.1 w.2 s) :=
        hFm.comp ((physicalAbsoluteClockPath_measurable (p+q) s).comp
          (joinedPhysicalCutClock_preserves_restricted p q hτ.le
            (le_add_of_nonneg_right hr.le)).measurable)
      have hApFinite : IsFiniteMeasure Ap := by
        apply isFiniteMeasure_restrict.mpr
        rw [strictAbsoluteCalendar_measure p hτ.le]
        exact ENNReal.ofReal_ne_top
      have hBqFinite : IsFiniteMeasure Bq := by
        apply isFiniteMeasure_restrict.mpr
        rw [strictAbsoluteCalendar_measure q hr.le]
        exact ENNReal.ofReal_ne_top
      exact (integrable_const _).mono' hM.aestronglyMeasurable
        (ae_of_all _ (fun _=>by rw [Real.norm_eq_abs]; exact hFb _))
    have hSwap : (∫ w,(Γ^(p+q)*C)*(P w.1 w.2 false+P w.1 w.2 true) ∂Ap.prod Bq) =
        (Γ^(p+q)*C)*(T false (p,q)+T true (p,q)) := by
      rw [integral_const_mul,integral_add (hFprod false) (hFprod true)]
    have hProdI : Integrable
        (fun w : (Fin p→ℝ)×(Fin q→ℝ) => (Γ^(p+q)*C)*(P w.1 w.2 false+P w.1 w.2 true))
        (Ap.prod Bq) := ((hFprod false).add (hFprod true)).const_mul _
    rw [←hSwap,integral_prod _ hProdI]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (strictAbsoluteCalendar_measurable p τ)] with d hd
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (strictAbsoluteCalendar_measurable q r)] with e he
    exact hPoint d e hd he
  have h0 := original_fixed_clock_cut_physical_hasSum Γ β τ hΓ hτ.le
    (show τ≤β by dsimp [β]; linarith) false hFm hFb
  have h1 := original_fixed_clock_cut_physical_hasSum Γ β τ hΓ hτ.le
    (show τ≤β by dsimp [β]; linarith) true hFm hFb
  have hS := (h0.add h1).mul_left (Real.exp (Γ*β)*C)
  have hF0 := bounded_shape_integrable Γ β hΓ hβ.le false hFm hFb
  have hF1 := bounded_shape_integrable Γ β hΓ hβ.le true hFm hFb
  have htr (w : ℕ×ℕ) :
      Real.exp (Γ*β)*C*
        ((Real.exp (-Γ*τ)*Γ^w.1*(Real.exp (-Γ*(β-τ))*Γ^w.2))*T false w+
          (Real.exp (-Γ*τ)*Γ^w.1*(Real.exp (-Γ*(β-τ))*Γ^w.2))*T true w) =
      twoSlabCalendarIntegral w.1 w.2 τ r (originalTwoSlabPhysicalCoefficient hΩ Γ g w.1 w.2) := by
    rw [hTerm,pow_add]
    have hE : Real.exp (Γ*β)*Real.exp (-Γ*τ)*Real.exp (-Γ*(β-τ))=1 := by
      rw [←Real.exp_add,←Real.exp_add,show Γ*β+ -Γ*τ+ -Γ*(β-τ)=0 by ring,Real.exp_zero]
    linear_combination C*Γ^w.1*Γ^w.2*(T false w+T true w)*hE
  have hβr : β-τ=r := by dsimp [β]; ring
  simp only [hβr] at hS
  change HasSum (fun w => Real.exp (Γ*β)*C*
    ((Real.exp (-Γ*τ)*Γ^w.1*(Real.exp (-Γ*r)*Γ^w.2))*T false w+
      (Real.exp (-Γ*τ)*Γ^w.1*(Real.exp (-Γ*r)*Γ^w.2))*T true w)) _ at hS
  simp_rw [←hβr,htr] at hS
  rw [actualPhysicalTwoSpinRaw,hS.tsum_eq]
  change _=(2*Real.exp (Γ*β)*C)*∫ y,F y ∂originalFairClockMeasure Γ β
  rw [originalFairClockMeasure,integral_smul_measure,integral_add_measure hF0 hF1]
  have hc : ((2:ℝ≥0∞)⁻¹).toReal=(1/2:ℝ) := by norm_num
  rw [hc]
  change _=(2*Real.exp (Γ*β)*C)*((1/2:ℝ)*_)
  ring

#print axioms original_two_spin_raw_eq_continuous_loop

end SK.PhysicalRenewal.Mehl


-- SOURCE SEGMENT SKOriginalCenteredActionShift


noncomputable section
open Set MeasureTheory Filter Finset Marked
open scoped ENNReal BigOperators

namespace SK.PhysicalRenewal.Mehl

/-- Translating the physical uncentered experiment by half its real
period identifies the same continuously integrated action appearing
in the canonical centered circle. -/
theorem original_clock_action_exact_centering (β : ℝ) {K : ℝ→ℝ} (hK : Measurable K)
    (he : Function.Even K) (y : PathP) :
    SKCold.freeAction (β/2) K (SKCold.translateTape (β/2) y)=originalUncenteredSpinAction β K y := by
  let A := SKCold.freeTime (β/2)
  let T := fun u : ℝ=>u+β/2
  let F (w : ℝ×ℝ) := signP y w.1*K (w.2-w.1)*signP y w.2
  have hT : Measurable T := measurable_id.add measurable_const
  have hF : Measurable F := (((signMeasP y).comp measurable_fst).mul
      (hK.comp (measurable_snd.sub measurable_fst))).mul ((signMeasP y).comp measurable_snd)
  have hShift : Measure.map T A=volume.restrict (Icc 0 β) := by
    change Measure.map (fun u : ℝ=>u+β/2) (SKCold.patchTime (-(β/2)) (β/2))=_
    rw [SKCold.patchTime_translate,show -(β/2)+β/2=0 by ring,show β/2+β/2=β by ring]
    rfl
  have hP : Measure.map (Prod.map T T) (A.prod A) =
      (volume.restrict (Icc 0 β)).prod (volume.restrict (Icc 0 β)) := by
    rw [←Measure.map_prod_map A A hT hT,hShift]
  have hEq (w : ℝ×ℝ) : SKCold.freePair K (SKCold.translateTape (β/2) y) w =
      F (Prod.map T T w) := by
    unfold SKCold.freePair internalP F
    simp only [SKCold.translateTape_sign,Prod.map_fst,Prod.map_snd,T,add_sub_add_right_eq_sub]
    have hk := he (w.2-w.1)
    rw [show -(w.2-w.1)=w.1-w.2 by ring] at hk
    rw [hk]
  change (∫ w,SKCold.freePair K (SKCold.translateTape (β/2) y) w ∂A.prod A)/2 = _
  simp_rw [hEq]
  rw [←integral_map (hT.prodMap hT).aemeasurable hF.aestronglyMeasurable,hP]
  rfl

#print axioms original_clock_action_exact_centering

end SK.PhysicalRenewal.Mehl


-- SOURCE SEGMENT SKOriginalExactFiniteCutoffSpinLag


noncomputable section
open Set MeasureTheory Filter Finset Marked
open scoped ENNReal BigOperators

namespace SK.PhysicalRenewal.Mehl
open SKCold

def originalUncenteredLoopPrior (Γ β : ℝ) : Measure PathP :=
  (originalFairClockMeasure Γ β (originalPhysicalLoopEvent β))⁻¹ •
    (originalFairClockMeasure Γ β).restrict (originalPhysicalLoopEvent β)

theorem original_loop_event_translate (β : ℝ) :
    translateTape (β/2) ⁻¹' physicalLoopEvent β=originalPhysicalLoopEvent β := by
  ext y
  change bitP y (-β/2+β/2)=bitP y (β/2+β/2) ↔ bitP y 0=bitP y β
  rw [show -β/2+β/2=0 by ring,show β/2+β/2=β by ring]

theorem original_uncentered_loop_to_centered (Γ β : ℝ) :
    Measure.map (translateTape (β/2)) (originalUncenteredLoopPrior Γ β) =
      physicalLoopPrior (originalCenteredClockMeasure Γ β) β := by
  unfold originalUncenteredLoopPrior physicalLoopPrior originalCenteredClockMeasure
  rw [Measure.map_apply (translateTape_meas (β/2)) (physicalLoopEvent_meas β),
    original_loop_event_translate,Measure.restrict_map (translateTape_meas (β/2)) (physicalLoopEvent_meas β),
    original_loop_event_translate,Measure.map_smul _ (translateTape_meas (β/2)).aemeasurable]

theorem original_closed_weight_ratio_eq_prior {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Γ β : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    {K : ℝ→ℝ} (t : ℝ) :
    (∫ y,originalPhysicalLoopSignedWeight β K t y ∂originalFairClockMeasure Γ β)/
      (∫ y,originalPhysicalLoopWeight β K y ∂originalFairClockMeasure Γ β) =
      ratioP (originalUncenteredLoopPrior Γ β)
        (fun y=>Real.exp (originalUncenteredSpinAction β K y)) (fun y=>signP y 0*signP y t) := by
  let ν := originalFairClockMeasure Γ β
  let L := originalPhysicalLoopEvent β
  let F (y : PathP) := Real.exp (originalUncenteredSpinAction β K y)
  let R (y : PathP) := signP y 0*signP y t
  have hM : ν L=μ (physicalLoopEvent β) := by
    rw [←original_centered_loop_mass_matches_RateP prior hΓ.le hβ,
      originalCenteredClockMeasure,Measure.map_apply (translateTape_meas (β/2))
        (physicalLoopEvent_meas β),original_loop_event_translate]
  have hZ : ν L≠0 := by rw [hM]; exact physicalLoopEvent_ne_zero prior hΓ hβ
  have htop : ν L≠⊤ := by rw [hM]; exact measure_ne_top μ _
  have hκ : ((ν L)⁻¹).toReal≠0 := by
    rw [ENNReal.toReal_inv]
    exact inv_ne_zero (ENNReal.toReal_ne_zero.mpr ⟨hZ,htop⟩)
  have hs (y : PathP) : originalPhysicalLoopSignedWeight β K t y=L.indicator (fun z=>F z*R z) y := by
    by_cases h : y∈L
    · exact by simp [originalPhysicalLoopSignedWeight,originalPhysicalLoopWeight,F,R,L,h]
    · exact by simp [originalPhysicalLoopSignedWeight,originalPhysicalLoopWeight,F,R,L,h]
  simp_rw [hs]
  change (∫ y,L.indicator (fun z=>F z*R z) y ∂ν)/(∫ y,L.indicator F y ∂ν)=_
  have hL : MeasurableSet L := originalPhysicalLoopEvent_measurable β
  simp_rw [integral_indicator hL]
  unfold ratioP originalUncenteredLoopPrior
  change _=(∫ y,F y*R y ∂(ν L)⁻¹ • ν.restrict L)/
    (∫ y,F y ∂(ν L)⁻¹ • ν.restrict L)
  rw [integral_smul_measure,integral_smul_measure]
  change _=(((ν L)⁻¹).toReal*(∫ y,F y*R y ∂ν.restrict L))/
    (((ν L)⁻¹).toReal*(∫ y,F y ∂ν.restrict L))
  rw [mul_div_mul_left _ _ hκ]

theorem original_loop_response_exact_centering (Γ β : ℝ) {K : ℝ→ℝ}
    (hK : Measurable K) (hKe : Function.Even K) (t : ℝ) :
    ratioP (originalUncenteredLoopPrior Γ β)
      (fun y=>Real.exp (originalUncenteredSpinAction β K y)) (fun y=>signP y 0*signP y t) =
      freeResponse (physicalLoopPrior (originalCenteredClockMeasure Γ β) β) (β/2) K
        (fun y=>signP y (-β/2)*signP y (-β/2+t)) := by
  let U := originalUncenteredLoopPrior Γ β
  let V := translateTape (β/2)
  let F := SKCold.freeWeight (β/2) K
  let R (y : PathP) := signP y (-β/2)*signP y (-β/2+t)
  have hF : Measurable F := Real.measurable_exp.comp (freeAction_meas hK (β/2))
  have hR : Measurable R := (signCoordP _).mul (signCoordP _)
  rw [←original_uncentered_loop_to_centered Γ β]
  change _=ratioP (Measure.map V U) F R
  unfold ratioP
  have hVM : AEMeasurable V U := (translateTape_meas (β/2)).aemeasurable
  have hFR : AEStronglyMeasurable (fun y=>F y*R y) (Measure.map V U) :=
    (hF.mul hR).aestronglyMeasurable
  rw [integral_map hVM hFR,integral_map hVM hF.aestronglyMeasurable]
  have hW (y : PathP) : F (V y)=Real.exp (originalUncenteredSpinAction β K y) :=
    congrArg Real.exp (original_clock_action_exact_centering β hK hKe y)
  have hP (y : PathP) : R (V y)=signP y 0*signP y t := by
    unfold R V
    simp only [translateTape_sign]
    rw [show -β/2+β/2=0 by ring,show -β/2+t+β/2=t by ring]
  simp_rw [hW,hP]
  rfl

private theorem original_periodized_bare_even {J : Type*} [Fintype J]
    {Ω : J→ℝ} (hΩ : ∀l,0<Ω l) (g : J→ℝ) {β : ℝ} (hβ : 0<β) :
    Function.Even (SKCold.Winding.periodizedBath β (originalBareTime Ω g)) := by
  rw [periodized_original_bare_time hΩ g hβ]
  intro t
  unfold originalFoldedBath
  apply Finset.sum_congr rfl
  intro l _
  rw [SKFock.periodicOsc_even (Ω l) β hβ t]

/-- Exact local finite-mode source match, at the intended strictly
positive physical interior lag. Every coordinate, sign, circle
normalization and observation clock is the one actually used by the
untruncated original Hamiltonian. This does not identify the infinite
cutoff, cold limit, or SK thermodynamic phase by itself. -/
theorem original_finite_mode_physical_spin_lag_matches_RateP
    {J : Type*} [Fintype J] {μ : Measure PathP} [IsProbabilityMeasure μ]
    {Ω : J→ℝ} (hΩ : ∀l,0<Ω l) {Γ β t : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (ht : t∈Ioo 0 (β/2)) (g : J→ℝ) :
    actualPhysicalCenteredSpinLag hΩ Γ g β t =
      physicalCyclicResponse μ β (originalBareTime Ω g) t := by
  let K := SKCold.Winding.periodizedBath β (originalBareTime Ω g)
  have hK : Measurable K := by
    rw [show K=originalFoldedBath Ω g β from periodized_original_bare_time hΩ g hβ]
    exact (original_foldedBath_continuous hΩ g hβ).measurable
  have hKe : Function.Even K := original_periodized_bare_even hΩ g hβ
  have hs : 0<β-t := by linarith only [hβ,ht.2]
  have hMarked := original_two_spin_raw_eq_continuous_loop hΩ Γ hΓ.le g ht.1 hs
  have hU := original_unmarked_partition_eq_continuous_loop_weight hΩ Γ hΓ.le g hβ
  dsimp only at hMarked hU
  rw [show t+(β-t)=β by ring] at hMarked
  unfold actualPhysicalCenteredSpinLag
  rw [abs_of_pos ht.1,if_neg ht.1.ne',hMarked,hU]
  have hc : 0<2*Real.exp (Γ*β)*originalCommonRingNormalizer Ω β :=
    mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) (originalCommonRingNormalizer_pos hΩ hβ)
  rw [mul_div_mul_left _ _ hc.ne',original_closed_weight_ratio_eq_prior prior hΓ hβ,
    original_loop_response_exact_centering Γ β hK hKe]
  exact original_centered_loop_left_continuum_eq_source prior hΓ hβ
    (original_bare_time_continuous Ω g) (original_bare_time_integrable hΩ g)
    (original_bare_time_even Ω g) (original_bare_time_nonneg Ω g)
    (original_bare_time_antitone hΩ g) ht

#print axioms original_finite_mode_physical_spin_lag_matches_RateP

end SK.PhysicalRenewal.Mehl
