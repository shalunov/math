module
public import SKArticleLeftSamePhaseJoin
public import SKR102ActualMixedCurrent

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Marked SKCold.Winding Micro
open scoped ENNReal

namespace SKCold.ArticleLeft

private theorem marked_cov_moves_pins_from_right {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (D : SK.Kern) {a b : ℝ} {u v : ℕ→ℝ}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 b))
    (hUa : ∀ᶠ n in atTop,a≤u n) (hVb : ∀ᶠ n in atTop,b≤v n) :
    Tendsto (fun n=>SK.r102RingCov Γ β D (u n,v n)) atTop (𝓝 (SK.r102RingCov Γ β D (a,b))) := by
  have := SK.free_prob hΓ hβ 1
  unfold SK.r102RingCov
  refine SK.r102_normalized_expo_limit
    (fun _ => (SK.local_tilt_tame β D 1).1)
    (fun k => Measurable.of_uncurry_right (f:=fun p z=>SK.crossQ β p p z)
      (y:=(u k,v k)) (SK.cross_joint 1 β))
    (B:=‖D‖) (fun _ p=>?_ )
    (fun k p=>SK.cross_cap β p p (u k,v k))
    (SK.local_tilt_tame β D 1) (fun _=>tendsto_const_nhds) ?_
  · unfold SK.localMark
    simp only [Nat.cast_one,one_mul]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm ..).trans
      (mul_le_of_le_one_right (norm_nonneg _) (SK.cross_unit ..)))
  · intro p
    have hUa' : Tendsto (fun n=>β*u n) atTop (𝓝[≥] (β*a)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu.const_mul β,hUa.mono fun _ h=>mul_le_mul_of_nonneg_left h hβ.le⟩
    have hVb' : Tendsto (fun n=>β*v n) atTop (𝓝[≥] (β*b)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hv.const_mul β,hVb.mono fun _ h=>mul_le_mul_of_nonneg_left h hβ.le⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [hUa'.eventually (SK.path_right p.start p.count p.tape _),
      hVb'.eventually (SK.path_right p.start p.count p.tape _)] with n hn₁ hn₂
    exact congrArg₂ SK.overlap hn₁.symm hn₂.symm

private theorem telegraph_cov_moves_pin_from_right
    {μ : Measure PathP} [IsProbabilityMeasure μ] (T : ℝ) (K : ColdIterBath)
    {t : ℝ} {w : ℕ→ℝ} (hw : Tendsto w atTop (𝓝 t)) (hr : ∀ᶠ n in atTop,t≤w n) :
    Tendsto (fun n=>freeResponse μ T K.val (fun y=>signP y 0*signP y (w n))) atTop
      (𝓝 (freeResponse μ T K.val (fun y=>signP y 0*signP y t))) := by
  unfold freeResponse Marked.ratioP
  apply Tendsto.div_const
  have hM : Measurable (freeWeight T K.val) :=
    Real.measurable_exp.comp (freeAction_meas K.property.1 T)
  refine tendsto_integral_of_dominated_convergence (fun _=>Real.exp (freeCap T 1))
    (fun n=> (hM.mul ((signCoordP 0).mul (signCoordP (w n)))).aestronglyMeasurable)
    (integrable_const _) (fun n=>.of_forall fun y=>?_ ) (.of_forall fun y=>?_ )
  · rw [Real.norm_eq_abs,abs_mul,abs_mul,signUnitP,signUnitP,one_mul,mul_one,
      freeWeight,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    exact (le_abs_self _).trans (freeAction_bound K.property.2 T y)
  · apply tendsto_const_nhds.congr'
    filter_upwards [bitRight y hw hr] with n hn
    simp only [signP,hn]

private theorem centered_lag_periodic_for_pins {β : ℝ} (hβ : 0<β) :
    Function.Periodic (centeredPhysicalLag β) β := by
  intro s
  unfold centeredPhysicalLag
  rw [show (s+β)/β+1/2=s/β+1/2+(1:ℤ) by
    rw [add_div,div_self hβ.ne']; push_cast; ring,Int.floor_add_intCast]
  push_cast
  ring

private theorem centered_lag_eq_closed_endpoint {β t : ℝ} (hβ : 0<β)
    (ht : t∈centeredPeriod β) : centeredPhysicalLag β t=t := by
  change -(β/2)≤t ∧ t<β/2 at ht
  have hl : (0:ℝ)≤t/β+1/2 :=
    by have h := (le_div_iff₀ hβ).mpr (show -(1/2:ℝ)*β≤t by linarith only [ht.1]); linarith only [h]
  have hu : (t/β+1/2:ℝ)<1 :=
    by have h := (div_lt_iff₀ hβ).mpr (show t<(1/2:ℝ)*β by linarith only [ht.2]); linarith only [h]
  have hf : ⌊t/β+1/2⌋=0 := Int.floor_eq_zero_iff.mpr ⟨hl,hu⟩
  unfold centeredPhysicalLag
  rw [hf,Int.cast_zero,mul_zero,sub_zero]

/-- Closed centered-price pin seam from the open principal-lag exact
comparison. The deterministic points (δ,u+2δ) approach both original
pins from the right while their centered lag approaches the target
from the right. In particular t=−β/2 is not discarded, nor is
the zero unit pin a test of an averaged law. -/
theorem original_left_zero_clock_match_from_interior
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (K : ColdIterBath) (D : SK.Kern)
    (hInterior : ∀ {a b : ℝ}, a∈Ioo (0:ℝ) 1 → b∈Ioo (0:ℝ) 1 →
      ∀ k : ℤ, |β*(b-a)-β*(k:ℝ)|<β/2 →
      SK.r102RingCov Γ β D (a,b)=(physicalCircleUpdate prior hΓ hβ K).val (β*(b-a))) :
    ∀ t∈centeredPeriod β, (physicalCircleUpdate prior hΓ hβ K).val t=
      SK.r102RingCov Γ β D (0,sourceClockPin β t) := by
  intro t ht
  let u := sourceClockPin β t
  let d := fun n : ℕ=>1/((n:ℝ)+1)
  have hdt : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hd (n : ℕ) : 0<d n := by dsimp [d]; positivity
  have hu0 : 0≤u := (sourceClockPin_mem hβ ht).1
  have hu1 : u<1 := by
    change -(β/2)≤t ∧ t<β/2 at ht
    by_cases hh : t<0
    · have h := div_neg_of_neg_of_pos hh hβ
      dsimp [u,sourceClockPin]; rw [if_pos hh]; linarith only [h]
    · dsimp [u,sourceClockPin]; rw [if_neg hh]
      exact (div_lt_one hβ).mpr (by linarith only [ht.2,hβ])
  let a := d
  let b := fun n=>u+2*d n
  let k : ℤ := if t<0 then 1 else 0
  let ss := fun n=>t+β*d n
  have hbt : Tendsto b atTop (𝓝 u) := by
    simpa only [b,mul_zero,add_zero] using (hdt.const_mul (2:ℝ)).const_add u
  have hst : Tendsto ss atTop (𝓝 t) := by
    simpa only [ss,mul_zero,add_zero] using (hdt.const_mul β).const_add t
  have hEq (n : ℕ) : β*(b n-a n)-β*(k:ℝ)=ss n := by
    by_cases hh : t<0
    · dsimp [a,b,u,k,ss,sourceClockPin]; rw [if_pos hh,if_pos hh]
      push_cast
      field_simp
      ring
    · dsimp [a,b,u,k,ss,sourceClockPin]; rw [if_neg hh,if_neg hh]
      push_cast
      field_simp
      ring
  have htS (n : ℕ) : t<ss n := by
    change t<t+β*d n
    linarith only [mul_pos hβ (hd n)]
  have heq : ∀ᶠ n in atTop,
      SK.r102RingCov Γ β D (a n,b n)=freeResponse (physicalLoopPrior μ β) (β/2) K.val
        (fun y=>signP y 0*signP y (ss n)) := by
    filter_upwards [hdt (gt_mem_nhds zero_lt_one),hbt (gt_mem_nhds hu1),hst (gt_mem_nhds ht.2)]
      with n han hbn hsn
    have ha : a n∈Ioo (0:ℝ) 1 := ⟨hd n,han⟩
    have hb : b n∈Ioo (0:ℝ) 1 := ⟨by dsimp [b]; linarith only [hu0,hd n],hbn⟩
    have hss : |ss n|<β/2 := abs_lt.mpr ⟨ht.1.trans_lt (htS n),hsn⟩
    have hδ : |β*(b n-a n)-β*(k:ℝ)|<β/2 := by rw [hEq n]; exact hss
    have hl := hInterior ha hb k hδ
    change _=freeResponse (physicalLoopPrior μ β) (β/2) K.val
      (fun y=>signP y 0*signP y (centeredPhysicalLag β (β*(b n-a n)))) at hl
    have hssEq : centeredPhysicalLag β (β*(b n-a n))=ss n := by
      have e : centeredPhysicalLag β (β*(b n-a n)-β*(k:ℝ)) =
          centeredPhysicalLag β (β*(b n-a n)) := by
        rw [mul_comm β (k:ℝ)]
        exact (centered_lag_periodic_for_pins hβ).sub_int_mul_eq k
      exact e.symm.trans (by rw [hEq n,centeredPhysicalLag_eq hβ hss])
    simpa only [hssEq] using hl
  have hm := marked_cov_moves_pins_from_right hΓ.le hβ D hdt hbt
    (.of_forall fun n=>(hd n).le)
    (.of_forall fun n=>by dsimp [b]; linarith only [hd n])
  let _ : IsProbabilityMeasure (physicalLoopPrior μ β) := physicalLoopPrior_probability prior hΓ hβ
  have hP := telegraph_cov_moves_pin_from_right (μ:=physicalLoopPrior μ β) (β/2) K hst
    (.of_forall fun n=>(htS n).le)
  have h := tendsto_nhds_unique (hP.congr' (heq.mono fun _ hh=>hh.symm)) hm
  change freeResponse (physicalLoopPrior μ β) (β/2) K.val
    (fun y=>signP y 0*signP y (centeredPhysicalLag β t))=_
  rwa [centered_lag_eq_closed_endpoint hβ ht]

/-- Put the exact source physical factor β²/2 back into both sides:
the normalized clockwise pin result at the article's declared mark
is the very zero-bias match consumed by the same-phase witness join. -/
theorem original_left_ordinary_mark_zero_clock_match_from_interior
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β)
    (K : ColdIterBath) (D : SK.Kern)
    (hInterior : ∀ {a b : ℝ}, a∈Ioo (0:ℝ) 1 → b∈Ioo (0:ℝ) 1 →
      ∀ k : ℤ, |β*(b-a)-β*(k:ℝ)|<β/2 →
      SK.r102RingCov Γ β (SK.ringField β 1 D) (a,b)=
      (physicalCircleUpdate prior hΓ hβ K).val (β*(b-a))) :
    ∀ t∈centeredPeriod β, (physicalCircleUpdate prior hΓ hβ K).val t=
      SK.r102RingCov Γ β (SK.r102OrdinaryMark β D) (0,sourceClockPin β t) := by
  have he : SK.r102OrdinaryMark β D=SK.ringField β 1 D := by
    unfold SK.r102OrdinaryMark SK.ringField SK.circleScale
    congr 1; ring
  simpa only [he] using original_left_zero_clock_match_from_interior prior hΓ hβ K
    (SK.ringField β 1 D) hInterior

end SKCold.ArticleLeft
end

#print axioms SKCold.ArticleLeft.original_left_zero_clock_match_from_interior
#print axioms SKCold.ArticleLeft.original_left_ordinary_mark_zero_clock_match_from_interior
