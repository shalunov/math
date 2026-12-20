module

public import SKR102OriginalSelectedPhysicalEndpoint
public import SKExactDirectionalTransfer
public import SKColdPhysicalPinModulus
public import SKColdCoverEndpoints
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section


noncomputable section
open MeasureTheory Filter Topology Set Marked
open scoped Classical ENNReal Topology
namespace SKCold

private theorem physicalCircleUpdate_raw_lag_continuous
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) (K : ColdIterBath) :
    Continuous (fun t=>freeResponse (physicalLoopPrior μ β) (β/2) K.val
      (fun y=>signP y 0*signP y t)) := by
  let P := physicalLoopPrior μ β
  let W := freeWeight (β/2) K.val
  let _ := physicalLoopPrior_probability prior hΓ hβ
  have hW : Measurable W := Real.measurable_exp.comp (freeAction_meas K.property.1 _)
  have hBW (y : PathP) : |W y|≤Real.exp (freeCap (β/2) 1) := by
    rw [show W y=Real.exp (freeAction (β/2) K.val y) from rfl,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (freeAction_bound K.property.2 _ y))
  have hZ : 0<∫ y,W y ∂P := freeWeight_pos K.property.1 K.property.2 _
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  let R (u : ℝ) :=
    (Real.exp (freeCap (β/2) 1)*(((μ (physicalLoopEvent β))⁻¹).toReal*(1-rho Γ |t-u|)))/
      (∫ y,W y ∂P)
  have hR : Continuous R := by
    change Continuous (fun u : ℝ=> (Real.exp (freeCap (β/2) 1) *
      (((μ (physicalLoopEvent β))⁻¹).toReal*(1-Real.exp (-2*Γ*|t-u|))))/(∫ y,W y ∂P))
    fun_prop
  have hRt : R t=0 := by simp [R,rho]
  refine squeeze_zero' (g:=R) (Eventually.of_forall fun _=>dist_nonneg) (Eventually.of_forall fun u=>?_) ?_
  · rw [Real.dist_eq]
    exact physicalLoop_weighted_pin_modulus prior hΓ hβ hW hBW hZ 0 u t
  · exact hRt ▸ hR.continuousAt.tendsto

/-- Unconditional positive-temperature normalization for the source
ordinary-time circle profile. In particular there is no independent
continuity hypothesis on the canonical representative when testing a
many-spin optimizer against it. The two halves agree at the trace seam. -/
theorem original_canonical_circle_normal_lag
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) :
    SK.NormalLag β (physicalCircleDepthSup prior hΓ β) := by
  let K := physicalCircleLeast prior hΓ hβ
  let R (t : ℝ) := freeResponse (physicalLoopPrior μ β) (β/2) K.val (fun y=>signP y 0*signP y t)
  have hR : Continuous R := physicalCircleUpdate_raw_lag_continuous prior hΓ hβ K
  have hRepresentation (t : ℝ) : physicalCircleDepthSup prior hΓ β t= R (centeredPhysicalLag β t) := by
    have h : physicalCircleDepthSup prior hΓ β t=K.val t := by
      simp only [K,physicalCircleDepthSup,physicalCircleIterAt,dif_pos hβ,physicalCircleLeast,depthSupBath]
    exact h.trans (physicalCircleLeast_fixed prior hΓ hβ t).symm
  have seam : R (β/2)=R (-(β/2)) := physicalLoop_freeResponse_endpoints μ β 0 K.val
  have hHi (t : ℝ) (ht : t∈Icc (β/2) β) : centeredPhysicalLag β t=t-β := by
    have he : ⌊t/β+1/2⌋=1 := Int.floor_eq_iff.mpr (by
      have h₁ : (1/2:ℝ)≤t/β := (le_div_iff₀ hβ).2 (by linarith [ht.1])
      have h₂ : t/β≤1 := (div_le_iff₀ hβ).2 (by simpa using ht.2)
      constructor <;> push_cast <;> linarith)
    simp only [centeredPhysicalLag,he,Int.cast_one,mul_one]
  have hRSub : Continuous (fun t : ℝ=>R (t-β)) :=
    hR.comp (by fun_prop : Continuous (fun t : ℝ=>t-β))
  have hu : ContinuousOn (physicalCircleDepthSup prior hΓ β) (Icc (β/2) β) :=
    hRSub.continuousOn.congr fun t ht=>by rw [hRepresentation,hHi t ht]
  have hl : ContinuousOn (physicalCircleDepthSup prior hΓ β) (Icc 0 (β/2)) :=
    hR.continuousOn.congr fun t ht=>by
      rw [hRepresentation]
      rcases eq_or_lt_of_le ht.2 with hh|hh
      · subst t
        rw [hHi (β/2) ⟨le_rfl,by linarith⟩,show β/2-β= -(β/2) from by ring,←seam]
      · rw [centeredPhysicalLag_eq hβ (by rw [abs_of_nonneg ht.1]; exact hh)]
  refine ⟨?_,?_⟩
  · have h := hl.union_of_isClosed hu isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by linarith : (0:ℝ)≤β/2) (by linarith : β/2≤β)] at h
  · rw [hRepresentation,centeredPhysicalLag_eq hβ (by simpa only [abs_zero] using half_pos hβ)]
    let _ := physicalLoopPrior_probability prior hΓ hβ
    have hden := freeWeight_pos (μ:=physicalLoopPrior μ β) K.property.1 K.property.2 (β/2)
    dsimp [R,freeResponse,ratioP]
    have hS (y : PathP) : signP y 0*signP y 0=1 := by
      unfold signP
      cases bitP y 0 <;> norm_num [sg]
    simp_rw [hS,mul_one]
    exact div_self hden.ne'

/-- Ordinary integration on [0,β] is exactly the centered single-circle
integral. No unit-time division by β appears in this susceptibility. -/
theorem original_canonical_circle_ordinary_mass
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ β : ℝ}
    (prior : RateP Γ μ) (hΓ : 0<Γ) (hβ : 0<β) :
    (∫ t in (0:ℝ)..β,physicalCircleDepthSup prior hΓ β t)=
      ∫ t,physicalCenteredCold prior hΓ β t := by
  let K := physicalCircleLeast prior hΓ hβ
  let R (t : ℝ) := freeResponse (physicalLoopPrior μ β) (β/2) K.val (fun y=>signP y 0*signP y t)
  have hR (t : ℝ) : physicalCircleDepthSup prior hΓ β t=R (centeredPhysicalLag β t) := by
    have h : physicalCircleDepthSup prior hΓ β t=K.val t := by
      simp only [K,physicalCircleDepthSup,physicalCircleIterAt,dif_pos hβ,physicalCircleLeast,depthSupBath]
    exact h.trans (physicalCircleLeast_fixed prior hΓ hβ t).symm
  have hP : Function.Periodic (physicalCircleDepthSup prior hΓ β) β := by
    intro t
    rw [hR,hR]
    congr 1
    unfold centeredPhysicalLag
    rw [show (t+β)/β+1/2=t/β+1/2+(1:ℤ) by
      rw [add_div,div_self hβ.ne']; push_cast; ring,Int.floor_add_intCast]
    push_cast
    ring
  have h := hP.intervalIntegral_add_eq 0 (-(β/2))
  rw [zero_add,show -(β/2)+β=β/2 from by ring] at h
  rw [h,intervalIntegral.integral_of_le (by linarith : -(β/2)≤β/2),
    ←integral_Ico_eq_integral_Ioc]
  exact (integral_indicator measurableSet_Ico).symm


end SKCold

namespace SK
open SKCold

/-- A proved same-kernel identity from the optimizer clock is converted
to pointwise physical-lag identification, including the endpoints.
The passage is not an a.e. identification of the Fourier data alone. -/
theorem fixed_lag_of_original_normalized_center
    {Γ β : ℝ} {hg : 0≤Γ} {hb : 0<β} {D : Kern} {c : ℝ→ℝ}
    (hc : NormalLag β c) (hD : PhysicalCenter hg hb D)
    (he : (fun y : ℝ×ℝ=>c |β*y.1-β*y.2|) =ᵐ[clock2] D) :
    FixedLag hg hb c := by
  let A (y : ℝ×ℝ) := max 0 (min β |β*y.1-β*y.2|)
  have hA (y : ℝ×ℝ) : A y∈Icc 0 β :=
    ⟨le_max_left _ _,max_le hb.le (min_le_left _ _)⟩
  have hB : Continuous (c ∘ A) := hc.cont.comp_continuous (by dsimp [A]; fun_prop) hA
  have hEq (y : ℝ×ℝ) (hy : y.1∈Icc (0:ℝ) 1 ∧ y.2∈Icc (0:ℝ) 1) :
      A y=|β*y.1-β*y.2| := by
    have ht := time_gap (clock_duration hb hy.1) (clock_duration hb hy.2)
    exact (congrArg (max 0) (min_eq_right ht.2)).trans (max_eq_right ht.1)
  intro m hm
  filter_upwards [hD m hm] with w hw
  have hw' : unitProfile Γ hb w =ᵐ[clock2] (c ∘ A) :=
    hw.trans (he.symm.trans (ae_clock.mono fun y hy=>by simp only [Function.comp_apply,hEq y hy]))
  intro t ht
  have hu : ((0:ℝ),t/β)∈Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 :=
    ⟨⟨le_rfl,zero_le_one⟩,div_nonneg ht.1 hb.le,(div_le_one hb).mpr ht.2⟩
  have hh := square_ext (unit_cont hg hb w) hB hw' hu
  rw [Function.comp_apply,hEq _ hu] at hh
  simpa only [unitProfile,limitQ,mul_zero,mul_div_cancel₀ _ hb.ne',zero_sub,abs_neg,abs_of_nonneg ht.1] using hh

/-- Exact warm selection adapter. The missing model work is now at the
actual base optimizer, base contact, left-amplitude comparison, and
physical positive-direction probe inequalities, not at cold passage or
at agreement between unit and ordinary clocks. -/
theorem original_selected_warm_gate_of_signed_step
    {μ : Measure PathP} [IsProbabilityMeasure μ] {Γ : ℝ} (prior : RateP Γ μ) (hΓ : 0<Γ)
    (h : ∀ β : ℝ, ∀ hb : 0<β, ∃ D : Kern,
      (fun y : ℝ×ℝ=>physicalCircleDepthSup prior hΓ β |β*y.1-β*y.2|) =ᵐ[clock2] D ∧
      D∈optimizerSet β (physicalF Γ β) 0 ∧
      ringFree Γ β (ringField β 1 D)≤physicalF Γ β (ringField β 1 D) ∧
      ActualLeftFieldQuadratic Γ β D ∧ SecantUpper Γ hb D) :
    OriginalSelectedWarmGate prior hΓ := by
  have hAt (β : ℝ) (hb : 0<β) :
      FixedLag hΓ.le hb (physicalCircleDepthSup prior hΓ β) ∧
      Tendsto (pairMoment Γ β 1) atTop (𝓝 0) := by
    obtain ⟨D,hC,hd,hl,hr,hp⟩ := h β hb
    have q := original_fixed_law_of_signed_step_gate hΓ.le hb hd hl hr hp
    exact ⟨fixed_lag_of_original_normalized_center
      (original_canonical_circle_normal_lag prior hΓ hb) q.2.2.1 hC,q.1⟩
  exact ⟨fun β hb=>(hAt β hb).1,fun β hb=>(hAt β hb).2⟩

end SK

#print axioms SKCold.original_canonical_circle_normal_lag
#print axioms SKCold.original_canonical_circle_ordinary_mass
#print axioms SK.fixed_lag_of_original_normalized_center
#print axioms SK.original_selected_warm_gate_of_signed_step
