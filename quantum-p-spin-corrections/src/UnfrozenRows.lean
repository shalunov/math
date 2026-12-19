module

public import UnfrozenPowerRow
@[expose] public section

noncomputable section
open MeasureTheory Filter Set Finset
open scoped ENNReal
namespace Paper3.UnfrozenUpper
set_option maxHeartbeats 120000
attribute [local irreducible] rprob dprob mprob actProb
theorem disagreement_square {L : ℝ} {C : Set ℝ} (hCL : C⊆Icc 0 L)
    (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] :
    let μ := volume.restrict C
    (∫ t, ∫ s, dprob ν s t ∂μ ∂μ) =
      2*∫ w, occFold C w*(volume.real C-occFold C w) ∂ν := by
  let μ : Measure ℝ := volume.restrict C
  let ell := volume.real C
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (ne_of_lt ((measure_mono hCL).trans_lt measure_Icc_lt_top))
  have hs : Measurable (fun z : ℝ×ℝ=>(z.2,z.1)) := measurable_snd.prodMk measurable_fst
  have hdm : Measurable (fun z : ℝ × ℝ => dprob ν z.2 z.1) := (dprob_meas ν).comp hs
  have hh (s t : ℝ) : 0≤dprob ν s t ∧ dprob ν s t≤1 := by
    unfold dprob
    refine ⟨integral_nonneg (fun ω=>(disbit_bounds ω s t).1),?_⟩
    have h : (∫ ω,disbit ω s t ∂ν) ≤ ∫ _ω, (1:ℝ) ∂ν :=
      integral_mono (disbit_integrable (s:=s) (t:=t) ν) (integrable_const _)
        (fun ω=>(disbit_bounds ω s t).2)
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h
  have hdi : Integrable (fun z : ℝ × ℝ => dprob ν z.2 z.1) (μ.prod μ) :=
    integrable_bit_general (μ:=μ.prod μ) hdm (fun z=>hh z.2 z.1)
  let F : (ℝ × ℝ) × Paper3.Loop → ℝ := fun z=>disbit z.2 z.1.2 z.1.1
  have hm : Measurable F := disbit_meas.comp (f := fun z : (ℝ × ℝ) × Paper3.Loop => (z.2, z.1.2, z.1.1))
    (measurable_snd.prodMk (measurable_fst.snd.prodMk measurable_fst.fst))
  have hf : Integrable F ((μ.prod μ).prod ν) :=
    integrable_bit_general hm (fun z=>disbit_bounds _ _ _)
  change (∫ t, ∫ s, dprob ν s t ∂μ ∂μ) = _
  rw [integral_integral hdi]
  unfold dprob
  change (∫ z, ∫ w, F (z,w) ∂ν ∂μ.prod μ) = _
  rw [integral_integral_swap hf, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with w
  change (∫ z, disbit w z.2 z.1 ∂μ.prod μ) = _
  have hb : Integrable (mbit L w) μ := integrable_bit_general
    ((mbit_meas L).comp (f := fun s : ℝ => (w, s)) (measurable_const.prodMk measurable_id)) (fun s=>mbit_bounds _ _ _)
  have hcomp : Integrable (fun s=>1-mbit L w s) μ := (integrable_const _).sub hb
  have hmu : μ.real univ=ell := by simp [μ,ell,Measure.real]
  have hc : (∫ s, (1-mbit L w s) ∂μ)=ell-minorOcc L C w := by
    rw [integral_sub (integrable_const _) hb,integral_const,smul_eq_mul,mul_one,hmu]
    rfl
  have hSym (z : ℝ×ℝ) : disbit w z.2 z.1 = disbit w z.1 z.2 := by
    simp [disbit,eq_comm]
  simp_rw [hSym,disbit_mbits L]
  rw [integral_add (hb.mul_prod hcomp) (hcomp.mul_prod hb),
    integral_prod_mul (mbit L w) (fun s=>1-mbit L w s),
    integral_prod_mul (fun s=>1-mbit L w s) (mbit L w),hc]
  change minorOcc L C w*(ell-minorOcc L C w)+(ell-minorOcc L C w)*minorOcc L C w = _
  rw [show minorOcc L C w*(ell-minorOcc L C w)+(ell-minorOcc L C w)*minorOcc L C w =
    2*(minorOcc L C w*(ell-minorOcc L C w)) by ring,minorOcc_compl_prod hCL]

end Paper3.UnfrozenUpper
