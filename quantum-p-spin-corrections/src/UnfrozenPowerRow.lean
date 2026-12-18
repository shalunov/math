module

public import UnfrozenLinearRow
@[expose] public section

noncomputable section
open MeasureTheory Filter Set Finset
namespace Paper3.UnfrozenUpper
set_option maxHeartbeats 150000
attribute [local irreducible] rprob dprob mprob actProb

theorem integrated_power_row {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (p : ℕ) {b l : ℝ} {d w : X → ℝ}
    (hl : 0≤l) (hl' : l≤1/2) (hrow : ∀ x, 0≤w x ∧ w x≤l ∧ w x≤d x)
    (hd : ∀ x, 0≤d x ∧ d x≤1/2)
    (hwI : Integrable w μ) (hFI : Integrable (fun x=>powerLoss p (d x)) μ)
    (hmean : b*l≤∫ x,w x ∂μ) : b*powerLoss p l≤∫ x,powerLoss p (d x) ∂μ := by
  by_cases hz : l=0
  · rw [hz,show powerLoss p 0=0 by simp [powerLoss],mul_zero]
    exact integral_nonneg (fun x=>powerLoss_nonneg (hd x).1 (hd x).2)
  have hpos : 0<l := lt_of_le_of_ne hl (Ne.symm hz)
  have hFp : 0≤powerLoss p l := powerLoss_nonneg hl hl'
  have h1 := integral_mono (hwI.mul_const (powerLoss p l)) (hFI.const_mul l)
    (fun x=>loss_row_pointwise (hrow x).1 (hrow x).2.1 (hrow x).2.2 hl' (hd x).2)
  rw [integral_mul_const,integral_const_mul] at h1
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc l*(b*powerLoss p l) = (b*l)*powerLoss p l := by ring
       _ ≤ (∫ x,w x ∂μ)*powerLoss p l := mul_le_mul_of_nonneg_right hmean hFp
       _ ≤ _ := h1

theorem rprob_integrable {L t : ℝ} (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hL : 0<L) :
    Integrable (fun s=>rprob L ν s t) μ := by
  have hp : Measurable (fun s : ℝ => (s,t)) := measurable_id.prodMk measurable_const
  have hM : Measurable (fun s=>rprob L ν s t) := (rprob_meas L ν).comp hp
  refine integrable_bit_general (μ:=μ) (f:=fun s : ℝ=>rprob L ν s t) hM ?_
  intro s
  have h := prob_bounds hL ν s t
  exact ⟨h.2.2.1.1,h.2.2.1.2.1.trans (h.1.2.trans (actProb_bounds ν).2)⟩

theorem dprob_integrable {L t : ℝ} (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hL : 0<L) :
    Integrable (fun s=>dprob ν s t) μ := by
  have hp : Measurable (fun s : ℝ => (s,t)) := measurable_id.prodMk measurable_const
  have hM : Measurable (fun s=>dprob ν s t) := (dprob_meas ν).comp hp
  refine integrable_bit_general (μ:=μ) (f:=fun s : ℝ=>dprob ν s t) hM ?_
  intro s
  have h := prob_bounds hL ν s t
  exact ⟨h.2.1.1,h.2.1.2.trans (actProb_bounds ν).2⟩

theorem powerCompose_meas {X : Type*} [MeasurableSpace X] {f : X → ℝ} (hf : Measurable f)
    (p : ℕ) : Measurable (fun x=>powerLoss p (f x)) := by
  unfold powerLoss
  exact measurable_const.sub ((measurable_const.sub (measurable_const.mul hf)).pow_const p)

theorem probability_row_lower {L : ℝ} (hL : 0<L) (p : ℕ) (ν : Measure Paper3.Loop)
    [IsProbabilityMeasure ν] (hα : actProb ν≤1/2) (t : ℝ) :
    (L/2)*powerLoss p (mprob L ν t) ≤ ∫ s, powerLoss p (dprob ν s t) ∂clockMeasure L := by
  have hproj : Measurable (fun s : ℝ=> (s,t)) := measurable_id.prodMk measurable_const
  have hM : Measurable (fun s=>dprob ν s t) := (dprob_meas ν).comp hproj
  have hi : Integrable (fun s=>powerLoss p (dprob ν s t)) (clockMeasure L) := by
    refine integrable_bit_general (μ:=clockMeasure L) (f:=fun s : ℝ=>powerLoss p (dprob ν s t)) (powerCompose_meas hM p) ?_
    intro s
    obtain ⟨_,⟨h0,h1⟩,_⟩ := prob_bounds hL ν s t
    exact ⟨powerLoss_nonneg h0 (h1.trans hα),powerLoss_le_one (h1.trans hα)⟩
  exact integrated_power_row (μ:=clockMeasure L) (b:=L/2) (l:=mprob L ν t)
    (d:=fun s=>dprob ν s t) (w:=fun s=>rprob L ν s t) p
    (prob_bounds hL ν t t).1.1 ((prob_bounds hL ν t t).1.2.trans hα)
    (fun s=>(prob_bounds hL ν s t).2.2.1)
    (fun s=>⟨(prob_bounds hL ν s t).2.1.1,(prob_bounds hL ν s t).2.1.2.trans hα⟩)
    (rprob_integrable ν _ hL) hi (linear_row_lower hL ν t)

end Paper3.UnfrozenUpper
