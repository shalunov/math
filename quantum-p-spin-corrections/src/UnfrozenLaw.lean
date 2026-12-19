module

public import UnfrozenLawCore
@[expose] public section

noncomputable section
open MeasureTheory Set Filter
namespace Paper3.UnfrozenUpper
set_option maxHeartbeats 400000

theorem actProb_bounds (ν : Measure Paper3.Loop) [IsProbabilityMeasure ν] :
    0≤actProb ν ∧ actProb ν≤1 := by
  refine ⟨integral_nonneg activeLoop_nonneg,?_⟩
  have h := integral_mono (integrable_bit_general (μ:=ν) activeLoop_meas
    (fun ω => ⟨activeLoop_nonneg ω,activeLoop_le ω⟩)) (integrable_const (1:ℝ)) activeLoop_le
  simpa [actProb] using h

theorem mbit_integrable {L t : ℝ} (ν : Measure Paper3.Loop) [IsFiniteMeasure ν] :
    Integrable (fun ω=>mbit L ω t) ν :=
  integrable_bit_general (μ:=ν) (f:=fun ω=>mbit L ω t)
    ((mbit_meas L).comp (f := fun ω : Paper3.Loop => (ω, t)) (measurable_id.prodMk measurable_const))
    (fun ω=>mbit_bounds L ω t)

theorem disbit_integrable {s t : ℝ} (ν : Measure Paper3.Loop) [IsFiniteMeasure ν] :
    Integrable (fun ω=>disbit ω s t) ν := by
  have hId : Measurable (fun ω : Paper3.Loop => (ω,(s,t))) :=
    measurable_id.prodMk measurable_const
  have hM : Measurable (fun ω : Paper3.Loop => disbit ω s t) := disbit_meas.comp (f := fun ω : Paper3.Loop => (ω, (s, t))) hId
  exact integrable_bit_general hM (fun ω=>disbit_bounds ω s t)

theorem rowbit_integrable {L s t : ℝ} (ν : Measure Paper3.Loop) [IsFiniteMeasure ν] :
    Integrable (fun ω=>rowbit L ω s t) ν := by
  have hId : Measurable (fun ω : Paper3.Loop => (ω,(s,t))) :=
    measurable_id.prodMk measurable_const
  have hM : Measurable (fun ω : Paper3.Loop => rowbit L ω s t) := (rowbit_meas L).comp (f := fun ω : Paper3.Loop => (ω, (s, t))) hId
  exact integrable_bit_general hM (fun ω=>rowbit_bounds L ω s t)

theorem active_integrable (ν : Measure Paper3.Loop) [IsFiniteMeasure ν] :
    Integrable activeLoop ν :=
  integrable_bit_general (μ:=ν) activeLoop_meas (fun ω=>⟨activeLoop_nonneg ω,activeLoop_le ω⟩)

theorem prob_bounds {L : ℝ} (hL : 0<L) (ν : Measure Paper3.Loop)
    [IsProbabilityMeasure ν] (s t : ℝ) :
    (0≤mprob L ν t ∧ mprob L ν t≤actProb ν) ∧
    (0≤dprob ν s t ∧ dprob ν s t≤actProb ν) ∧
    (0≤rprob L ν s t ∧ rprob L ν s t≤mprob L ν t ∧ rprob L ν s t≤dprob ν s t) ∧
    dprob ν s t≤mprob L ν s+mprob L ν t := by
  have hm0 : 0≤mprob L ν t := integral_nonneg (fun ω=>(mbit_bounds L ω t).1)
  have hm1 : mprob L ν t≤actProb ν :=
    integral_mono (mbit_integrable (L:=L) (t:=t) ν) (active_integrable ν) (fun ω=>mbit_active hL ω t)
  have hd0 : 0≤dprob ν s t := integral_nonneg (fun ω=>(disbit_bounds ω s t).1)
  have hd1 : dprob ν s t≤actProb ν :=
    integral_mono (disbit_integrable (s:=s) (t:=t) ν) (active_integrable ν) (fun ω=>disbit_active ω s t)
  have hr0 : 0≤rprob L ν s t := integral_nonneg (fun ω=>(rowbit_bounds L ω s t).1)
  have hr1 : rprob L ν s t≤mprob L ν t :=
    integral_mono (rowbit_integrable (L:=L) (s:=s) (t:=t) ν) (mbit_integrable (L:=L) (t:=t) ν)
      (fun ω=>rowbit_le_mbit L ω s t)
  have hr2 : rprob L ν s t≤dprob ν s t :=
    integral_mono (rowbit_integrable (L:=L) (s:=s) (t:=t) ν)
      (disbit_integrable (s:=s) (t:=t) ν) (fun ω=>rowbit_le_disbit L ω s t)
  have htop : dprob ν s t ≤ mprob L ν s + mprob L ν t := by
    unfold dprob mprob
    rw [← integral_add (mbit_integrable (L:=L) (t:=s) ν) (mbit_integrable (L:=L) (t:=t) ν)]
    exact integral_mono (disbit_integrable (s:=s) (t:=t) ν)
      ((mbit_integrable (L:=L) (t:=s) ν).add (mbit_integrable (L:=L) (t:=t) ν))
      (fun ω=>disbit_le_sum L ω s t)
  exact ⟨⟨hm0,hm1⟩,⟨hd0,hd1⟩,⟨hr0,hr1,hr2⟩,htop⟩

end Paper3.UnfrozenUpper
