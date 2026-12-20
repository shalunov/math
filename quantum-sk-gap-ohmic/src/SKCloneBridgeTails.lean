module
public import SKCloneGaussianSeparation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped Classical
namespace SK

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]

def bridgeTerminalScore (ν : Measure T) (w : T→ℝ) (B : Ω→T→ℝ) (g : T→ℝ→ℝ)
    (z : ℝ) (ω : Ω) : ℝ := ∫ t, g t (B ω t+w t*z) ∂ν

/-- The original bridge grows at least linearly in the magnitude
    of its far endpoint. A single positive first moment of the
    terminal time weights suffices; no pathwise uniform bound on
    the centered bridge across samples is needed. -/
theorem bridge_score_linear_growth (ν : Measure T) [IsFiniteMeasure ν]
    {w : T→ℝ} (hw : ∀t,0≤w t) (hwi : Integrable w ν)
    (B : Ω→T→ℝ) (g : T→ℝ→ℝ) (L : ℝ)
    (hB : ∀ ω,Integrable (fun t=>|B ω t|) ν)
    (hg : ∀ t y,|y|-L≤g t y)
    (hI : ∀ z ω,Integrable (fun t=>g t (B ω t+w t*z)) ν)
    (z : ℝ) (ω : Ω) :
    |z| *(∫ t,w t ∂ν)-((∫ t,|B ω t| ∂ν)+∫ _ : T,L ∂ν)≤
      bridgeTerminalScore ν w B g z ω := by
  have hwi' : Integrable (fun t=>|z| *w t) ν := hwi.const_mul _
  have hconst : Integrable (fun _ : T=>L) ν := integrable_const _
  have h0 (t : T) : |z| *w t-|B ω t| -L≤g t (B ω t+w t*z) := by
    have hh := abs_add_le (B ω t+w t*z) (-B ω t)
    rw [show B ω t+w t*z+-B ω t=w t*z by ring,abs_neg,abs_mul,abs_of_nonneg (hw t)] at hh
    linarith [hg t (B ω t+w t*z)]
  have hm : (∫ t,|z| * w t - |B ω t| - L ∂ν)≤
      ∫ t,g t (B ω t+w t*z) ∂ν :=
    integral_mono ((hwi'.sub (hB ω)).sub hconst) (hI z ω) h0
  have hd : (∫ t, |z| * w t - |B ω t| - L ∂ν) =
      (∫ t, |z| * w t ∂ν)-(∫ t, |B ω t| ∂ν)-(∫ _ : T,L ∂ν) := by
    calc
      _ = (∫ t, (|z| * w t - |B ω t|) ∂ν) - (∫ _ : T,L ∂ν) :=
        integral_sub (f:=fun t=>|z| * w t-|B ω t|) (g:=fun _=>L) (hwi'.sub (hB ω)) hconst
      _ = _ := congrArg (fun v : ℝ=>v-(∫ _ : T,L ∂ν)) (integral_sub (f:=fun t=>|z| * w t)
        (g:=fun t=>|B ω t|) hwi' (hB ω))
  rw [hd,integral_const_mul] at hm
  unfold bridgeTerminalScore
  linarith only [hm]

/-- Dominated convergence for the actual centered bridge coupling:
    a positive weighted endpoint coefficient and nonnegative
    terminal potential give both tails of the bridge ratio. -/
theorem bridge_weighted_density_tails_from_growth (μ : Measure Ω) [IsFiniteMeasure μ]
    {l : Filter ℝ} [l.IsCountablyGenerated]
    (ha : Tendsto (fun z : ℝ=>|z|) l atTop) {a : ℝ} (ha' : 0<a)
    (C : Ω→ℝ) (G : ℝ→Ω→ℝ)
    (hG : ∀ z ω,0≤G z ω) (hBounds : ∀ z ω,a*|z|-C ω≤G z ω)
    (hMeas : ∀ z,AEStronglyMeasurable (fun ω=>Real.exp (-G z ω)) μ) :
    Tendsto (fun z=>∫ ω,Real.exp (-G z ω) ∂μ) l (𝓝 0) := by
  have h0 : Tendsto (fun z=>∫ ω,Real.exp (-G z ω) ∂μ) l (𝓝 (∫ _ : Ω,(0:ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F:=fun z ω=>Real.exp (-G z ω))
      (f:=fun _=>(0:ℝ)) (fun _=>1) (Eventually.of_forall hMeas) ?_ (integrable_const _) ?_
    · exact Eventually.of_forall (fun z=>Eventually.of_forall (fun ω=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
        exact neg_nonpos.mpr (hG z ω)))
    · refine Eventually.of_forall fun ω=>?_ 
      have ht : Tendsto (fun z=>C ω-a*|z|) l atBot := by
        apply tendsto_atBot.2
        intro b
        filter_upwards [tendsto_atTop.1 ha ((C ω-b)/a)] with z hz
        have hh := (div_le_iff₀ ha').mp hz
        linarith
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (Real.tendsto_exp_atBot.comp ht) (fun _=>(Real.exp_pos _).le)
        (fun z=>Real.exp_le_exp.mpr (by linarith [hBounds z ω]))
  simpa using h0

theorem clone_bridge_two_tails (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : Measure T) [IsFiniteMeasure ν]
    {w : T→ℝ} (hw : ∀t,0≤w t) (hwi : Integrable w ν) (hweight : 0<∫ t,w t ∂ν)
    (B : Ω→T→ℝ) (g : T→ℝ→ℝ) (L C₀ : ℝ)
    (hB : ∀ ω,Integrable (fun t=>|B ω t|) ν)
    (hgn : ∀ t y,0≤g t y) (hg : ∀ t y,|y|-L≤g t y)
    (hI : ∀ z ω,Integrable (fun t=>g t (B ω t+w t*z)) ν)
    (hMeas : ∀ z,AEStronglyMeasurable (fun ω=>Real.exp (-bridgeTerminalScore ν w B g z ω)) μ) :
    Tendsto (fun z=>C₀*(∫ ω,Real.exp (-bridgeTerminalScore ν w B g z ω) ∂μ)) atTop (𝓝 0) ∧
      Tendsto (fun z=>C₀*(∫ ω,Real.exp (-bridgeTerminalScore ν w B g z ω) ∂μ)) atBot (𝓝 0) := by
  let C (ω : Ω) := (∫ t,|B ω t| ∂ν)+∫ _ : T,L ∂ν
  have hb (z : ℝ) (ω : Ω) : (∫ t,w t ∂ν)*|z|-C ω≤bridgeTerminalScore ν w B g z ω := by
    rw [mul_comm]
    exact bridge_score_linear_growth ν hw hwi B g L hB hg hI z ω
  have hz (z : ℝ) (ω : Ω) : 0≤bridgeTerminalScore ν w B g z ω :=
    integral_nonneg (fun t=>hgn _ _)
  exact ⟨by
    simpa using (bridge_weighted_density_tails_from_growth μ tendsto_abs_atTop_atTop hweight C
      (bridgeTerminalScore ν w B g) hz hb hMeas).const_mul C₀,by
    simpa using (bridge_weighted_density_tails_from_growth μ tendsto_abs_atBot_atTop hweight C
      (bridgeTerminalScore ν w B g) hz hb hMeas).const_mul C₀⟩

end SK
end
end
#print axioms SK.bridge_score_linear_growth
#print axioms SK.clone_bridge_two_tails
