module

public import SKVolterraIteration

@[expose] public section


noncomputable section
open MeasureTheory Filter Set Finset
open scoped Nat Topology

namespace SK.PhysicalRenewal.Mehl
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Strong Volterra/Dyson identity with actual continuously integrable
ordered words and a factorial small remainder. No operator norm
differentiability or formal interchange of the infinite word series. -/
theorem volterra_series {D : ℝ→E→L[ℝ] E} {B : E→L[ℝ] E} {f v : ℝ→E}
    {R C β : ℝ} (hβ : 0≤β)
    (hD : ∀ y, Continuous (fun t => D t y))
    (hLoc : ∀ t, ∃ K : ℝ, ∀ᶠ s in 𝓝 t, ‖D s‖≤K)
    (hf : Continuous f) (hv : Continuous v)
    (hU : ∀t∈Icc 0 β, ‖D t‖≤Real.exp (C*t))
    (hfR : ∀t∈Icc 0 β, ‖f t‖≤Real.exp (C*t)*R)
    (hvR : ∀t∈Icc 0 β, ‖v t‖≤Real.exp (C*t)*R)
    (hEq : ∀t∈Icc 0 β, v t=f t+volterraApply D B v t) :
    v β=∑' n, volterraIterate D B f n β := by
  have hI (w : ℝ→E) (hw : Continuous w) (n : ℕ) (t : ℝ) :
      IntervalIntegrable (fun s => D (t-s) (B (volterraIterate D B w n s))) volume 0 t :=
    (volterra_integrand_continuous hD hLoc (volterraIterate_continuous hD hLoc hw n) t).intervalIntegrable _ _
  have hs (n : ℕ) (t : ℝ) (ht : t∈Icc 0 β) :
      volterraIterate D B v n t = volterraIterate D B f n t + volterraIterate D B v (n+1) t := by
    induction n generalizing t with
    | zero => exact hEq t ht
    | succ n hn =>
      change (∫ s in 0..t, D (t-s) (B (volterraIterate D B v n s))) =
        (∫ s in 0..t, D (t-s) (B (volterraIterate D B f n s))) +
          ∫ s in 0..t, D (t-s) (B (volterraIterate D B v (n+1) s))
      rw [←intervalIntegral.integral_add (hI f hf n t) (hI v hv (n+1) t)]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      dsimp only
      rw [hn s ⟨hs.1,hs.2.trans ht.2⟩,map_add,map_add]
  have hβ' : β∈Icc 0 β := ⟨hβ,le_rfl⟩
  have he (n : ℕ) : v β=(∑ i∈range n, volterraIterate D B f i β)+volterraIterate D B v n β := by
    induction n with
    | zero => simp [volterraIterate]
    | succ n hn =>
      rw [sum_range_succ]
      rw [hs n β hβ'] at hn
      simpa only [add_assoc] using hn
  let g (n : ℕ) := Real.exp (C*β)*R*((‖B‖*β)^n/(n.factorial:ℝ))
  have hG : Summable g := (Real.summable_pow_div_factorial (‖B‖*β)).mul_left _
  have hR : Tendsto (fun n => volterraIterate D B v n β) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      volterraIterate_le hvR hU (fun n t _ => hI v hv n t) n β hβ') hG.tendsto_atTop_zero
  have hS : Summable (fun n => ‖volterraIterate D B f n β‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n =>
      volterraIterate_le hfR hU (fun n t _ => hI f hf n t) n β hβ') hG
  have hT : Tendsto (fun n => ∑ i∈range n, volterraIterate D B f i β) atTop (𝓝 (v β)) := by
    have hp : Tendsto (fun n => v β-volterraIterate D B v n β) atTop (𝓝 (v β)) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hR
    exact hp.congr' (.of_forall fun n => by rw [he n,add_sub_cancel_right])
  exact tendsto_nhds_unique hT hS.of_norm.hasSum.tendsto_sum_nat

#print axioms volterra_series
end SK.PhysicalRenewal.Mehl
