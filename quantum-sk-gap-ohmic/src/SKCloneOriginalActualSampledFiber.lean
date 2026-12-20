module
public import SKCloneOriginalActualRestoredFiber
public import SKRWindow

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {Γ β : ℝ} {hΓ : 0≤Γ} {hβ : 0<β}
variable {ν : ProbabilityMeasure CloneRetained}

set_option maxHeartbeats 2400000 in
/-- On the actual Pass13 last-site attachment one uses the literal
measurable hitScan and conditional hitAverage, at every arity, for all
moment words. The optimizer is the genuine sampled original one and
the continuum minimizer and its top attach to that very diagonal.
The limiting RHS is the common-forward continuation product, not an
independently assumed single thermal-tilt law. -/
theorem clone_original_pass13_actual_sampled_group_all_arities
    {M : ℕ→ℕ} {grid : ProbabilityMeasure (GridSpace β)} {η : ProbabilityMeasure (R102RetainedGrid β)}
    (hLast : atLastSite hΓ hβ M grid ν η) :
    ∀ᵐ x ∂ν.toMeasure, ∀ j (α : Measure ↥Band) (_ : IsProbabilityMeasure α) (z : ↥Band),
      AdmissibleTop hβ (x.1 (j,j)) α z →
      (let X := shiftedMark (β^2/4) 0 (x.1 (j,j))
       continuumPrice Γ β X α=physicalF Γ β X) →
      let s := cloneActualDualRadius hβ x j
      let X := (β^2/2) • x.1 (j,j)
      ∃ (forward : ℝ→ProbabilityMeasure ℝ) (L : Kernel ℝ (History 1)),
        IsMarkovKernel L ∧ actualForward hΓ hβ X α forward ∧
        cloneOriginalContinuationCertificate hΓ hβ X α s L ∧
        ∀ (d : ℕ),0<d→
          Tendsto (fun n=>panelRead (hitScan hβ j d n x.1) x.1) atTop (𝓝 (physicalSplit hβ x j d)) ∧
          ∀ (m : ℕ) (word : Fin m→Fin d) (b : Bool),
            Tendsto (fun n=>hitAverage hβ ν j word b n x)
              atTop (𝓝 (∫ y,∏ i : Fin d,(∫ p,cloneOriginalPerCopyWord β word i p ∂L y) ∂(forward s).toMeasure)) := by
  let h := hLast.2.1.1
  filter_upwards [sampled_physical h,clone_retained_original_norm hΓ hβ _ _ h.2] with x hx hnorm
  intro j α hProb z hTop hContact s X
  let hInst : IsProbabilityMeasure α := hProb
  let T := splitEnd hβ x j z.val
  have hClock : positiveClock (x.1 (j,j)-T • probeMark hβ 0) :=
    split_residual_positive h hx hTop
  obtain ⟨w,hw⟩ := (hx.1.2.2.2.2 j).1
  have hOpt : contactValue β (physicalF Γ β) 0 (x.1 (j,j))=envelope β (physicalF Γ β) 0 :=
    hw.2.2.1
  have hsT : s≤T := le_max_left _ _
  have hqT : z.val≤T := le_max_right _ _
  have hs0 : 0≤s := (hx.1.2.2.2.2 j).2.1
  have hT1 : T≤1 :=
    (clone_static_terminal_norm_floor hβ (x.1 (j,j)) hClock).trans (hnorm (j,j))
  have ha : ∀ᵐ y ∂α,0≤y.val ∧ y.val≤z.val := by
    filter_upwards [Measure.support_mem_ae (μ:=α)] with y hy
    exact hTop.2.1 y hy
  have hc : continuumPrice Γ β X α=physicalF Γ β X := by
    have e : shiftedMark (β^2/4) 0 (x.1 (j,j))=X := by
      unfold shiftedMark X
      rw [zero_add,show 2*(β^2/4)=β^2/2 by ring]
    simpa only [e] using hContact
  obtain ⟨forward,hforward⟩ := construct_forward hΓ hβ X α
  obtain ⟨L,hL,hCert,hLimit⟩ := clone_original_pass13_restored_group_all_arities h hx.2.1 j
    ⟨hs0,hsT.trans hT1⟩ ⟨hs0.trans hsT,hT1⟩ hsT hqT
    (ha.mono fun _ v=>v.2) (ha.mono fun _ v=>v.1) hClock hOpt hc hforward
  refine ⟨forward,L,hL,hforward,hCert,?_⟩
  intro d hd
  have p := hits_converge hx.1 (hx.2.2.1 j).1 (hx.2.2.1 j).2 d
  refine ⟨p,fun m word b=>?_⟩
  have e := hLimit d hd (fun n=>hitScan hβ j d n x.1) p m word
  exact e.congr (fun n=>(hx.2.2.2 j n d m word b).symm)

end SK
end
end
#print axioms SK.clone_original_pass13_actual_sampled_group_all_arities
