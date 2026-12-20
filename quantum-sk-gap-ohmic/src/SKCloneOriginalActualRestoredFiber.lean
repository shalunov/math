module
public import SKCloneOriginalAdaptiveClosedSmoke
public import SKRFiber
public import SKRHits
public import SKRSameLaw

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {Γ β : ℝ} {hΓ : 0≤Γ} {hβ : 0<β}
variable {N : ℕ→ℕ} {i : ∀ k,Fin (N k)} {ν : ProbabilityMeasure CloneRetained}

/-- The exact Pass13 restoredMean, with no replacement conditional
table, converges to the original unmarked grouped pressure predictor.
One genuine forward kernel and one actual bias law serve all arities and
all adaptive tuples. Actual marked or thermal reconstruction is separate. -/
theorem clone_original_pass13_restored_group_all_arities
    (h : retainedAlong hΓ hβ N i ν)
    {x : CloneRetained} (hx : onFiber ν x) (j : ℕ)
    {q T : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]
    (hs : cloneActualDualRadius hβ x j∈Icc (0:ℝ) 1)
    (hT : T∈Icc (0:ℝ) 1) (hsT : cloneActualDualRadius hβ x j≤T) (hqT : q≤T)
    (hα : ∀ᵐ z ∂α,z.val≤q) (hα0 : ∀ᵐ z ∂α,0≤z.val)
    (hρ : positiveClock (x.1 (j,j)-T • probeMark hβ 0))
    (hOpt : contactValue β (physicalF Γ β) 0 (x.1 (j,j))=envelope β (physicalF Γ β) 0)
    (hContact : continuumPrice Γ β ((β^2/2) • x.1 (j,j)) α=physicalF Γ β ((β^2/2) • x.1 (j,j)))
    {forward : ℝ→ProbabilityMeasure ℝ}
    (hforward : actualForward hΓ hβ ((β^2/2) • x.1 (j,j)) α forward) :
    let s := cloneActualDualRadius hβ x j
    ∃ L : Kernel ℝ (History 1),IsMarkovKernel L ∧
      cloneOriginalContinuationCertificate hΓ hβ ((β^2/2) • x.1 (j,j)) α s L ∧
      ∀ (d : ℕ),0<d→∀ r : ℕ→(Fin d ↪ ℕ),
        Tendsto (fun n=>panelRead (r n) x.1) atTop (𝓝 (physicalSplit hβ x j d)) →
        ∀ (m : ℕ) (word : Fin m→Fin d),
        Tendsto (fun n=>restoredMean ν x (cloneGlobalMomentKey (r n) word))
          atTop (𝓝 (∫ y,∏ i : Fin d,(∫ p,cloneOriginalPerCopyWord β word i p ∂L y) ∂(forward s).toMeasure)) := by
  intro s
  let ρ := x.1 (j,j)
  let X := (β^2/2) • ρ
  obtain ⟨L,hL,hl⟩ := clone_original_actual_continuation_grid_closed (α:=α) hΓ hβ X hs
  have hc : cloneOriginalContinuationCertificate hΓ hβ X α s L := hl
  refine ⟨L,hL,hc,?_⟩
  intro d hd r hPanel m word
  obtain ⟨K,hK,hk,hRead⟩ := clone_original_approaching_group_fiber_closed (α:=α) hΓ hβ hd
    hs hT hsT hqT hα hα0 ρ hρ hOpt hContact N h.1 i h.2 hforward
  have eq := clone_original_continuation_certificate_unique hΓ hβ X α s L K hc hk
  rw [eq]
  have hBlock (ab : Fin d×Fin d) :
    Tendsto (fun n=>x.1 (r n ab.1,r n ab.2)) atTop (𝓝 (cloneGroupTerminal d (probeMark hβ 0) ρ s ab)) := by
    simpa only [panelRead,physicalSplit,splitPanel,cloneGroupTerminal,ρ,s] using
      (tendsto_pi_nhds.mp hPanel ab)
  have hm := hRead (A:=x.1) (κ:=tableLaw ν x.1) hx.1 r hBlock m word
  exact hm.congr (fun n=>(hx.2 (cloneGlobalMomentKey (r n) word)).symm)

/-- The support needed by the checked exact grouped predictor is true
a.e. on the very same genuine Pass13 last-site attachment. -/
theorem clone_original_pass13_restored_group_support
    {M : ℕ→ℕ} {grid : ProbabilityMeasure (GridSpace β)} {η : ProbabilityMeasure (R102RetainedGrid β)}
    (hLast : atLastSite hΓ hβ M grid ν η) :
    ∀ᵐ x ∂ν.toMeasure,onFiber ν x :=
  on_fiber hLast.2.1.1

end SK
end
end
#print axioms SK.clone_original_pass13_restored_group_all_arities
#print axioms SK.clone_original_pass13_restored_group_support
