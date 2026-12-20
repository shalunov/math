module
public import SKClonePrimalMarkedAdaptiveFiber
public import SKClonePrimalMarkedFiberDisintegration
public import SKGMeanLaw

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped NNReal ENNReal Classical BigOperators
namespace SK

variable {Γ β : ℝ} {hΓ : 0≤Γ} {hβ : 0<β}
variable {N : ℕ→ℕ} {i : ∀ k,Fin (N k)} {ν : ProbabilityMeasure CloneRetained}
variable {K : Kern}
set_option maxHeartbeats 1800000

/-- Exact analogue of the original unmarked adaptive restoration
consumer, with the same sampled fixed K on every finite clone. -/
theorem clone_primal_marked_restored_group_all_arities
    (hn : Tendsto N atTop atTop)
    (hν : Tendsto (fun k => cloneRetainedLaw hΓ hβ 0 K (i k)) atTop (𝓝 ν))
    {x : CloneRetained} (hx : onFiber ν x) (j : ℕ)
    {q T : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α]
    (hs : cloneActualDualRadius hβ x j∈Icc (0:ℝ) 1)
    (hT : T∈Icc (0:ℝ) 1) (hsT : cloneActualDualRadius hβ x j≤T) (hqT : q≤T)
    (hα : ∀ᵐ z ∂α,z.val≤q) (hα0 : ∀ᵐ z ∂α,0≤z.val)
    (hρ : positiveClock (x.1 (j,j)-T • probeMark hβ 0))
    (hOpt : x.1 (j,j)∈optimizerSet β (physicalF Γ β) K)
    (hPrice : continuumPrice Γ β (shiftedMark (β^2/4) K (x.1 (j,j))) α=
      physicalF Γ β (shiftedMark (β^2/4) K (x.1 (j,j))))
    {forward : ℝ→ProbabilityMeasure ℝ}
    (hforward : actualForward hΓ hβ (clonePrimalMarkedTouch β K (x.1 (j,j))) α forward) :
    let s := cloneActualDualRadius hβ x j
    ∃ L : Kernel ℝ (History 1),IsMarkovKernel L ∧
      cloneOriginalContinuationCertificate hΓ hβ (clonePrimalMarkedTouch β K (x.1 (j,j))) α s L ∧
      ∀ (d : ℕ),0<d→∀ r : ℕ→(Fin d ↪ ℕ),
        Tendsto (fun n=>panelRead (r n) x.1) atTop (𝓝 (physicalSplit hβ x j d)) →
        ∀ (m : ℕ) (word : Fin m→Fin d),
        Tendsto (fun n=>restoredMean ν x (cloneGlobalMomentKey (r n) word))
          atTop (𝓝 (∫ y,∏ i : Fin d,(∫ p,cloneOriginalPerCopyWord β word i p ∂L y) ∂(forward s).toMeasure)) := by
  intro s
  let D := x.1 (j,j)
  let X := clonePrimalMarkedTouch β K D
  obtain ⟨L,hL,hc⟩ := clone_original_actual_continuation_grid_closed (α:=α) hΓ hβ X hs
  refine ⟨L,hL,hc,?_⟩
  intro d hd r hPanel m word
  obtain ⟨Z,hZ,hz,hRead⟩ := clone_primal_marked_approaching_group_fiber (α:=α) hΓ hβ hd
    hs hT hsT hqT hα hα0 K D hρ hOpt hPrice N hn i hν hforward
  rw [clone_original_continuation_certificate_unique hΓ hβ X α s L Z hc hz]
  have hBlock (ab : Fin d×Fin d) :
    Tendsto (fun n=>x.1 (r n ab.1,r n ab.2)) atTop (𝓝 (cloneGroupTerminal d (probeMark hβ 0) D s ab)) := by
    simpa only [panelRead,physicalSplit,splitPanel,cloneGroupTerminal,D,s] using
      (tendsto_pi_nhds.mp hPanel ab)
  have hm := hRead (A:=x.1) (κ:=tableLaw ν x.1) hx.1 r hBlock m word
  exact hm.congr (fun n=>(hx.2 (cloneGlobalMomentKey (r n) word)).symm)

theorem clone_primal_marked_hit_of_same_words
    (hg : 0≤Γ) (hb : 0<β) (K D : Kern) (s : ℝ) (α : Measure ↥Band) [IsProbabilityMeasure α]
    (forward : ℝ→ProbabilityMeasure ℝ) (L : Kernel ℝ (History 1)) [IsMarkovKernel L]
    (hforward : actualForward hg hb (clonePrimalMarkedTouch β K D) α forward)
    (hcert : cloneOriginalContinuationCertificate hg hb (clonePrimalMarkedTouch β K D) α s L)
    (τ : ProbabilityMeasure ℝ)
    (hword : gWords β τ.toMeasure (forward s).toMeasure
      (thermalTilt Γ hb (clonePrimalMarkedLikelihoodCenter β K D) s) L) :
    continuationHit hg hb (clonePrimalMarkedLikelihoodCenter β K D) s α := by
  have e := (clone_primal_marked_likelihood_center_eq hb K D).trans
    (clone_primal_marked_touch_eq β K D)
  refine ⟨forward,L,e.symm ▸ hforward,inferInstance,e.symm ▸ hcert,?_⟩
  filter_upwards [g_seq_hit hg hb hword] with u hu
  obtain ⟨y,eq⟩ := hu
  exact ⟨y,time_mean_law (fun t => by rw [thermal_identification hg]; exact conditional_prob hg hb _ _ _)
    (fun _ => inferInstance) eq⟩

/-- A precise input reduction for the sampled same-X priced cap:
one actual marked conditional thermal law, all arities on the same
sample and approaching embeddings, closes the analytic top exclusion.
The physical optimizer is kept fixed; the effective center is used
only within thermalTilt and the already checked analytic likelihood. -/
theorem clone_primal_marked_top_of_restored_thermal
    (hg : 0<Γ) (hb : 0<β) (hK : positiveClock K)
    (hn : Tendsto N atTop atTop)
    (hν : Tendsto (fun k => cloneRetainedLaw hg.le hb 0 K (i k)) atTop (𝓝 ν))
    {x : CloneRetained} (hx : onFiber ν x) (j : ℕ)
    {T : ℝ} {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
    (hα : AdmissibleTop hb (x.1 (j,j)) α z)
    (hs : cloneActualDualRadius hb x j∈Icc (0:ℝ) 1)
    (hT : T∈Icc (0:ℝ) 1) (hsT : cloneActualDualRadius hb x j≤T) (hzT : z.val≤T)
    (hρ : positiveClock (x.1 (j,j)-T • probeMark hb 0))
    (hOpt : x.1 (j,j)∈optimizerSet β (physicalF Γ β) K)
    (hPrice : continuumPrice Γ β (shiftedMark (β^2/4) K (x.1 (j,j))) α=
      physicalF Γ β (shiftedMark (β^2/4) K (x.1 (j,j))))
    (τ : ProbabilityMeasure ℝ)
    (r : (d : ℕ) → ℕ→(Fin d ↪ ℕ))
    (hThermal : ∀ d,2≤d →
      Tendsto (fun n=>panelRead (r d n) x.1) atTop (𝓝 (physicalSplit hb x j d)) ∧
      ∀ m (l : Fin m → Fin d), Tendsto
        (fun n=>restoredMean ν x (cloneGlobalMomentKey (r d n) l)) atTop
        (𝓝 (∫ y, ∏ i : Fin d, (∫ p, (timeMean β 0 p) ^
          (Finset.univ.filter (fun a : Fin m => l a = i)).card
          ∂thermalTilt Γ hb (clonePrimalMarkedLikelihoodCenter β K (x.1 (j,j)))
            (cloneActualDualRadius hb x j) y) ∂τ.toMeasure))) :
    z.val≤cloneActualDualRadius hb x j := by
  let s := cloneActualDualRadius hb x j
  let D := x.1 (j,j)
  obtain ⟨forward,hf⟩ := construct_forward hg.le hb (clonePrimalMarkedTouch β K D) α
  have hsup : ∀ᵐ u ∂α, u ∈ α.support := Measure.support_mem_ae
  obtain ⟨L,hL,hcert,hp⟩ := clone_primal_marked_restored_group_all_arities
    hn hν hx j hs hT hsT hzT (hsup.mono fun _ hu=>(hα.2.1 _ hu).2)
    (hsup.mono fun _ hu=>(hα.2.1 _ hu).1) hρ hOpt hPrice hf
  have hword : gWords β τ.toMeasure (forward s).toMeasure
      (thermalTilt Γ hb (clonePrimalMarkedLikelihoodCenter β K D) s) L := by
    intro d hd m l
    obtain ⟨a,b⟩ := hThermal d hd
    simpa only [cloneOriginalPerCopyWord,Finset.prod_const] using
      tendsto_nhds_unique (b m l) (hp d (by omega) (r d) a m l)
  exact clone_primal_marked_continuation_top_le hg hb hK hα hs.1
    (clone_primal_marked_hit_of_same_words hg.le hb K D s α forward L hf hcert τ hword)

end SK
end
end
#print axioms SK.clone_primal_marked_restored_group_all_arities
#print axioms SK.clone_primal_marked_hit_of_same_words
#print axioms SK.clone_primal_marked_top_of_restored_thermal
