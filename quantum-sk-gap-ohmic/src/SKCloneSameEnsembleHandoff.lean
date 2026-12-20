module
public import SKCloneSameEnsembleNoEscape

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {Γ β : ℝ} {hβ : 0<β}
variable {ρ : ProbabilityMeasure CloneRetained} {x : CloneRetained} {j : ℕ}

def cloneSharedThermalRestoredTrial (Γ : ℝ) (hβ : 0<β) (ρ : ProbabilityMeasure CloneRetained)
    (x : CloneRetained) (j : ℕ) (τ : ProbabilityMeasure ℝ) : Prop :=
  ∀ (d : ℕ),2≤d→∀ (m : ℕ) (word : Fin m→Fin d),
    Tendsto (fun n=>restoredMean ρ x (cloneGlobalMomentKey (hitScan hβ j d n x.1) word)) atTop
      (𝓝 (∫ y,∏ i : Fin d, (∫ p,(timeMean β (0:Fin 1) p)^
        (Finset.univ.filter (fun a=>word a=i)).card
        ∂thermalTilt Γ hβ (x.1 (j,j)) (cloneActualDualRadius hβ x j) y) ∂τ.toMeasure))

/-- Same κ/θ/s law supplied at the literal restoredMean is exactly
the trial on both sign choices of the literal hitAverage. No result
about a fresh queue of hits or an independent replica model is used. -/
theorem clone_shared_thermal_trial_iff_literal_restored
    (hx : sampledPhysical Γ hβ ρ x) (τ : ProbabilityMeasure ℝ) :
    cloneSharedThermalTrial Γ hβ ρ x j τ ↔ cloneSharedThermalRestoredTrial Γ hβ ρ x j τ := by
  constructor
  · intro h d hd m word
    apply (h d hd m word false).congr
    exact fun n=>hx.2.2.2 j n d m word false
  · intro h d hd m word b
    apply (h d hd m word).congr
    exact fun n=>(hx.2.2.2 j n d m word b).symm

/-- Ordinary physical profile at the precisely attached original
grid sample, ready for the downstream single-attached-midpoint base
consumer. No other array or profile can be substituted. -/
theorem clone_same_ensemble_to_attached_midpoint
    (hx : sampledPhysical Γ hβ ρ x) {w : GridSpace β}
    (hMark : retainedMark Γ hβ (x.1 (j,j)) w) {q : ℝ} (hq : q≤1)
    (h : q≤cloneActualDualRadius hβ x j ∨ cloneSameLawTopNeighbors hβ x j q) :
    q≤profile Γ hβ w (β/2) := by
  have hm : β/2∈Icc (0:ℝ) β := ⟨by positivity,by linarith only [hβ]⟩
  obtain ⟨l,r⟩ := clone_same_ensemble_radius_to_midpoint hx hq h
  exact l.trans (r.trans_eq (hMark.2.2.2.2 hm))

end SK
end
end
#print axioms SK.clone_shared_thermal_trial_iff_literal_restored
#print axioms SK.clone_same_ensemble_to_attached_midpoint
