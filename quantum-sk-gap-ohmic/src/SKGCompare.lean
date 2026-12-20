module
public import SKGEvaluated
public import SKCloneOriginalActualRestoredFiber

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 250000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}

def gWords (β : ℝ) (μ ν : Measure ℝ) (A B : ℝ → Measure (History 1)) : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (m : ℕ) (l : Fin m → Fin d),
    (∫ y, ∏ i : Fin d, (∫ p, (timeMean β 0 p) ^
      (Finset.univ.filter (fun a => l a = i)).card ∂A y) ∂μ) =
    ∫ y, ∏ i : Fin d, (∫ p, (timeMean β 0 p) ^
      (Finset.univ.filter (fun a => l a = i)).card ∂B y) ∂ν

theorem restored_same_words (a : atLastSite hg hb M ν ρ η) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ j, ∃ τ : ProbabilityMeasure ℝ,
      ∀ (α : Measure ↥Band) [IsProbabilityMeasure α] (z : ↥Band),
      AdmissibleTop hb (x.1 (j,j)) α z →
      (let X := shiftedMark (β^2/4) 0 (x.1 (j,j))
       continuumPrice Γ β X α = physicalF Γ β X) →
      ∀ forward, actualForward hg hb ((β^2/2) • x.1 (j,j)) α forward →
      let s := cloneActualDualRadius hb x j
      ∃ L : Kernel ℝ (History 1), IsMarkovKernel L ∧
        cloneOriginalContinuationCertificate hg hb ((β^2/2) • x.1 (j,j)) α s L ∧
        gWords β τ.toMeasure (forward s).toMeasure
          (thermalTilt Γ hb (x.1 (j,j)) s) L := by
  obtain ⟨R,_,t⟩ := restored_thermal_all_arities a
  filter_upwards [t, sampled_group_inputs a,clone_original_pass13_restored_group_support a]
    with x r h hx
  intro j
  obtain ⟨w,k,_⟩ := h j
  obtain ⟨τ,b⟩ := r j
  refine ⟨τ,?_⟩
  intro α inst z e p forward H s
  obtain ⟨s0,ha,ht,hρ,hc,_⟩ := original_group_inputs k e p
  obtain ⟨L,hL,cert,hp⟩ := clone_original_pass13_restored_group_all_arities
    (q:=z.val) (T:=max s z.val) (α:=α) a.2.1.1 hx j
    ⟨s0.1, (le_max_left _ _).trans ht⟩ ⟨s0.1.trans (le_max_left _ _),ht⟩
    (le_max_left _ _) (le_max_right _ _)
    (Filter.Eventually.mono (show ∀ᵐ b ∂α, b ∈ α.support from Measure.support_mem_ae) fun b m => (ha b m).2)
    (Filter.Eventually.mono (show ∀ᵐ b ∂α, b ∈ α.support from Measure.support_mem_ae) fun b m => (ha b m).1) hρ k.2.1.2.2.1 hc H
  refine ⟨L,hL,cert,?_⟩
  intro d hd m l
  obtain ⟨a1,a2⟩ := b d hd
  simpa only [cloneOriginalPerCopyWord,Finset.prod_const] using
    tendsto_nhds_unique (a2 m l) (hp d (by omega) (fun n => R j d n x.1) a1 m l)

-- REPORTS
end SK
end
end
#check SK.restored_same_words
#print axioms SK.restored_same_words
