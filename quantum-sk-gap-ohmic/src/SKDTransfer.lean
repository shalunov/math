module
public import SKDMeas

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
set_option maxHeartbeats 1100000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}
variable {ξ : Measure T} [IsProbabilityMeasure ξ] {κ : Kernel T GramPoint} [IsMarkovKernel κ]
variable {Y : P → GramPoint → ℝ}

theorem successor_scan (a : atLastSite hg hb M ν ρ η)
    (h : Measurable (Function.uncurry Y))
    (v : ∀ᵐ t ∂ξ, fieldMarginals hb (κ t) μ Y)
    (e : (successorLaw hg hb ξ μ κ h).toMeasure.map Prod.fst = ρ.toMeasure.map Prod.fst) :
    ∀ᵐ u ∂(successorLaw hg hb ξ μ κ h).toMeasure, scanGood hb (physicalSearch hb) u := by
  have k := frame_regular a.2.1.1
  rw [← e] at k
  have m := ae_of_ae_map measurable_fst.aemeasurable k
  rw [successorLaw,ProbabilityMeasure.coe_mk,ae_map_iff (reached_meas T hb h).aemeasurable (scan_meas hb)]
  filter_upwards [bias_hit_limit hg h v,successor_return hg hb ξ μ κ h,ae_of_ae_map
   (reached_meas T hb h).aemeasurable m] with z b s d
  exact scan_convergence (Y:=Y z.1.2) (s.2 d) s.1 b

theorem directing_from_cylinders (a : atLastSite hg hb M ν ρ η)
    (h : Measurable (Function.uncurry Y))
    (v : ∀ᵐ t ∂ξ, fieldMarginals hb (κ t) μ Y)
    (e : cylinderBias Γ hb ρ (successorLaw hg hb ξ μ κ h)) :
    ∃ R : ℕ → (d : ℕ) → ℕ → FullBlocks → (Fin d ↪ ℕ),
      (∀ j d n i, MeasurableSet {A | R j d n A = i}) ∧
      ∀ᵐ x ∂ρ.toMeasure, ∀ j, ∃ τ : ProbabilityMeasure ℝ, ∀ d, 2 ≤ d →
        let r := fun n => R j d n x.1
        Tendsto (fun n => panelRead (r n) x.1) atTop (𝓝 (physicalSplit hb x j d)) ∧
        ∀ m (l : Fin m → Fin d), Tendsto
          (fun n => restoredMean ρ x (cloneGlobalMomentKey (r n) l)) atTop
          (𝓝 (∫ y, ∏ i : Fin d, (∫ p, (timeMean β 0 p) ^
            (Finset.univ.filter (fun a : Fin m => l a = i)).card
            ∂thermalTilt Γ hb (x.1 (j,j)) (cloneActualDualRadius hb x j) y)
            ∂τ.toMeasure)) := by
  refine ⟨physicalSearch hb,search_meas hb,?_⟩
  filter_upwards [posterior_identification hg e (successor_scan a h v e.1)] with x k
  intro j
  exact ⟨commonBias (successorLaw hg hb ξ μ κ h) x.1 j,fun d _ => k j d⟩

-- REPORTS
end SK
end
end
#check SK.successor_scan
#print axioms SK.successor_scan
#check SK.directing_from_cylinders
#print axioms SK.directing_from_cylinders
