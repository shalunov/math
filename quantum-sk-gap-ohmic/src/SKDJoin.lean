module
public import SKDBatches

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
variable {φ : ℕ → ℕ}

theorem identified_cylinders (a : atLastSite hg hb M ν ρ η)
    (h : Measurable (Function.uncurry Y)) (v : ∀ᵐ t ∂ξ, fieldMarginals hb (κ t) μ Y)
    (u : StrictMono φ) (t : physicalBatchPassage hg hb M φ ξ μ κ Y) :
    cylinderBias Γ hb ρ (successorLaw hg hb ξ μ κ h) := by
  have k := frame_regular a.2.1.1
  rw [← batch_marginal a h v u t] at k
  have m := ae_of_ae_map measurable_fst.aemeasurable k
  have p := ae_of_ae_map (reached_meas T hb h).aemeasurable m
  apply initial_cylinder a
  intro d m l F b
  refine batch_initial a h v u t l F b ?_
  filter_upwards [p,successor_return hg hb ξ μ κ h] with z j y
  exact Or.inr (y.2 j)

theorem next13_from_fixed_batches (a : atLastSite hg hb M ν ρ η)
    (h : Measurable (Function.uncurry Y)) (v : ∀ᵐ t ∂ξ, fieldMarginals hb (κ t) μ Y)
    (u : StrictMono φ) (t : physicalBatchPassage hg hb M φ ξ μ κ Y) :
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
            ∂τ.toMeasure)) :=
  directing_from_cylinders a h v (identified_cylinders a h v u t)

theorem screened_moments (a : atLastSite hg hb M ν ρ η)
    (h : Measurable (Function.uncurry Y)) (v : ∀ᵐ t ∂ξ, fieldMarginals hb (κ t) μ Y)
    (u : StrictMono φ) (t : physicalBatchPassage hg hb M φ ξ μ κ Y) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ j d m (l : Fin m → Fin d),
      let τ := commonBias (successorLaw hg hb ξ μ κ h) x.1 j
      let y := ∫ z, sameBiasPower Γ hb x.1 j l z ∂τ.toMeasure
      let S := persistentFiber Γ β M l (physicalSplit hb x j d)
      (∃ a ∈ S, ∃ b ∈ S, y ∈ Set.Icc a.val b.val) ∧
      (∀ b, (∀ z ∈ S, z.val = b) → y = b) := by
  have e := identified_cylinders a h v u t
  filter_upwards [posterior_identification hg e (successor_scan a h v e.1),on_fiber a.2.1.1] with x f c
  intro j d m l τ y S
  obtain ⟨q,r,b,p,z,i,ψ,k,g⟩ := bracket_limit a.2.1.1 c _ (f j d).1 l
  have w : y = z := tendsto_nhds_unique (((f j d).2 m l).comp k.tendsto_atTop) g
  have A : q ∈ S := (deleted_empirical_fiber a l _ _).mp b
  have B : r ∈ S := (deleted_empirical_fiber a l _ _).mp p
  rw [w]
  refine ⟨⟨q,A,r,B,i⟩,fun d h => ?_⟩
  exact le_antisymm (i.2.trans_eq (h r B)) ((h q A).symm.trans_le i.1)

-- REPORTS
end SK
end
end
#check SK.identified_cylinders
#print axioms SK.identified_cylinders
#check SK.next13_from_fixed_batches
#print axioms SK.next13_from_fixed_batches
#check SK.screened_moments
#print axioms SK.screened_moments
