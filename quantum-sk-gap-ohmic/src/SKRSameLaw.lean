module
public import SKRSuccessorLimit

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

def atLastSite (hg : 0 ≤ Γ) (hb : 0 < β) (M : ℕ → ℕ)
    (ν : ProbabilityMeasure (GridSpace β)) (ρ : ProbabilityMeasure CloneRetained)
    (η : ProbabilityMeasure (R102RetainedGrid β)) :=
  Tendsto M atTop atTop ∧ pairedAlong hg hb (fun n => M n+1) (fun n => lastSpin (M n)) ρ ν 0 η ∧
    physicalReadings Γ β M ρ

theorem retained_successor_attachment (h : GridLimit hg hb ν) :
    ∃ (M : ℕ → ℕ) (ρ : ProbabilityMeasure CloneRetained) (η : ProbabilityMeasure (R102RetainedGrid β)),
      atLastSite hg hb M ν ρ η ∧
    (∀ᵐ y ∂η.toMeasure, physicalAt hg hb (fun k => M k+1) ρ y.1 0 y.2) ∧
    (∀ᵐ x ∂ρ.toMeasure, ∀ j, ∃ w, physicalAt hg hb (fun k => M k+1) ρ x j w) ∧
    (∀ᵐ w ∂ν.toMeasure, ∃ x, physicalAt hg hb (fun k => M k+1) ρ x 0 w) ∧
    (∀ᵐ x ∂ρ.toMeasure, ∀ j d m (l : Fin m → Fin d),
      ∃ z ∈ empiricalFiber ρ l (physicalSplit hb x j d), ∀ U : Set (PinPanel d × ↥Band),
        IsOpen U → (physicalSplit hb x j d,z) ∈ U →
        0 < liminf (fun k => panelMass Γ β l (Nat.succ_pos (M k)) U) atTop) := by
  obtain ⟨M,ρ,η,v,e⟩ := last_pin_grid h
  have f := sampled_physical e.1
  have p : MeasureTheory.QuasiMeasurePreserving Prod.fst η.toMeasure ρ.toMeasure :=
    ⟨measurable_fst,by rw [e.2.2.1]⟩
  refine ⟨M,ρ,η,⟨v,e,successor_readings v e.1⟩,?_,?_,?_,?_⟩
  · filter_upwards [p.ae f,paired_mark e] with y a b
    exact attached_at e.1 a b
  · filter_upwards [f] with x a
    intro j
    obtain ⟨w,z⟩ := (a.1.2.2.2.2 j).1
    exact ⟨w,attached_at e.1 a z⟩
  · filter_upwards [grid_with_common_fiber e f] with w r
    obtain ⟨x,a,_,b,_⟩ := r
    exact ⟨x,attached_at e.1 a b⟩
  · filter_upwards [f] with x a
    exact fun j _ _ l => physical_window e.1 a j l

theorem physical_persistent_split {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}
    (h : atLastSite hg hb M ν ρ η) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ j d, ∀ ε : ℝ, 0 < ε →
      0 < liminf (fun k => ∫⁻ g : Sample (M k+1), Measure.pi
        (fun _ : Fin d => gibbsLoops (energy g) Γ β)
        (cloneExactGroupWindow β (physicalSplit hb x j d) ε) ∂disorder (M k+1)) atTop := by
  filter_upwards [sampled_physical h.2.1.1] with x a
  exact fun j d _ e => original_panel_positive h.2.1.1 a j d e

-- REPORTS
end SK
end
end
#check SK.retained_successor_attachment
#print axioms SK.retained_successor_attachment
#check SK.physical_persistent_split
#print axioms SK.physical_persistent_split
