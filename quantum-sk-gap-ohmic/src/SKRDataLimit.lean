module
public import SKRPanelLaw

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

variable {l : ℕ} {J : Sample n}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

theorem physical_data_limit (a : atLastSite hg hb M ν ρ η)
    (r : Fin d ↪ ℕ) (w : Fin m → Fin d) (F : MarkedPanel d →ᵇ ℝ) (b : ∀ p, |F p| ≤ 1)
    {L : ℕ → ℕ} (t : Tendsto L atTop atTop) :
    Tendsto (fun k => ∫ z, dataResponse β F z ∂(physicalDataLaw hg hb w (L k) (M k)).toMeasure)
      atTop (𝓝 (∫ x, F (markedRead r w x) ∂ρ.toMeasure)) := by
  apply (sampled_retained_limit a r w F b t).congr'
  filter_upwards [a.1.eventually (eventually_gt_atTop 0),t.eventually (eventually_gt_atTop 0)]
    with k y z
  have : NeZero (L k) := ⟨z.ne'⟩
  exact (data_law_identity hg hb y w F b).symm

theorem physical_data_fixed [NeZero l] (a : atLastSite hg hb M ν ρ η)
    (r : Fin d ↪ ℕ) (w : Fin m → Fin d) (F : MarkedPanel d →ᵇ ℝ) (b : ∀ p, |F p| ≤ 1)
    {τ : ProbabilityMeasure (BatchData l d)}
    (t : Tendsto (fun k => physicalDataLaw hg hb w l (M k)) atTop (𝓝 τ)) :
    ((∫ z, dataResponse β F z ∂τ.toMeasure) - ∫ x, F (markedRead r w x) ∂ρ.toMeasure)^2 ≤
      4 * Real.exp (2*(d:ℝ)^2*β^2) / l := by
  apply sampled_retained_rate a r w F b
  let G := BoundedContinuousFunction.ofNormedAddCommGroup (dataResponse (l:=l) β F)
    (data_continuous β F) 1 (fun z => (Real.norm_eq_abs _).trans_le
      (gram_reading_cap (dataGram β z,fun i => F (dataPanel z i))))
  apply ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp t) G).congr'
  filter_upwards [a.1.eventually (eventually_gt_atTop 0)] with k y
  exact data_law_identity hg hb y w F b

-- REPORTS
end SK
end
end
#check SK.physical_data_limit
#print axioms SK.physical_data_limit
#check SK.physical_data_fixed
#print axioms SK.physical_data_fixed
