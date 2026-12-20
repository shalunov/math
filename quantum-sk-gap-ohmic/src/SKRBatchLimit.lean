module
public import SKRIntegrated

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

theorem sampled_retained_limit (a : atLastSite hg hb M ν ρ η)
    (r : Fin d ↪ ℕ) (w : Fin m → Fin d) (F : MarkedPanel d →ᵇ ℝ) (b : ∀ p, |F p| ≤ 1)
    {L : ℕ → ℕ} (t : Tendsto L atTop atTop) :
    Tendsto (fun k => sampledReading Γ β (M k) w F (L k)) atTop
      (𝓝 (∫ x, F (markedRead r w x) ∂ρ.toMeasure)) := by
  have e := a.2.2 d m r w F
  have h : Tendsto (fun k => 4 * Real.exp (2*(d:ℝ)^2*β^2) / (L k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp t)
  have q : Tendsto (fun k => sampledReading Γ β (M k) w F (L k) -
      successorReading Γ β (M k) w F) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have c := h.sqrt
    rw [Real.sqrt_zero] at c
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ c
    filter_upwards [a.1.eventually (eventually_gt_atTop 0),t.eventually (eventually_gt_atTop 0)]
      with k y z
    have : NeZero (L k) := ⟨z.ne'⟩
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (marked_batch_error hg hb y w F b)
  simpa only [sub_add_cancel,zero_add] using q.add e

theorem sampled_retained_rate (a : atLastSite hg hb M ν ρ η)
    (r : Fin d ↪ ℕ) (w : Fin m → Fin d) (F : MarkedPanel d →ᵇ ℝ) (b : ∀ p, |F p| ≤ 1)
    [NeZero l] {z : ℝ} (t : Tendsto (fun k => sampledReading Γ β (M k) w F l) atTop (𝓝 z)) :
    (z - ∫ x, F (markedRead r w x) ∂ρ.toMeasure)^2 ≤ 4 * Real.exp (2*(d:ℝ)^2*β^2) / l := by
  apply le_of_tendsto ((t.sub (a.2.2 d m r w F)).pow 2)
  filter_upwards [a.1.eventually (eventually_gt_atTop 0)] with k e
  exact marked_batch_error hg hb e w F b

-- REPORTS
end SK
end
end
#check SK.sampled_retained_limit
#print axioms SK.sampled_retained_limit
#check SK.sampled_retained_rate
#print axioms SK.sampled_retained_rate
