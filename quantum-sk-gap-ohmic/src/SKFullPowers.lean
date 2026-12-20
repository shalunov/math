module
public import SKSeriesLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

theorem picked_log_limit (μ : Measure (History m)) [IsProbabilityMeasure μ]
    (I : Fin n → Fin m) (hn : 0 < n) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2)
    (β γ : ℝ) :
    Tendsto (fun l : ℕ => ∫ h, Real.log (expoZ μ (pickedPart I β γ a (Finset.range l) h))
      ∂powerLaw n) atTop (𝓝 (∫ h, Real.log (expoZ μ (pickedSum I β γ a h)) ∂powerLaw n)) := by
  apply tendsto_integral_of_dominated_convergence (seriesCap γ) _ (price_average hn γ).1
  · intro l
    filter_upwards [(common_average hn).1] with h r
    rw [Real.norm_eq_abs]
    exact log_expo_bound (part_tame_pick ..) (part_cap I hn ha r β γ _)
  · filter_upwards [(common_average hn).1] with h r
    exact picked_convergence μ I hn ha r β γ
  · intro l
    simp_rw [part_score]
    exact ((g_z_m μ (tame_const _) (slice_tame_load I β γ a (Finset.range l)) 1 0).log.comp
      (flat_law _ _).measurable).aestronglyMeasurable

theorem full_powers (μ : Measure (History (n+1))) [IsProbabilityMeasure μ]
    (hn : 0 < n) (hg : γ ∈ Set.Icc (0:ℝ) (1/2)) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2)
    (β : ℝ) :
    |(∫ h, Real.log (expoZ μ (retained β γ a h)) ∂powerLaw n) -
     (∫ h, Real.log (expoZ μ (commonTilt β γ a h)) ∂powerLaw (n+1))| ≤
      16 * (n:ℝ)^(2*γ-1) := by
  have l := picked_log_limit μ (Fin.castAdd 1) hn ha β γ
  have r := picked_log_limit μ id (Nat.succ_pos n) ha β γ
  exact le_of_tendsto ((l.sub r).abs) (Eventually.of_forall fun k =>
    finite_powers μ hn hg ha β (Finset.range k))

-- REPORTS
end SK
end
end
#check SK.picked_log_limit
#print axioms SK.picked_log_limit
#check SK.full_powers
#print axioms SK.full_powers
