module
public import SKRoundedHierarchy

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

variable {U V : Finset ℕ} {c d : ℝ}

variable {W : CovPanel m → ℝ} {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {ν : Measure (History 1)} [IsProbabilityMeasure ν] {ε t : ℝ}
variable {α : Measure ↥Band} {z : ↥Band} {r : ↥Band}

theorem coarse_comparison [NeZero m] (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (D : Kern) (w : WickExtension m W)
    (k : ℕ) {ξ : Measure (Edges m)} (h : Hierarchy (overlapMarginal ρ) m ξ) :
    |scalarGrid Γ hb D X W ξ - scalarGrid Γ hb D X W (ξ.map (coarse k))| ≤
      2 * (frameCost β D * (1/((k:ℝ)+1))) := by
  have := ring_prob hg hb X
  let F := scalarSample hb D (ringLaw Γ β X) W
  have c : Continuous F := scalar_sample_cont hb D w
  have f : Measurable (fun x => edgeOf m (firstPanel m x)) :=
    ((edge_cont m).comp (first_panel_cont m)).measurable
  rw [hierarchy_unique h (selected_hierarchy hg hb s m),scalarGrid,scalarGrid,add_sub_add_left_eq_sub,
    integral_map (coarse_meas k m).aemeasurable c.aestronglyMeasurable,jointOverlaps,
    integral_map f.aemeasurable c.aestronglyMeasurable,
    integral_map (f:=fun u => F (coarse k u)) f.aemeasurable (c.measurable.comp (coarse_meas k m)).aestronglyMeasurable]
  have j : Integrable (fun x => F (coarse k (edgeOf m (firstPanel m x)))) ρ.toMeasure :=
    tame_int ⟨(c.measurable.comp (coarse_meas k m)).comp f,_,fun _ => scalar_sample_bound hb D w _⟩
  rw [← integral_sub (compact_int (f:=fun x => F (edgeOf m (firstPanel m x))) ρ.toMeasure (c.comp ((edge_cont m).comp (first_panel_cont m)))) j,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=2 * (frameCost β D * (1/((k:ℝ)+1)))) ?_).trans_eq
    (by simp)
  filter_upwards [Measure.support_mem_ae] with x hx
  rw [Real.norm_eq_abs]
  exact coarse_sample hb D w k (u:=edgeOf m (firstPanel m x))
    fun i => selected_nonnegative hg hb s hx i.property.ne

theorem coarse_identification (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (k m : ℕ) :
    ∃! ξ, Hierarchy ((overlapMarginal ρ).map (rounded k)) m ξ := by
  have h := rounded_hierarchy hg hb s k (selected_hierarchy hg hb s m)
  exact ⟨_,h,fun _ a => hierarchy_unique a h⟩

theorem coarse_approximation (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    {L : ℝ} (g : ScalarValue Γ hb D X (overlapMarginal ρ) L) (e : 0 < ε) :
    ∀ᶠ m in atTop, ∀ k : ℕ, ∀ W : CovPanel m → ℝ, WickExtension m W →
    ∀ ξ, Hierarchy ((overlapMarginal ρ).map (rounded k)) m ξ →
      |L - scalarGrid Γ hb D X W ξ| < ε + 2*(frameCost β D * (1/((k:ℝ)+1))) := by
  filter_upwards [eventually_gt_atTop 0,g.2 ε e] with m u a k W w ξ b
  have : NeZero m := ⟨u.ne'⟩
  have p := selected_hierarchy hg hb s m
  rw [hierarchy_unique b (rounded_hierarchy hg hb s k p)]
  exact (abs_sub_le ..).trans_lt (add_lt_add_of_lt_of_le (a _ w _ p) (coarse_comparison hg hb s D w k p))

-- REPORTS
end SK
end
end
#check SK.coarse_comparison
#print axioms SK.coarse_comparison
#check SK.coarse_identification
#print axioms SK.coarse_identification
#check SK.coarse_approximation
#print axioms SK.coarse_approximation
