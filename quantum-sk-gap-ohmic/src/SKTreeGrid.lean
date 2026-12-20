module
public import SKTreeRealization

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

def spinTreeLog (Γ : ℝ) (hb : 0 < β) (D X : Kern) (z : ↥Band) (k m : ℕ) (x : ReplicaTape) :=
  ∫ y : Fin m → History 1, wickValue (flat m) (fun _ => 0) (zTree hb D z x k y)
    ∂iidPaths (ringLaw Γ β X) m

def costTreeLog (β : ℝ) (D : Kern) (z : ↥Band) (k m : ℕ) (x : ReplicaTape) :=
  wickValue (flat m) (fun _ => 0) (yTree β D z x k m)

def treeGrid (Γ : ℝ) (hb : 0 < β) (D X : Kern) (z : ↥Band) (ρ : ProbabilityMeasure ReplicaTape)
    (k m : ℕ) :=
  ringFree Γ β X + ∫ x, spinTreeLog Γ hb D X z k m x - costTreeLog β D z k m x ∂ρ.toMeasure

theorem tree_grid_eq [NeZero m] (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) (k : ℕ)
    {ξ : Measure (Edges m)} (h : Hierarchy ((overlapMarginal ρ).map (rounded k)) m ξ)
    (w : WickExtension m W) :
    treeGrid Γ hb D X z ρ k m = scalarGrid Γ hb D X W ξ := by
  have := ring_prob hg hb X
  have c := scalar_sample_cont (ν:=ringLaw Γ β X) hb D w
  have f : Measurable (fun x => edgeOf m (firstPanel m x)) :=
    ((edge_cont m).comp (first_panel_cont m)).measurable
  rw [hierarchy_unique h (rounded_hierarchy hg hb s k (selected_hierarchy hg hb s m)),
    treeGrid,scalarGrid,integral_map (coarse_meas k m).aemeasurable c.aestronglyMeasurable,jointOverlaps,
    integral_map (f:=fun u => scalarSample hb D (ringLaw Γ β X) W (coarse k u)) f.aemeasurable
      (c.measurable.comp (coarse_meas k m)).aestronglyMeasurable]
  apply congrArg (ringFree Γ β X + ·)
  apply integral_congr_ae
  filter_upwards [Measure.support_mem_ae] with x hx
  have p := tree_realization hg hb s hx a k w
  obtain ⟨y,_⟩ := (Eventually.of_forall (fun _ : Fin m → History 1 => trivial) :
    ∀ᵐ _ ∂iidPaths (ringLaw Γ β X) m, True).exists
  unfold scalarSample spinTreeLog costTreeLog
  exact congrArg₂ (· - ·) (integral_congr_ae (Eventually.of_forall fun t => (p t).1.symm)) (p y).2.symm

theorem tree_approximation (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z)
    {L : ℝ} (g : ScalarValue Γ hb D X (overlapMarginal ρ) L) (e : 0 < ε) :
    ∀ᶠ m in atTop, ∀ k : ℕ, |L-treeGrid Γ hb D X z ρ k m| <
      ε + 2*(frameCost β D * (1/((k:ℝ)+1))) := by
  filter_upwards [eventually_gt_atTop 0,coarse_approximation hg hb s g e] with m u p k
  have : NeZero m := ⟨u.ne'⟩
  obtain ⟨W,w⟩ := wick_extension m
  obtain ⟨ξ,h,_⟩ := coarse_identification hg hb s k m
  rw [tree_grid_eq hg hb s a k h w]
  exact p k W w ξ h

-- REPORTS
end SK
end
end
#check SK.tree_grid_eq
#print axioms SK.tree_grid_eq
#check SK.tree_approximation
#print axioms SK.tree_approximation
