module
public import SKPowerMixture

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

def overlapMarginal (ρ : ProbabilityMeasure ReplicaTape) :=
  (ρ : Measure ReplicaTape).map (fun x => x (0,1))

def panelLaw (ρ : ProbabilityMeasure ReplicaTape) (m : ℕ) :=
  (ρ : Measure ReplicaTape).map (firstPanel m)

def linkedLaw (ρ : ProbabilityMeasure ReplicaTape) (m i j : ℕ) :=
  (ρ : Measure ReplicaTape).map (fun x => (firstPanel m x,x (i,j)))

instance marginalProb (ρ : ProbabilityMeasure ReplicaTape) : IsProbabilityMeasure (overlapMarginal ρ) :=
  ((Measure.isProbabilityMeasure_map_iff (measurable_pi_apply _).aemeasurable).2 inferInstance)

instance panelProb (ρ : ProbabilityMeasure ReplicaTape) (m : ℕ) : IsProbabilityMeasure (panelLaw ρ m) :=
  ((Measure.isProbabilityMeasure_map_iff (first_panel_cont m).measurable.aemeasurable).2 inferInstance)

instance linkedProb (ρ : ProbabilityMeasure ReplicaTape) (m i j : ℕ) :
    IsProbabilityMeasure (linkedLaw ρ m i j) :=
  ((Measure.isProbabilityMeasure_map_iff ((first_panel_cont m).measurable.prodMk
    (measurable_pi_apply _)).aemeasurable).2 inferInstance)

def mixedPair (F : ReplicaPanel m → ℝ) (k : ℕ) (z : ReplicaPanel m × ↥Band) :=
  F z.1 * z.2.val ^ k

theorem link_moment (ρ : ProbabilityMeasure ReplicaTape) (i j : ℕ)
    {F : ReplicaPanel m → ℝ} (h : Continuous F) (k : ℕ) :
    (∫ z, mixedPair F k z ∂linkedLaw ρ m i j) =
    ∫ x, F (firstPanel m x) * pairRead x i j ^ k ∂(ρ : Measure ReplicaTape) := by
  have u : Continuous (mixedPair F k) := by unfold mixedPair;fun_prop
  rw [linkedLaw,integral_map ((first_panel_cont m).measurable.prodMk
    (measurable_pi_apply _)).aemeasurable u.aestronglyMeasurable]
  rfl

theorem independent_moment (ρ : ProbabilityMeasure ReplicaTape)
    {F : ReplicaPanel m → ℝ} (h : Continuous F) (k : ℕ) :
    (∫ z, mixedPair F k z ∂(panelLaw ρ m).prod (overlapMarginal ρ)) =
    panelMean ρ F * (∫ x, pairRead x 0 1 ^ k ∂(ρ : Measure ReplicaTape)) := by
  have u : Continuous (fun x : ↥Band => x.val ^ k) := by fun_prop
  unfold mixedPair
  rw [integral_prod_mul F (fun x : ↥Band => x.val ^ k),panelLaw,overlapMarginal,integral_map (first_panel_cont m).measurable.aemeasurable
    h.aestronglyMeasurable,integral_map (show Measurable (fun x : ReplicaTape => x (0,1)) from measurable_pi_apply _).aemeasurable u.aestronglyMeasurable]
  rfl

-- REPORTS
end SK
end
end
#check SK.link_moment
#print axioms SK.link_moment
#check SK.independent_moment
#print axioms SK.independent_moment
