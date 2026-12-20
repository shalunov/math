module
public import SKBandRectangles

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

abbrev Arcs (m : ℕ) := {e : Fin m × Fin m // e.1.val < e.2.val}
abbrev Edges (m : ℕ) := Arcs m → ↥Band

def edgeOf (m : ℕ) (x : ReplicaPanel m) : Edges m := fun p => x p.val

def gridOf (u : Edges m) : GridCut :=
  fun i j => if h : i < j ∧ j < m then
    (u ⟨(⟨i,h.1.trans h.2⟩,⟨j,h.2⟩),h.1⟩).val else -1

def jointOverlaps (ρ : ProbabilityMeasure ReplicaTape) (m : ℕ) :=
  ρ.toMeasure.map (fun x => edgeOf m (firstPanel m x))

theorem edge_cont (m : ℕ) : Continuous (edgeOf m) := by unfold edgeOf;fun_prop

instance jointProb (ρ : ProbabilityMeasure ReplicaTape) (m : ℕ) :
    IsProbabilityMeasure (jointOverlaps ρ m) :=
  ((Measure.isProbabilityMeasure_map_iff ((edge_cont m).comp (first_panel_cont m)).measurable.aemeasurable).2 inferInstance)

theorem grid_event (u : Edges m) :
    (fun x => edgeOf m (firstPanel m x)) ⁻¹' Set.Ici u = upperRect m (gridOf u) := by
  ext x
  change (∀ e, u e ≤ edgeOf m (firstPanel m x) e) ↔ _
  constructor
  · intro a j h i t
    rw [gridOf,dif_pos (show i < j ∧ j < m from ⟨t,h⟩)]
    exact a ⟨(⟨i,t.trans h⟩,⟨j,h⟩),t⟩
  intro a e
  have r := a e.val.2 e.val.2.isLt e.val.1 e.property
  rw [gridOf,dif_pos (show e.val.1.val < e.val.2.val ∧ e.val.2.val < m from
    ⟨e.property,e.val.2.isLt⟩)] at r
  exact r

def Hierarchy (α : Measure ↥Band) (m : ℕ) (ν : Measure (Edges m)) :=
  IsProbabilityMeasure ν ∧ ∀ u : Edges m, ν.real (Set.Ici u) = cascadeRead α m (gridOf u)

theorem hierarchy_unique {α : Measure ↥Band} {μ ν : Measure (Edges m)}
    (u : Hierarchy α m μ) (w : Hierarchy α m ν) : μ = ν := by
  have := u.1
  have := w.1
  exact band_ext fun t => (u.2 t).trans (w.2 t).symm

theorem selected_hierarchy (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ) (m : ℕ) :
    Hierarchy (overlapMarginal ρ) m (jointOverlaps ρ m) := by
  refine ⟨inferInstance,fun u => ?_⟩
  rw [jointOverlaps,measureReal_def,Measure.map_apply (show Measurable
    (fun x => edgeOf m (firstPanel m x)) from ((edge_cont m).comp (first_panel_cont m)).measurable)
    isClosed_Ici.measurableSet,grid_event]
  exact hierarchy_law hg hb s m _

theorem joint_identification (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    (m : ℕ) :
    ∃! ν : Measure (Edges m), Hierarchy (overlapMarginal ρ) m ν := by
  have g := selected_hierarchy hg hb s m
  exact ⟨_,g,fun _ h => hierarchy_unique h g⟩

theorem hierarchy_integral (hg : 0 ≤ Γ) (hb : 0 < β) (s : SelectedArray Γ β γ X N v ρ)
    {ν : Measure (Edges m)} (u : Hierarchy (overlapMarginal ρ) m ν) (F : Edges m → ℝ) (h : Continuous F) :
    Tendsto (fun i => replicaAvg β Γ γ X (N i) (v i) (F ∘ edgeOf m)) atTop (𝓝 (∫ z, F z ∂ν)) := by
  rw [hierarchy_unique u (selected_hierarchy hg hb s m),jointOverlaps,
    integral_map (show Measurable (fun x => edgeOf m (firstPanel m x)) from ((edge_cont m).comp (first_panel_cont m)).measurable).aemeasurable h.aestronglyMeasurable]
  exact s.sample Fin.val Fin.val_injective _ (h.comp (edge_cont m))

-- REPORTS
end SK
end
end
#check SK.edge_cont
#print axioms SK.edge_cont
#check SK.grid_event
#print axioms SK.grid_event
#check SK.hierarchy_unique
#print axioms SK.hierarchy_unique
#check SK.selected_hierarchy
#print axioms SK.selected_hierarchy
#check SK.joint_identification
#print axioms SK.joint_identification
#check SK.hierarchy_integral
#print axioms SK.hierarchy_integral
