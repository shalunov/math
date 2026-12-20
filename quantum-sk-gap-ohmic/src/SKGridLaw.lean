module
public import SKGridLimit
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Portmanteau

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}

def ticks (β : ℝ) : Set ℝ :=
  Icc 0 β ∩ Set.range (fun p : ℕ × ℕ => node β p.1 p.2)
abbrev Tick (β : ℝ) := ↥(ticks β)
instance tickCountable (β : ℝ) : Countable (Tick β) :=
  (show (ticks β).Countable from (Set.countable_range _).mono Set.inter_subset_right).to_subtype

abbrev Band := Set.Icc (-1:ℝ) 1
abbrev GridSpace (β : ℝ) := (Tick β × Tick β) → ↥Band

def readQ {β : ℝ} (z : GridSpace β) (t s : Tick β) : ℝ := (z (t,s)).val

theorem read_cont {β : ℝ} (t s : Tick β) : Continuous (fun z : GridSpace β => readQ z t s) :=
  continuous_subtype_val.comp (continuous_apply _)

theorem Q_cap (p : History n) (t v : ℝ) : |Q p t v| ≤ 1 := by
  by_cases h : 0 < n
  · exact overlap_le h _ _
  obtain rfl : n = 0 := by omega
  simp [Q,overlap]

def observeGrid (β : ℝ) (p : History n) : GridSpace β :=
  fun q => ⟨Q p q.1 q.2,abs_le.mp (Q_cap ..)⟩

theorem observe_grid_meas (β : ℝ) (n : ℕ) : Measurable (observeGrid (n := n) β) :=
  measurable_pi_lambda _ (fun _ => (Q_meas _ _ _).subtype_mk)

variable {Γ β : ℝ}

def gridLaw (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ) : ProbabilityMeasure (GridSpace β) :=
  (show ProbabilityMeasure (History n) from ⟨annealed n Γ β,annealed_prob hg hb.le n⟩).map
    (observe_grid_meas β n).aemeasurable

structure GridLimit (hg : 0 ≤ Γ) (hb : 0 < β) (μ : ProbabilityMeasure (GridSpace β)) : Prop where
  subsequence : ∃ N : ℕ → ℕ, Tendsto N atTop atTop ∧
    Tendsto (fun k => gridLaw hg hb (N k)) atTop (𝓝 μ)

theorem grid_compact (hg : 0 ≤ Γ) (hb : 0 < β) (N : ℕ → ℕ) (hn : Tendsto N atTop atTop) :
    ∃ μ : ProbabilityMeasure (GridSpace β), GridLimit hg hb μ ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => gridLaw hg hb (N (φ k))) atTop (𝓝 μ) := by
  obtain ⟨μ,φ,h,t⟩ := CompactSpace.tendsto_subseq (fun k => gridLaw hg hb (N k))
  exact ⟨μ,⟨N ∘ φ,hn.comp h.tendsto_atTop,t⟩,φ,h,t⟩

theorem grid_integral (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ) {f : GridSpace β → ℝ}
    (hf : Continuous f) :
    (∫ z, f z ∂(gridLaw hg hb n : Measure (GridSpace β))) =
    ∫ p, f (observeGrid β p) ∂annealed n Γ β := by
  rw [gridLaw,ProbabilityMeasure.toMeasure_map,integral_map (observe_grid_meas _ _).aemeasurable
    hf.aestronglyMeasurable]
  rfl

theorem grid_push (hg : 0 ≤ Γ) (hb : 0 < β) (n : ℕ) {s : Set (GridSpace β)}
    (hs : MeasurableSet s) :
    (gridLaw hg hb n : Measure (GridSpace β)) s =
    annealed n Γ β (observeGrid β ⁻¹' s) := by
  rw [gridLaw,ProbabilityMeasure.toMeasure_map,Measure.map_apply (observe_grid_meas _ _) hs]
  rfl

-- REPORTS
end SK
end
end
#check SK.read_cont
#print axioms SK.read_cont
#check SK.Q_cap
#print axioms SK.Q_cap
#check SK.observe_grid_meas
#print axioms SK.observe_grid_meas
#check SK.grid_compact
#print axioms SK.grid_compact
#check SK.grid_integral
#print axioms SK.grid_integral
#check SK.grid_push
#print axioms SK.grid_push
