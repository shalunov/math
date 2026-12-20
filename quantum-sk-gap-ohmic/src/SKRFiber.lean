module
public import SKRInfinite
public import Mathlib.Probability.Kernel.CondDistrib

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

open scoped ProbabilityTheory
abbrev TestTable := CloneMomentKey → (↥Band × ↥Band)

instance testTableNonempty : Nonempty TestTable :=
  ⟨fun _ => (⟨0,by constructor <;> norm_num⟩,⟨0,by constructor <;> norm_num⟩)⟩

abbrev tableLaw (ρ : ProbabilityMeasure CloneRetained) : Kernel FullBlocks TestTable :=
  condDistrib Prod.snd Prod.fst ρ.toMeasure

theorem table_exact (ρ : ProbabilityMeasure CloneRetained) :
    ρ.toMeasure.map Prod.fst ⊗ₘ tableLaw ρ = ρ.toMeasure := by
  unfold tableLaw
  rw [compProd_map_condDistrib measurable_fst.aemeasurable measurable_snd.aemeasurable]
  exact Measure.map_id

def restoredMean (ρ : ProbabilityMeasure CloneRetained) (x : CloneRetained) (k : CloneMomentKey) :=
  ρ.toMeasure[labelMoment true k | blockField] x

def onFiber (ρ : ProbabilityMeasure CloneRetained) (x : CloneRetained) :=
  (∀ᵐ u ∂tableLaw ρ x.1, (x.1,u) ∈ ρ.toMeasure.support) ∧
    ∀ k, restoredMean ρ x k = ∫ u, (u k).2.val ∂tableLaw ρ x.1

theorem on_fiber (h : retainedAlong hg hb N i ρ) : ∀ᵐ x ∂ρ.toMeasure, onFiber ρ x := by
  have b : ∀ᵐ x ∂ρ.toMeasure.map Prod.fst ⊗ₘ tableLaw ρ, x ∈ ρ.toMeasure.support := by
    rw [table_exact]
    exact Measure.support_mem_ae
  refine Eventually.and (ae_of_ae_map measurable_fst.aemeasurable (Measure.ae_ae_of_ae_compProd b))
    (ae_all_iff.mpr fun k => ?_)
  have t : Integrable (labelMoment false k) ρ.toMeasure :=
    (integrable_const (1:ℝ)).mono' (label_cont false k).aestronglyMeasurable
      (.of_forall fun x => (Real.norm_eq_abs _).trans_le (label_cap false k x))
  exact (conditional_all_blocks h k).trans (condExp_ae_eq_integral_condDistrib
    measurable_fst measurable_snd.aemeasurable (f:=fun u : TestTable => (u k).2.val)
    (by fun_prop) t)

theorem support_panel (h : retainedAlong hg hb N i ρ)
    (r : Fin d ↪ ℕ) (l : Fin m → Fin d) {x : CloneRetained} (s : x ∈ ρ.toMeasure.support) :
    markedRead r l x ∈ (ρ.toMeasure.map (markedRead (initialPins d) l)).support := by
  rw [← retained_label_law h r,Measure.mem_support_iff_forall]
  intro U hu
  obtain ⟨V,v,w,a⟩ := mem_nhds_iff.mp hu
  apply lt_of_lt_of_le _ (measure_mono v)
  rw [Measure.map_apply (marked_continuous r l).measurable w.measurableSet]
  exact (Measure.mem_support_iff_forall x).mp s _ ((marked_continuous r l).continuousAt
    (w.mem_nhds a))

-- REPORTS
end SK
end
end
#check SK.table_exact
#print axioms SK.table_exact
#check SK.on_fiber
#print axioms SK.on_fiber
#check SK.support_panel
#print axioms SK.support_panel
