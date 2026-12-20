module
public import SKRCluster
public import Mathlib.Dynamics.Ergodic.Conservative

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

def shiftBlocks (r : ℕ ↪ ℕ) (A : FullBlocks) : FullBlocks := fun p => A (r p.1,r p.2)

theorem shift_blocks_cont (r : ℕ ↪ ℕ) : Continuous (shiftBlocks r) :=
  continuous_pi fun _ => continuous_apply _

theorem panel_law (h : retainedAlong hg hb N i ρ) (r s : Fin d ↪ ℕ) :
    (ρ.toMeasure.map Prod.fst).map (panelRead r) =
    (ρ.toMeasure.map Prod.fst).map (panelRead s) := by
  have b := congrArg (fun m : Measure (MarkedPanel d) => m.map Prod.fst)
    (retained_label_law h r s (Fin.elim0 : Fin 0 → Fin d))
  rw [Measure.map_map measurable_fst (marked_continuous _ _).measurable,
    Measure.map_map measurable_fst (marked_continuous _ _).measurable] at b
  rw [Measure.map_map (panel_continuous _).measurable measurable_fst,
    Measure.map_map (panel_continuous _).measurable measurable_fst]
  exact b

theorem block_pad_integral (μ : Measure FullBlocks) [IsFiniteMeasure μ] (F : FullBlocks →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, panelWeight F n (panelRead (initialPins n) x) ∂μ)
      atTop (𝓝 (∫ x, F x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖)
  · exact .of_forall fun _ =>
      ((panelWeight F _).continuous.comp (panel_continuous _)).aestronglyMeasurable
  · exact .of_forall fun n => .of_forall fun x =>
      F.norm_coe_le_norm (padBlock (panelRead (initialPins n) x))
  · exact integrable_const _
  · exact .of_forall fun x => F.continuous.continuousAt.tendsto.comp (pad_tendsto x)

theorem block_preserving (h : retainedAlong hg hb N i ρ) (r : ℕ ↪ ℕ) :
    MeasurePreserving (shiftBlocks r) (ρ.toMeasure.map Prod.fst) (ρ.toMeasure.map Prod.fst) := by
  refine ⟨(shift_blocks_cont r).measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  apply tendsto_nhds_unique (block_pad_integral _ F)
  apply (block_pad_integral _ F).congr
  intro n
  let p := initialPins n
  rw [← integral_map (panel_continuous _).measurable.aemeasurable
      (panelWeight F _).continuous.aestronglyMeasurable,
      ← integral_map (panel_continuous _).measurable.aemeasurable
      (panelWeight F _).continuous.aestronglyMeasurable,
      Measure.map_map (panel_continuous _).measurable (shift_blocks_cont r).measurable,
      panel_law h p (p.trans r)]
  rfl

-- REPORTS
end SK
end
end
#check SK.shift_blocks_cont
#print axioms SK.shift_blocks_cont
#check SK.panel_law
#print axioms SK.panel_law
#check SK.block_pad_integral
#print axioms SK.block_pad_integral
#check SK.block_preserving
#print axioms SK.block_preserving
