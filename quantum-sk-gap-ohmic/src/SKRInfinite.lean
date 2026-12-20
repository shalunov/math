module
public import SKRWeight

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

def initialPins (n : ℕ) : Fin n ↪ ℕ := ⟨Fin.val,Fin.val_injective⟩

def padBlock (B : PinPanel n) : FullBlocks := fun p =>
  if h : p.1 < n then if k : p.2 < n then B (⟨p.1,h⟩,⟨p.2,k⟩) else 0 else 0

theorem pad_continuous (n : ℕ) : Continuous (padBlock (n:=n)) := by
  apply continuous_pi
  intro a
  unfold padBlock
  split_ifs <;> first | exact continuous_apply _ | exact continuous_const

theorem pad_tendsto (A : FullBlocks) :
    Tendsto (fun n => padBlock (panelRead (initialPins n) A)) atTop (𝓝 A) := by
  apply tendsto_pi_nhds.mpr
  intro p
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop p.1,eventually_gt_atTop p.2] with n a b
  simp only [padBlock,dif_pos a,dif_pos b]
  rfl

def panelWeight (F : FullBlocks →ᵇ ℝ) (n : ℕ) : PinPanel n →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun A => F (padBlock A))
    (F.continuous.comp (pad_continuous n)) ‖F‖ (fun _ => F.norm_coe_le_norm _)

theorem panel_weight_limit (ρ : ProbabilityMeasure CloneRetained) (F : FullBlocks →ᵇ ℝ)
    (b : Bool) (k : CloneMomentKey) :
    Tendsto (fun n => ∫ x, panelWeight F n (panelRead (initialPins n) x.1) *
      labelMoment b k x ∂ρ.toMeasure) atTop (𝓝 (∫ x, F x.1 * labelMoment b k x ∂ρ.toMeasure)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖)
  · exact .of_forall fun n => (((panelWeight F n).continuous.comp
      ((panel_continuous _).comp continuous_fst)).mul (label_cont b k)).aestronglyMeasurable
  · refine .of_forall fun n => .of_forall fun x => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact label_cap b k x)).trans
      (F.norm_coe_le_norm (padBlock (panelRead (initialPins n) x.1)))
  · exact integrable_const _
  · exact .of_forall fun x => (F.continuous.continuousAt.tendsto.comp (pad_tendsto x.1)).mul
      tendsto_const_nhds

theorem paired_full_test (h : retainedAlong hg hb N i ρ) (k : CloneMomentKey) (F : FullBlocks →ᵇ ℝ) :
    (∫ x, F x.1 * labelMoment true k x ∂ρ.toMeasure) =
    ∫ x, F x.1 * labelMoment false k x ∂ρ.toMeasure := by
  apply tendsto_nhds_unique (panel_weight_limit ρ F true k)
  apply (panel_weight_limit ρ F false k).congr'
  obtain ⟨m,l⟩ := k
  filter_upwards [eventually_all.mpr (fun j => eventually_gt_atTop (l j))] with n hn
  exact (paired_panel_test h (initialPins n) (fun j : Fin m => ⟨l j,hn j⟩) (panelWeight F n)).symm

abbrev blockField := MeasurableSpace.comap (Prod.fst : CloneRetained → FullBlocks) inferInstance

theorem conditional_all_blocks (h : retainedAlong hg hb N i ρ) (k : CloneMomentKey) :
    ρ.toMeasure[labelMoment true k | blockField] =ᵐ[ρ.toMeasure]
    ρ.toMeasure[labelMoment false k | blockField] :=
  clone_conditional_mean_from_continuous_test ρ.toMeasure measurable_fst (label_cont true k).measurable
    (label_cont false k).measurable (label_cap true k) (label_cap false k) (paired_full_test h k)

-- REPORTS
end SK
end
end
#check SK.pad_continuous
#print axioms SK.pad_continuous
#check SK.pad_tendsto
#print axioms SK.pad_tendsto
#check SK.panel_weight_limit
#print axioms SK.panel_weight_limit
#check SK.paired_full_test
#print axioms SK.paired_full_test
#check SK.conditional_all_blocks
#print axioms SK.conditional_all_blocks
