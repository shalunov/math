module
public import SKRPanel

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

def labelMoment (b : Bool) (k : CloneMomentKey) (x : CloneRetained) : ℝ :=
  if b then (x.2 k).1.val else (x.2 k).2.val

def panelMoment (b : Bool) (x : MarkedPanel d) : ℝ :=
  if b then x.2.1.val else x.2.2.val

theorem panel_moment_cont (b : Bool) (d : ℕ) : Continuous (panelMoment (d:=d) b) := by
  unfold panelMoment
  split <;> fun_prop

theorem label_cont (b : Bool) (k : CloneMomentKey) : Continuous (labelMoment b k) := by
  unfold labelMoment
  split <;> fun_prop

theorem label_cap (b : Bool) (k : CloneMomentKey) (x : CloneRetained) :
    |labelMoment b k x| ≤ 1 := by
  cases b
  · exact abs_le.mpr (x.2 k).2.property
  · exact abs_le.mpr (x.2 k).1.property

theorem weight_tame {A : Type} [MeasurableSpace A] [TopologicalSpace A] [BorelSpace A]
    (F : A →ᵇ ℝ) : Tame (F : A → ℝ) :=
  ⟨F.continuous.measurable,‖F‖,fun x => (Real.norm_eq_abs _).symm.trans_le
      (BoundedContinuousFunction.norm_coe_le_norm F x)⟩

theorem panel_weight_tame (F : PinPanel d →ᵇ ℝ) (b : Bool) :
    Tame (fun x : MarkedPanel d => F x.1 * panelMoment b x) := by
  apply tame_mul (pair_tame (r:=Prod.fst) (weight_tame F) measurable_fst)
  refine ⟨(panel_moment_cont ..).measurable,1,fun x => ?_⟩
  cases b
  · exact abs_le.mpr x.2.2.property
  · exact abs_le.mpr x.2.1.property

theorem paired_panel_test (h : retainedAlong hg hb N i ρ)
    (r : Fin d ↪ ℕ) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) :
    (∫ x, F (panelRead r x.1) * labelMoment true (cloneGlobalMomentKey r l) x ∂ρ.toMeasure) =
    ∫ x, F (panelRead r x.1) * labelMoment false (cloneGlobalMomentKey r l) x ∂ρ.toMeasure := by
  let A := fun (b : Bool) (z : MarkedPanel d) => F z.1 * panelMoment b z
  have k (b : Bool) := mark_test_limit h (((F.continuous.comp continuous_fst).mul
      (panel_moment_cont b d)).comp (marked_continuous r l))
    (pair_tame (f:=A b) (panel_weight_tame F b) (marked_continuous r l).measurable)
  apply tendsto_nhds_unique (k true)
  apply (k false).congr
  intro j
  change (∫ x, A false (markedRead r l x) ∂(cloneRetainedLaw hg hb 0 0 (i j)).toMeasure) =
    ∫ x, A true (markedRead r l x) ∂(cloneRetainedLaw hg hb 0 0 (i j)).toMeasure
  rw [read_marked_finite hg hb (i j) r l (panel_weight_tame F false),
    read_marked_finite hg hb (i j) r l (panel_weight_tame F true)]
  symm
  exact clone_actual_site_restoration_to_empirical hg hb 0 0 l F
    (F.continuous.measurable.comp (measurable_pi_lambda _ (fun a => clone_panel_full_meas β a.1 a.2)))
    (norm_nonneg F) (fun _ => (Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm _)) (i j)

-- REPORTS
end SK
end
end
#check SK.panel_moment_cont
#print axioms SK.panel_moment_cont
#check SK.label_cont
#print axioms SK.label_cont
#check SK.label_cap
#print axioms SK.label_cap
#check SK.weight_tame
#print axioms SK.weight_tame
#check SK.panel_weight_tame
#print axioms SK.panel_weight_tame
#check SK.paired_panel_test
#print axioms SK.paired_panel_test
