module
public import SKRSampled
public import SKClonePressureTailConcentration
public import SKCloneDynamicApproximation
public import SKCloneResidualCutoff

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

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

def exactOpenPanel (B : PinPanel d) (ε : ℝ) : Set (PinPanel d × ↥Band) :=
  {y | ∀ j, ‖y.1 j - B j‖ < ε}

theorem panel_open (B : PinPanel d) (ε : ℝ) : IsOpen (exactOpenPanel B ε) := by
  unfold exactOpenPanel
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt
    ((((continuous_apply j).comp continuous_fst).sub continuous_const).norm) continuous_const

theorem original_panel_positive (h : retainedAlong hg hb N i ρ) (a : sampledPhysical Γ hb ρ x)
    (j d : ℕ) {ε : ℝ} (l : 0 < ε) :
    0 < liminf (fun k => ∫⁻ g : Sample (N k), Measure.pi
      (fun _ : Fin d => gibbsLoops (energy g) Γ β)
      (cloneExactGroupWindow β (physicalSplit hb x j d) ε) ∂disorder (N k)) atTop := by
  obtain ⟨z,_,b⟩ := physical_window h a j (id : Fin d → Fin d)
  have e : (physicalSplit hb x j d,z) ∈ exactOpenPanel (physicalSplit hb x j d) ε := by
    intro w
    simp only [sub_self,norm_zero]; exact l
  exact b _ (panel_open ..) e

theorem original_prior_positive (h : retainedAlong hg hb N i ρ) (a : sampledPhysical Γ hb ρ x)
    (j d : ℕ) {ε : ℝ} (l : 0 < ε) :
    ∀ᶠ k in atTop, cloneFreeGroup (N k) (Fin d) Γ β
      (cloneExactGroupWindow β (physicalSplit hb x j d) ε) ≠ 0 := by
  filter_upwards [eventually_lt_of_lt_liminf (original_panel_positive h a j d l)] with k p
  intro v
  have g := fun g : Sample (N k) => clone_restricted_actual_null hg hb g v
  simp only [g,lintegral_zero,lt_self_iff_false] at p

def splitEnd (hb : 0 < β) (x : CloneRetained) (j : ℕ) (q : ℝ) :=
  max (cloneActualDualRadius hb x j) q

def splitResidual (hb : 0 < β) (x : CloneRetained) (j : ℕ) (q : ℝ) :=
  x.1 (j,j) - splitEnd hb x j q • probeMark hb 0

theorem split_residual_positive (h : retainedAlong hg hb N i ρ) (a : sampledPhysical Γ hb ρ x)
    {α : Measure ↥Band} {z : ↥Band} (c : AdmissibleTop hb (x.1 (j,j)) α z) :
    positiveClock (splitResidual hb x j z.val) := by
  unfold splitResidual splitEnd
  rcases le_total (cloneActualDualRadius hb x j) z.val with e|e
  · rw [max_eq_right e]
    exact c.2.2
  · rw [max_eq_left e]
    exact physical_split_positive h a.1 (a.2.2.1 j).1 (a.2.2.1 j).2

theorem finite_window_input (h : retainedAlong hg hb N i ρ) (a : sampledPhysical Γ hb ρ x)
    (j d : ℕ) (T : ℝ) {ε : ℝ} (l : 0 < ε) :
    let D := x.1 (j,j)
    let P := probeMark hb 0
    let A := D - T • P
    ∃ (r : ℕ) (u : Fin r → ClockVector), Orthonormal ℝ u ∧
      cloneClockOne ∈ Submodule.span ℝ (Set.range u) ∧ ‖A-cloneDynamicFiniteKernel u A‖ < ε/2 ∧
    ∀ᶠ k in atTop, cloneFreeGroup (N k) (Fin d) Γ β
      (cloneExactGroupWindow β (cloneGroupTerminal d P (cloneFiniteTerminalCenter hb T u A)
        (cloneActualDualRadius hb x j)) ε) ≠ 0 := by
  intro D P A
  obtain ⟨r,u,g,t,b⟩ := clone_dynamic_clock_strong_approx A (half_pos l)
  refine ⟨r,u,g,t,b,?_⟩
  filter_upwards [original_prior_positive h a j d (half_pos l)] with k e
  apply mt (measure_mono_null ?_) e
  intro y v i'
  have w : y ∈ cloneExactGroupWindow β (cloneGroupTerminal d P (T • P+A)
      (cloneActualDualRadius hb x j)) (ε/2) := by
    rw [show T • P+A = D by unfold A; abel]
    exact v
  exact (clone_actual_group_window_transfer β _ T _ P A (cloneDynamicFiniteKernel u A) w i').trans_lt
    (show ε/2+‖A-cloneDynamicFiniteKernel u A‖ < ε by linarith)

-- REPORTS
end SK
end
end
#check SK.panel_open
#print axioms SK.panel_open
#check SK.original_panel_positive
#print axioms SK.original_panel_positive
#check SK.original_prior_positive
#print axioms SK.original_prior_positive
#check SK.split_residual_positive
#print axioms SK.split_residual_positive
#check SK.finite_window_input
#print axioms SK.finite_window_input
