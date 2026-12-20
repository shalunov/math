module
public import SKDSample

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

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}

def unweightedKernel (hg : 0 ≤ Γ) (hb : 0 < β) (n d : ℕ) :
    Kernel (Sample n) (Fin d → Duo n 1) :=
  ⟨fun J => bathSample Γ β J d,sequence_meas (pair_meas hg hb n) (pair_before_prob hg hb) d⟩

instance unweighted_markov (hg : 0 ≤ Γ) (hb : 0 < β) (n d : ℕ) :
    IsMarkovKernel (unweightedKernel hg hb n d) := by
  constructor
  intro J
  have := pair_before_prob hg hb J
  change IsProbabilityMeasure (bathSample Γ β J d)
  infer_instance

def bathTuple (hg : 0 ≤ Γ) (hb : 0 < β) (n d : ℕ) :=
  disorder n ⊗ₘ unweightedKernel hg hb n d

instance bath_tuple_prob (hg : 0 ≤ Γ) (hb : 0 < β) (n d : ℕ) :
    IsProbabilityMeasure (bathTuple hg hb n d) := by unfold bathTuple;infer_instance

def barePanel (β : ℝ) (n d : ℕ) (z : Sample n × (Fin d → Duo n 1)) : PinPanel d :=
  (decodeMarked (lastSpin n) (Fin.elim0 : Fin 0 → Fin d) (readMany d (stitch β) z.2)).1

theorem bare_panel_meas (β : ℝ) (n d : ℕ) : Measurable (barePanel β n d) :=
  ((decode_marked_meas (lastSpin n) (Fin.elim0 : Fin 0 → Fin d)).comp
    ((read_many_meas _ (stitch_m β)).comp measurable_snd)).fst

def barePanelLaw (hg : 0 ≤ Γ) (hb : 0 < β) (n d : ℕ) :=
  measuredPush (bathTuple hg hb n d) (bare_panel_meas β n d)

def markedProjection (d : ℕ) (x : CloneRetained) := panelRead (initialPins d) x.1

theorem marked_proj_cont (d : ℕ) : Continuous (markedProjection d) :=
  (panel_continuous _).comp continuous_fst

theorem bare_panel_eval (hg : 0 ≤ Γ) (hb : 0 < β) (n d : ℕ) {F : PinPanel d → ℝ} (b : Tame F) :
    (∫ A, F A ∂(barePanelLaw hg hb n d).toMeasure) =
      deletedTest Γ β n (Fin.elim0 : Fin 0 → Fin d) (fun p => F p.1) := by
  rw [barePanelLaw,measuredPush,ProbabilityMeasure.coe_mk,integral_map
    (bare_panel_meas β n d).aemeasurable b.1.aestronglyMeasurable,bathTuple,
    Measure.integral_compProd (tame_int (pair_tame b (bare_panel_meas β n d)))]
  rfl

theorem bare_event_compare (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    {U : Set (PinPanel d)} (e : MeasurableSet U) :
    (cloneRetainedLaw hg hb 0 0 (lastSpin n)).toMeasure.real (markedProjection d ⁻¹' U) ∈
      Set.Icc (Real.exp (-rowBudget d β) * (barePanelLaw hg hb n d).toMeasure.real U)
        (Real.exp (rowBudget d β) * (barePanelLaw hg hb n d).toMeasure.real U) := by
  have p := event_comparison hg hb hn (initialPins d) (Fin.elim0 : Fin 0 → Fin d)
    (U:=Prod.fst ⁻¹' U) (measurable_fst e)
  have b : Tame (U.indicator (1 : PinPanel d → ℝ)) :=
    ⟨measurable_const.indicator e,1,by intro x;simp only [indicator];split <;> norm_num⟩
  rw [← integral_indicator_one e,bare_panel_eval hg hb n d b]
  exact p

-- REPORTS
end SK
end
end
#check SK.bare_panel_meas
#print axioms SK.bare_panel_meas
#check SK.marked_proj_cont
#print axioms SK.marked_proj_cont
#check SK.bare_panel_eval
#print axioms SK.bare_panel_eval
#check SK.bare_event_compare
#print axioms SK.bare_event_compare
