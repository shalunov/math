module
public import SKDHitPassage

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

theorem tends_meas {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {F : ℕ → P → E} {G : P → E} (f : ∀ n, Measurable (F n)) (g : Measurable G) :
    MeasurableSet {x | Tendsto (fun n => F n x) atTop (𝓝 (G x))} := by
  have e : {x | Tendsto (fun n => F n x) atTop (𝓝 (G x))} = {x | Tendsto (fun n => dist (F n x) (G x)) atTop (𝓝 (0:ℝ))} := Set.ext fun _ => tendsto_iff_dist_tendsto_zero
  rw [e]
  exact measurableSet_tendsto (𝓝 (0:ℝ)) (f:=fun n x => dist (F n x) (G x)) (fun n => (f n).dist g)

theorem scan_meas (hb : 0 < β) :
    MeasurableSet {u : BiasTape | scanGood hb (physicalSearch hb) u} := by
  unfold scanGood
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => ?_
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter fun d => ?_
  have k (n : ℕ) (i : Fin d) : Measurable (fun u : BiasTape => physicalSearch hb j d n u.1 i) :=
    (choice_meas hb j i.val n).comp measurable_fst
  have t : MeasurableSet {u : BiasTape | ∀ i : Fin d,
      Tendsto (fun n => pinnedBias hb (physicalSearch hb j d n u.1 i) u) atTop
        (𝓝 (pinnedBias hb j u))} := by
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    exact tends_meas (fun n => variable_eval (K:=pinnedBias hb) (k n i) (pinned_bias_meas hb))
      (pinned_bias_meas hb j)
  have r (n : ℕ) : Measurable (fun u : BiasTape => panelRead (physicalSearch hb j d n u.1) u.1) := by
    apply measurable_pi_lambda
    rintro ⟨i,l⟩
    refine variable_eval (K:=fun a (u : BiasTape) => u.1 (a,physicalSearch hb j d n u.1 l)) (k n i)
      (fun a => ?_)
    exact variable_eval (K:=fun b (u : BiasTape) => u.1 (a,b)) (k n l)
      (fun _ => (measurable_pi_apply _).comp measurable_fst)
  have s : Measurable (fun u : BiasTape => physicalSplit hb (blockCompletion u.1) j d) := by
    apply measurable_pi_lambda
    intro i
    unfold physicalSplit splitPanel
    split
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact ((radius_measurable hb j).comp measurable_fst).smul measurable_const
  exact (tends_meas r s).inter t

-- REPORTS
end SK
end
end
#check SK.tends_meas
#print axioms SK.tends_meas
#check SK.scan_meas
#print axioms SK.scan_meas
