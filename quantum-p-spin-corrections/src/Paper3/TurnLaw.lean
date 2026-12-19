module

public import Paper3.SignCost
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Interp
variable {μ ν : Measure Loop} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {h f : Loop → ℝ} {δ ε r : ℝ}

def Symmetric (μ : Measure Loop) := MeasurePreserving reflect μ μ
def hull (E : Set (Paths n)) := {w : Paths n | ∃ s : Spin n, turns s w ∈ E}
def reverseAll (w : Paths n) := reflect ∘ w

theorem unit_symmetric (β Γ : ℝ) : Symmetric (unitLaw (bare β Γ)) := by
  refine ⟨flip_meas,?_⟩
  rw [unitLaw,Measure.map_smul,(flip_preserving β Γ).map_eq]
  exact flip_meas.aemeasurable

theorem turns_meas (s : Spin n) : Measurable (turns s) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases hs : s i
  · simp only [turns,hs,ite_true]; exact measurable_pi_apply _
  simp only [turns,hs]
  exact flip_meas.comp (measurable_pi_apply _)

theorem turns_law {μ : Measure Loop} [IsFiniteMeasure μ] (hs : Symmetric μ) (s : Spin n) :
    MeasurePreserving (turns s) (law μ n) (law μ n) := by
  let T (i : Fin n) (x : Loop) := if s i then x else reflect x
  have he (i : Fin n) : MeasurePreserving (T i) μ μ := by
    by_cases h : s i
    · simp only [T,h,ite_true];exact MeasurePreserving.id μ
    simpa [T,h] using (show MeasurePreserving reflect μ μ from hs)
  refine ⟨turns_meas _,?_⟩
  have he' : (fun i => μ.map (T i)) = fun _ => μ := funext fun i => (he i).map_eq
  have : ∀ i, SigmaFinite (μ.map (T i)) := fun i => by rw [(he i).map_eq];infer_instance
  exact (Measure.pi_map_pi (μ:=fun _ => μ) (f:=T) fun i =>
    (he i).measurable.aemeasurable).trans (congrArg Measure.pi he')

theorem hull_meas {E : Set (Paths n)} (he : MeasurableSet E) : MeasurableSet (hull E) := by
  rw [hull,Set.ofPred_exists]
  exact MeasurableSet.iUnion fun s => turns_meas s he

theorem hull_reverse (E : Set (Paths n)) : reverseAll ⁻¹' hull E = hull E := by
  have hh (s : Spin n) (w : Paths n) :
      turns s (reverseAll w) = turns (fun i => !s i) w := by
    funext i
    cases h : s i <;> simp [turns,reverseAll,h,involution _]
  ext w
  constructor
  · rintro ⟨s,h⟩
    exact ⟨fun i => !s i,hh s w ▸ h⟩
  rintro ⟨s,h⟩
  refine ⟨fun i => !s i,?_⟩
  simpa only [hh,Bool.not_not] using h

theorem flip_pair (w : Loop) (z : Time) : pair (reflect w) z = pair w z := by
  simp [pair,flip_value]

theorem bin_reverse {k : ℕ} (β δ : ℝ) (n : ℕ) (y : Mesh k → ℝ) :
    reverseAll ⁻¹' bin β δ n y = bin β δ n y := by
  ext w
  simp only [Set.mem_preimage,bin,Set.mem_ofPred_eq,reverseAll,Thermo.loss,Thermo.site,
    total,Function.comp_apply,err,flip_pair,q]

theorem weight_turn (p : ℕ) (β : ℝ) (s : Spin n) (w : Paths n) :
    weight p β (turns s w) = weight p β w := by
  have he (i : Fin n) (z : Time) : pair (turns s w i) z = pair (w i) z := by
    unfold turns;split <;> simp [flip_pair]
  simp only [weight,cov_integral,q,total,he]
end Paper3.Lap
