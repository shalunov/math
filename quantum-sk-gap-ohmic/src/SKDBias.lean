module
public import SKDMoments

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

abbrev BiasRow := ℕ → ℝ
abbrev BiasTape := FullBlocks × BiasRow

def pinnedBias (hb : 0 < β) (j : ℕ) (u : BiasTape) : PointBias :=
  (u.1 (j,j),cloneActualDualRadius hb (blockCompletion u.1) j,u.2 j)

def biasWord (Γ : ℝ) (hb : 0 < β) (r : Fin d ↪ ℕ) (l : Fin m → Fin d) (u : BiasTape) :=
  ∏ i, fieldPower Γ hb (Finset.univ.filter (fun a : Fin m => l a = i)).card (pinnedBias hb (r i) u)

theorem pinned_bias_meas (hb : 0 < β) (j : ℕ) : Measurable (pinnedBias hb j) :=
  ((measurable_pi_apply _).comp measurable_fst).prodMk
    (((radius_measurable hb j).comp measurable_fst).prodMk ((measurable_pi_apply _).comp measurable_snd))

theorem bias_cap (hg : 0 ≤ Γ) (hb : 0 < β) (r : Fin d ↪ ℕ) (l : Fin m → Fin d) (u : BiasTape) :
    |biasWord Γ hb r l u| ≤ 1 := by
  rw [biasWord,Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => local_power_cap hg hb ..)

theorem bias_tame (hg : 0 ≤ Γ) (hb : 0 < β) (r : Fin d ↪ ℕ) (l : Fin m → Fin d) :
    Tame (biasWord Γ hb r l) := by
  refine ⟨?_,1,bias_cap hg hb r l⟩
  unfold biasWord
  exact Finset.measurable_prod _ fun i _ => (power_cont hg hb _).measurable.comp (pinned_bias_meas hb (r i))

abbrev biasPosterior (π : ProbabilityMeasure BiasTape) : Kernel FullBlocks BiasRow :=
  condDistrib Prod.snd Prod.fst π.toMeasure

theorem bias_comp (π : ProbabilityMeasure BiasTape) :
    π.toMeasure.map Prod.fst ⊗ₘ biasPosterior π = π.toMeasure := by
  unfold biasPosterior
  rw [compProd_map_condDistrib measurable_fst.aemeasurable measurable_snd.aemeasurable]
  exact Measure.map_id

def posteriorValue (π : ProbabilityMeasure BiasTape) (f : BiasTape → ℝ) (A : FullBlocks) :=
  ∫ y, f (A,y) ∂biasPosterior π A

theorem posterior_tame (π : ProbabilityMeasure BiasTape) {f : BiasTape → ℝ}
    (u : Measurable f) (v : ∀ x, |f x| ≤ 1) :
    Measurable (posteriorValue π f) ∧ ∀ A, |posteriorValue π f A| ≤ 1 := by
  refine ⟨(u.stronglyMeasurable.integral_kernel_prod_right' (κ:=biasPosterior π)).measurable,fun A => ?_⟩
  have k : Tame (fun y => f (A,y)) := ⟨u.comp (measurable_const.prodMk measurable_id),1,fun _ => v _⟩
  exact (abs_integral_le_integral_abs ..).trans ((integral_mono (tame_int k).abs
    (integrable_const 1) (fun y => v (A,y))).trans_eq (by simp))

theorem posterior_integral (π : ProbabilityMeasure BiasTape) {f : BiasTape → ℝ}
    (u : Tame f) (F : FullBlocks →ᵇ ℝ) :
    (∫ z, F z.1 * f z ∂π.toMeasure) =
    ∫ A, F A * posteriorValue π f A ∂π.toMeasure.map Prod.fst := by
  have k := tame_mul (pair_tame (r:=@Prod.fst FullBlocks BiasRow) (weight_tame F) measurable_fst) u
  have : IsProbabilityMeasure (π.toMeasure.map Prod.fst ⊗ₘ biasPosterior π) := by rw [bias_comp]; infer_instance
  have e := Measure.integral_compProd
    (tame_int (μ:=π.toMeasure.map Prod.fst ⊗ₘ biasPosterior π) k)
  rw [bias_comp] at e
  simpa only [posteriorValue,integral_const_mul] using e

-- REPORTS
end SK
end
end
#check SK.pinned_bias_meas
#print axioms SK.pinned_bias_meas
#check SK.bias_cap
#print axioms SK.bias_cap
#check SK.bias_tame
#print axioms SK.bias_tame
#check SK.bias_comp
#print axioms SK.bias_comp
#check SK.posterior_tame
#print axioms SK.posterior_tame
#check SK.posterior_integral
#print axioms SK.posterior_integral
