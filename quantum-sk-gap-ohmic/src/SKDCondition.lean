module
public import SKDBias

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

variable {π : ProbabilityMeasure BiasTape}

def cylinderBias (Γ : ℝ) (hb : 0 < β) (ρ : ProbabilityMeasure CloneRetained)
    (π : ProbabilityMeasure BiasTape) :=
  π.toMeasure.map Prod.fst = ρ.toMeasure.map Prod.fst ∧
  ∀ (d m n : ℕ) (r : Fin d ↪ ℕ) (l : Fin m → Fin d) (F : PinPanel n →ᵇ ℝ),
    (∫ x, F (panelRead (initialPins n) x.1) * labelMoment true (cloneGlobalMomentKey r l) x
      ∂ρ.toMeasure) =
    ∫ u, F (panelRead (initialPins n) u.1) * biasWord Γ hb r l u ∂π.toMeasure

theorem full_bias_test (hg : 0 ≤ Γ) (a : cylinderBias Γ hb ρ π)
    (r : Fin d ↪ ℕ) (l : Fin m → Fin d) (F : FullBlocks →ᵇ ℝ) :
    (∫ x, F x.1 * labelMoment true (cloneGlobalMomentKey r l) x ∂ρ.toMeasure) =
    ∫ x, F x.1 * posteriorValue π (biasWord Γ hb r l) x.1 ∂ρ.toMeasure := by
  have v := bias_tame hg hb r l
  have t := posterior_tame π v.1 (bias_cap hg hb r l)
  rw [← integral_map (f:=fun A => F A * posteriorValue π (biasWord Γ hb r l) A) (μ:=ρ.toMeasure) measurable_fst.aemeasurable
    (F.continuous.measurable.mul t.1).aestronglyMeasurable,← a.1,← posterior_integral π v]
  apply tendsto_nhds_unique (panel_weight_limit ρ F true (cloneGlobalMomentKey r l))
  simp_rw [a.2]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖F‖)
  · exact .of_forall fun n => ((((panelWeight F n).continuous.comp
      ((panel_continuous _).comp continuous_fst)).measurable).mul v.1).aestronglyMeasurable
  · refine .of_forall fun n => .of_forall fun u => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact bias_cap hg hb r l u)).trans
      (F.norm_coe_le_norm (padBlock (panelRead (initialPins n) u.1)))
  · exact integrable_const _
  · exact .of_forall fun u => (F.continuous.continuousAt.tendsto.comp (pad_tendsto u.1)).mul
      tendsto_const_nhds

theorem fixed_bias_conditional (hg : 0 ≤ Γ) (a : cylinderBias Γ hb ρ π)
    (r : Fin d ↪ ℕ) (l : Fin m → Fin d) :
    ∀ᵐ x ∂ρ.toMeasure, restoredMean ρ x (cloneGlobalMomentKey r l) =
      posteriorValue π (biasWord Γ hb r l) x.1 := by
  let C := posteriorValue π (biasWord Γ hb r l)
  obtain ⟨v,t⟩ := posterior_tame π (bias_tame hg hb r l).1 (bias_cap hg hb r l)
  let B := fun x : CloneRetained => C x.1
  have m : Measurable B := v.comp measurable_fst
  have b : ∀ x, |B x| ≤ 1 := fun x => t x.1
  have c : Measurable[blockField] B := v.comp (measurable_iff_comap_le.mpr le_rfl)
  have e := clone_conditional_mean_from_continuous_test ρ.toMeasure measurable_fst
    (label_cont true (cloneGlobalMomentKey r l)).measurable m (label_cap _ _) b
    (full_bias_test hg a r l)
  rw [condExp_of_stronglyMeasurable (measurable_iff_comap_le.mp measurable_fst)
    c.stronglyMeasurable (tame_int (show Tame B from ⟨m,1,b⟩))] at e
  exact e

theorem all_bias_conditional (hg : 0 ≤ Γ) (a : cylinderBias Γ hb ρ π) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ d m (r : Fin d ↪ ℕ) (l : Fin m → Fin d),
      restoredMean ρ x (cloneGlobalMomentKey r l) = posteriorValue π (biasWord Γ hb r l) x.1 := by
  apply ae_all_iff.mpr
  intro d
  have : Countable (Fin d ↪ ℕ) := Function.Injective.countable
    (f:=fun r : Fin d ↪ ℕ => (r : Fin d → ℕ)) (fun _ _ h => Function.Embedding.ext (congrFun h))
  exact ae_all_iff.mpr fun _ => ae_all_iff.mpr fun r =>
    ae_all_iff.mpr fun l => fixed_bias_conditional hg a r l

-- REPORTS
end SK
end
end
#check SK.full_bias_test
#print axioms SK.full_bias_test
#check SK.fixed_bias_conditional
#print axioms SK.fixed_bias_conditional
#check SK.all_bias_conditional
#print axioms SK.all_bias_conditional
