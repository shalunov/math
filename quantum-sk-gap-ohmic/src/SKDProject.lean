module
public import SKDCondition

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
set_option maxHeartbeats 250000
open scoped BoundedContinuousFunction
open ScalarCascade
variable {hg : 0 ≤ Γ} {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}
variable {ν : ProbabilityMeasure (GridSpace β)}
variable {d m n : ℕ}

variable {x : CloneRetained} {j a : ℕ} {p : ℕ → ℕ}

variable {M : ℕ → ℕ} {η : ProbabilityMeasure (R102RetainedGrid β)}
variable {π : ProbabilityMeasure BiasTape}

abbrev BlockScan := ℕ → (d : ℕ) → ℕ → FullBlocks → (Fin d ↪ ℕ)

def scanGood (hb : 0 < β) (R : BlockScan) (u : BiasTape) :=
  ∀ j d, Tendsto (fun n => panelRead (R j d n u.1) u.1) atTop
      (𝓝 (physicalSplit hb (blockCompletion u.1) j d)) ∧
    ∀ i, Tendsto (fun n => pinnedBias hb (R j d n u.1 i) u) atTop (𝓝 (pinnedBias hb j u))

def commonBias (π : ProbabilityMeasure BiasTape) (A : FullBlocks) (j : ℕ) :
    ProbabilityMeasure ℝ :=
  ⟨(biasPosterior π A).map (fun y => y j), ((Measure.isProbabilityMeasure_map_iff (measurable_pi_apply j).aemeasurable).2 inferInstance)⟩

def sameBiasPower (Γ : ℝ) (hb : 0 < β) (A : FullBlocks) (j : ℕ)
    (l : Fin m → Fin d) (y : ℝ) :=
  ∏ i, fieldPower Γ hb (Finset.univ.filter (fun a : Fin m => l a = i)).card
    (A (j,j),cloneActualDualRadius hb (blockCompletion A) j,y)

theorem posterior_power_limit (hg : 0 ≤ Γ) {A : FullBlocks} {R : BlockScan}
    (p : ∀ᵐ y ∂biasPosterior π A, scanGood hb R (A,y)) (j : ℕ) (l : Fin m → Fin d) :
    Tendsto (fun n => posteriorValue π (biasWord Γ hb (R j d n A) l) A) atTop
      (𝓝 (∫ y, sameBiasPower Γ hb A j l y ∂(commonBias π A j).toMeasure)) := by
  have c : Continuous (sameBiasPower Γ hb A j l) := by
    unfold sameBiasPower
    apply continuous_finsetProd
    intro i _
    exact (power_cont hg hb (Finset.univ.filter (fun a : Fin m => l a = i)).card).comp (f:=fun y : ℝ => (A (j,j),cloneActualDualRadius hb (blockCompletion A) j,y)) (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  rw [commonBias,ProbabilityMeasure.coe_mk,integral_map (measurable_pi_apply _).aemeasurable
    c.aestronglyMeasurable]
  unfold posteriorValue
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (.of_forall fun n => ((bias_tame hg hb (R j d n A) l).1.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun y =>
      (Real.norm_eq_abs _).trans_le (bias_cap hg hb (R j d n A) l (A,y))) (integrable_const _) ?_
  filter_upwards [p] with y b
  unfold biasWord sameBiasPower
  apply tendsto_finsetProd
  intro i _
  exact (power_cont hg hb (Finset.univ.filter (fun a : Fin m => l a = i)).card).continuousAt.tendsto.comp ((b j d).2 i)

theorem posterior_identification (hg : 0 ≤ Γ) (a : cylinderBias Γ hb ρ π) {R : BlockScan}
    (p : ∀ᵐ u ∂π.toMeasure, scanGood hb R u) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ j d,
      Tendsto (fun n => panelRead (R j d n x.1) x.1) atTop (𝓝 (physicalSplit hb x j d)) ∧
      ∀ m (l : Fin m → Fin d),
        Tendsto (fun n => restoredMean ρ x (cloneGlobalMomentKey (R j d n x.1) l)) atTop
          (𝓝 (∫ y, sameBiasPower Γ hb x.1 j l y ∂(commonBias π x.1 j).toMeasure)) := by
  rw [← bias_comp π,a.1] at p
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (Measure.ae_ae_of_ae_compProd p),
    all_bias_conditional hg a] with x h v
  intro j d
  obtain ⟨y,hy⟩ := h.exists
  refine ⟨(hy j d).1,fun _ l => ?_⟩
  exact (posterior_power_limit hg h j l).congr (fun n => (v _ _ _ l).symm)

-- REPORTS
end SK
end
end
#check SK.posterior_power_limit
#print axioms SK.posterior_power_limit
#check SK.posterior_identification
#print axioms SK.posterior_identification
