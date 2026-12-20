module
public import SKGMoments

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

variable {φ : ℕ → ℕ} {Λ : JointPanels}
open scoped ProbabilityTheory
variable {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {ω : ProbabilityMeasure GramPoint}
variable {v : ℕ → Kern} {b c : GramPoint} {L : ℕ}

def timePair (β : ℝ) (p : History 1) : Unit × ↥Band := ((),boundBand (timeMean β 0 p))

theorem time_pair_meas (β : ℝ) : Measurable (timePair β) :=
  measurable_const.prodMk (band_continuous.measurable.comp (mean_tame β 0).1)

theorem time_pair_power (β : ℝ) (μ : Measure (History 1)) [IsProbabilityMeasure μ] (k : ℕ)
    (f : Unit → ℝ) :
    (∫ z, f z.1 * z.2.val ^ k ∂μ.map (timePair β)) =
    f () * ∫ p, timeMean β 0 p ^ k ∂μ := by
  have h : Continuous (fun z : Unit × ↥Band => f z.1 * z.2.val ^ k) :=
    (continuous_const (y:=f ())).mul ((continuous_subtype_val.comp continuous_snd).pow k)
  rw [integral_map (time_pair_meas β).aemeasurable h.aestronglyMeasurable]
  simp only [timePair,band_val _ (mean_abs _ _ _),integral_const_mul]

theorem time_mean_law {A B : ℝ → Measure (History 1)}
    (ha : ∀ y, IsProbabilityMeasure (A y)) (hb' : ∀ y, IsProbabilityMeasure (B y))
    (e : gSeq β A y = gSeq β B u) :
    (A y).map (timeMean β 0) = (B u).map (timeMean β 0) := by
  have := ha y
  have := hb' u
  have q : (A y).map (timePair β) = (B u).map (timePair β) := by
    apply mixed_ext
    intro f _ _ k
    rw [time_pair_power,time_pair_power, ← g_seq_val β A ha, ← g_seq_val β B hb',e]
  have b (μ : Measure (History 1)) :
      (μ.map (timePair β)).map (fun z => z.2.val) = μ.map (timeMean β 0) := by
    rw [Measure.map_map (show Measurable (fun z : Unit × ↥Band => z.2.val) by fun_prop) (time_pair_meas β)]
    congr 1;funext p
    exact band_val _ (mean_abs β 0 p)
  rw [← b,← b (B u),q]

theorem restored_mean_laws (a : atLastSite hg hb M ν ρ η) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ j, ∃ τ : ProbabilityMeasure ℝ,
      ∀ (α : Measure ↥Band) [IsProbabilityMeasure α] (z : ↥Band),
      AdmissibleTop hb (x.1 (j,j)) α z →
      (let X := shiftedMark (β^2/4) 0 (x.1 (j,j))
       continuumPrice Γ β X α = physicalF Γ β X) →
      ∀ forward, actualForward hg hb ((β^2/2) • x.1 (j,j)) α forward →
      let s := cloneActualDualRadius hb x j
      ∃ L : Kernel ℝ (History 1), IsMarkovKernel L ∧
        cloneOriginalContinuationCertificate hg hb ((β^2/2) • x.1 (j,j)) α s L ∧
        τ.toMeasure.map (gSeq β (thermalTilt Γ hb (x.1 (j,j)) s)) =
          (forward s).toMeasure.map (gSeq β L) ∧
        ∀ᵐ u ∂(forward s).toMeasure, ∃ y,
          (thermalTilt Γ hb (x.1 (j,j)) s y).map (timeMean β 0) =
            (L u).map (timeMean β 0) := by
  filter_upwards [restored_same_words a] with x hx
  intro j
  obtain ⟨τ,g⟩ := hx j
  refine ⟨τ,?_⟩
  intro α iα z hz p forward hf s
  obtain ⟨L,hL,c,h⟩ := g α z hz p forward hf
  refine ⟨L,hL,c,g_seq_map hg hb h,?_⟩
  filter_upwards [g_seq_hit hg hb h] with u hu
  obtain ⟨y,eq⟩ := hu
  exact ⟨y,time_mean_law (fun t => by rw [thermal_identification hg]; exact conditional_prob hg hb _ _ _)
    (fun _ => inferInstance) eq⟩

-- REPORTS
end SK
end
end
#check SK.time_pair_meas
#print axioms SK.time_pair_meas
#check SK.time_pair_power
#print axioms SK.time_pair_power
#check SK.time_mean_law
#print axioms SK.time_mean_law
#check SK.restored_mean_laws
#print axioms SK.restored_mean_laws
