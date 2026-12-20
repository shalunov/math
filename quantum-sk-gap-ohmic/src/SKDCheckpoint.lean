module
public import SKDPhysical

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

section SKDEvaluate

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

abbrev JointPanels := ∀ d, ProbabilityMeasure (PinPanel d)
def deletedConvergence (hg : 0 ≤ Γ) (hb : 0 < β) (M φ : ℕ → ℕ) (Λ : JointPanels) :=
  StrictMono φ ∧ ∀ d, Tendsto (fun k => beforeLaw hg hb (M (φ k)) d) atTop (𝓝 (Λ d))

variable {φ : ℕ → ℕ} {Λ : JointPanels}

theorem deleted_common (a : atLastSite hg hb M ν ρ η) :
    ∃ φ Λ, deletedConvergence hg hb M φ Λ := by
  obtain ⟨φ,Λ,h,p⟩ := original_deleted_limits a
  exact ⟨φ,Λ,h,fun d => (p d).1⟩

theorem exact_joint_error (a : atLastSite hg hb M ν ρ η) (p : deletedConvergence hg hb M φ Λ)
    (r : Fin d ↪ ℕ) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (b : ∀ B, |F B| ≤ 1)
    (L : ℕ) (u : 0 < L) :
    (batchValue Γ β Λ l F L - ∫ x, finiteSiteTest F (markedRead r l x) ∂ρ.toMeasure)^2 ≤
      4 * Real.exp (2*(d:ℝ)^2*β^2) / L := by
  have : NeZero L := ⟨u.ne'⟩
  have t : Tendsto (fun k => M (φ k)) atTop atTop := a.1.comp p.1.tendsto_atTop
  have e := actual_fixed_batch (Λ:=Λ) (L:=L) hg hb l F t (p.2 _)
  apply le_of_tendsto ((e.sub ((a.2.2 _ _ r l (finiteSiteTest F)).comp p.1.tendsto_atTop)).pow 2)
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with k h
  change ( (∫ z, dataResponse β (finiteSiteTest F) z ∂(physicalDataLaw hg hb l L (M (φ k))).toMeasure)
    - successorReading Γ β (M (φ k)) l (finiteSiteTest F))^2 ≤ _
  rw [data_law_identity hg hb h l _ (finite_site_cap b)]
  exact marked_batch_error hg hb h l _ (finite_site_cap b)

theorem exact_joint_limit (a : atLastSite hg hb M ν ρ η) (p : deletedConvergence hg hb M φ Λ)
    (r : Fin d ↪ ℕ) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ) (b : ∀ B, |F B| ≤ 1) :
    Tendsto (batchValue Γ β Λ l F) atTop
      (𝓝 (∫ x, finiteSiteTest F (markedRead r l x) ∂ρ.toMeasure)) := by
  have t : Tendsto (fun L : ℕ => 4 * Real.exp (2*(d:ℝ)^2*β^2) / (L:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have e := t.sqrt
  rw [Real.sqrt_zero] at e
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ e
  filter_upwards [eventually_gt_atTop 0] with L u
  rw [Real.dist_eq,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (exact_joint_error a p r l F b L u)

theorem actual_iterated_identification (a : atLastSite hg hb M ν ρ η) :
    ∃ φ Λ, deletedConvergence hg hb M φ Λ ∧
      ∀ d m (r : Fin d ↪ ℕ) (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ), (∀ B, |F B| ≤ 1) →
        (∀ L : ℕ, 0 < L → Tendsto (fun k => ∫ z, dataResponse β (finiteSiteTest F) z
          ∂(physicalDataLaw hg hb l L (M (φ k))).toMeasure) atTop (𝓝 (batchValue Γ β Λ l F L))) ∧
        Tendsto (batchValue Γ β Λ l F) atTop
          (𝓝 (∫ x, finiteSiteTest F (markedRead r l x) ∂ρ.toMeasure)) := by
  obtain ⟨φ,Λ,p⟩ := deleted_common a
  refine ⟨φ,Λ,p,fun d m r l F b => ⟨fun L u => ?_,exact_joint_limit a p r l F b⟩⟩
  have : NeZero L := ⟨u.ne'⟩
  exact actual_fixed_batch hg hb l F (a.1.comp p.1.tendsto_atTop) (p.2 _)
end SKDEvaluate

section SKDResolve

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

def directingKernel : Kernel (ProbabilityMeasure GramPoint) GramPoint :=
  ⟨fun ω => ω.toMeasure, measurable_subtype_coe⟩

instance directing_markov : IsMarkovKernel directingKernel :=
  ⟨fun ω => ω.property⟩

theorem passage_of_evaluation (a : atLastSite hg hb M ν ρ η)
    {φ : ℕ → ℕ} {Λ : JointPanels} (p : deletedConvergence hg hb M φ Λ)
    {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {μ : ProbabilityMeasure (ℕ → ℝ)}
    {Y : (ℕ → ℝ) → GramPoint → ℝ}
    (b : ∀ d m (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ), (∀ B, |F B| ≤ 1) →
        Tendsto (batchValue Γ β Λ l F) atTop
          (𝓝 (∫ ω, ∫ g, conditionalGain Γ hb ω.toMeasure Y g l F ∂μ.toMeasure ∂ξ.toMeasure))) :
    physicalBatchPassage hg hb M φ ξ.toMeasure μ.toMeasure directingKernel Y := by
  intro d m l F c
  refine ⟨batchValue Γ β Λ l F,fun L u => ?_,b d m l F c⟩
  have : NeZero L := ⟨u.ne'⟩
  exact actual_fixed_batch hg hb l F (a.1.comp p.1.tendsto_atTop) (p.2 _)

theorem sampled_bias_pair (a : atLastSite hg hb M ν ρ η)
    {φ : ℕ → ℕ} {Λ : JointPanels} (p : deletedConvergence hg hb M φ Λ)
    {ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)} {μ : ProbabilityMeasure (ℕ → ℝ)}
    {Y : (ℕ → ℝ) → GramPoint → ℝ} (h : Measurable (Function.uncurry Y))
    (v : ∀ᵐ ω ∂ξ.toMeasure, fieldMarginals hb ω.toMeasure μ.toMeasure Y)
    (b : ∀ d m (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ), (∀ B, |F B| ≤ 1) →
        Tendsto (batchValue Γ β Λ l F) atTop
          (𝓝 (∫ ω, ∫ g, conditionalGain Γ hb ω.toMeasure Y g l F ∂μ.toMeasure ∂ξ.toMeasure))) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ j d (l : Fin 2 → Fin d), l 0 ≠ l 1 →
      let τ := commonBias (successorLaw hg hb ξ.toMeasure μ.toMeasure directingKernel h) x.1 j
      (∫ z, sameBiasPower Γ hb x.1 j l z ∂τ.toMeasure) = cloneActualDualRadius hb x j := by
  have q := passage_of_evaluation a p b
  filter_upwards [screened_moments (κ:=directingKernel) a h v p.1 q] with x s
  intro j d l k
  exact (s j d 2 l).2 _ (fun z e =>
    split_pair_exact a.2.1.1 k ((deleted_empirical_fiber a l _ _).mpr e))

/-- A reduction with both outstanding statements displayed in full. -/
theorem directing_reduction
    (representation : ∀ {Γ β : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {M φ : ℕ → ℕ}
    {ν : ProbabilityMeasure (GridSpace β)} {ρ : ProbabilityMeasure CloneRetained}
    {η : ProbabilityMeasure (R102RetainedGrid β)} {Λ : JointPanels},
    atLastSite hg hb M ν ρ η → deletedConvergence hg hb M φ Λ →
    ∃ ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint),
      (∀ d (F : PinPanel d →ᵇ ℝ),
        (∫ A, F A ∂(Λ d).toMeasure) =
          ∫ ω, ∫ x, F (gramPanel hb x) ∂iidPaths ω.toMeasure d ∂ξ.toMeasure) ∧
      ∀ᵐ ω ∂ξ.toMeasure, ∀ᵐ b ∂ω.toMeasure, admissiblePoint hb b)
    (evaluation : ∀ {Γ β : ℝ} (_hg : 0 ≤ Γ) (hb : 0 < β) (Λ : JointPanels)
    (ξ : ProbabilityMeasure (ProbabilityMeasure GramPoint)),
    (∀ d (F : PinPanel d →ᵇ ℝ),
        (∫ A, F A ∂(Λ d).toMeasure) =
          ∫ ω, ∫ x, F (gramPanel hb x) ∂iidPaths ω.toMeasure d ∂ξ.toMeasure) →
    (∀ᵐ ω ∂ξ.toMeasure, ∀ᵐ b ∂ω.toMeasure, admissiblePoint hb b) →
    ∃ (μ : ProbabilityMeasure (ℕ → ℝ)) (Y : (ℕ → ℝ) → GramPoint → ℝ),
      Measurable (Function.uncurry Y) ∧
      (∀ᵐ ω ∂ξ.toMeasure, fieldMarginals hb ω.toMeasure μ.toMeasure Y) ∧
      ∀ d m (l : Fin m → Fin d) (F : PinPanel d →ᵇ ℝ), (∀ B, |F B| ≤ 1) →
        Tendsto (batchValue Γ β Λ l F) atTop
          (𝓝 (∫ ω, ∫ g, conditionalGain Γ hb ω.toMeasure Y g l F ∂μ.toMeasure ∂ξ.toMeasure))) :
    ∀ {Γ β : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {M : ℕ → ℕ}
    {ν : ProbabilityMeasure (GridSpace β)} {ρ : ProbabilityMeasure CloneRetained}
    {η : ProbabilityMeasure (R102RetainedGrid β)}, atLastSite hg hb M ν ρ η →
    ∃ R : ℕ → (d : ℕ) → ℕ → FullBlocks → (Fin d ↪ ℕ),
      (∀ j d n i, MeasurableSet {A | R j d n A = i}) ∧
      ∀ᵐ x ∂ρ.toMeasure, ∀ j, ∃ τ : ProbabilityMeasure ℝ, ∀ d, 2 ≤ d →
        let r := fun n => R j d n x.1
        Tendsto (fun n => panelRead (r n) x.1) atTop (𝓝 (physicalSplit hb x j d)) ∧
        ∀ m (l : Fin m → Fin d), Tendsto
          (fun n => restoredMean ρ x (cloneGlobalMomentKey (r n) l)) atTop
          (𝓝 (∫ y, ∏ i : Fin d, (∫ p, (timeMean β 0 p) ^
            (Finset.univ.filter (fun a : Fin m => l a = i)).card
            ∂thermalTilt Γ hb (x.1 (j,j)) (cloneActualDualRadius hb x j) y)
            ∂τ.toMeasure)) := by
  intro Γ β hg hb M ν ρ η a
  obtain ⟨φ,Λ,p⟩ := deleted_common a
  obtain ⟨ξ,l,k⟩ := representation a p
  obtain ⟨μ,Y,h,v,b⟩ := evaluation hg hb Λ ξ l k
  exact next13_from_fixed_batches (κ:=directingKernel) a h v p.1 (passage_of_evaluation a p b)
end SKDResolve

-- REPORTS
end SK
end
end
#check SK.deleted_common
#print axioms SK.deleted_common
#check SK.exact_joint_error
#print axioms SK.exact_joint_error
#check SK.exact_joint_limit
#print axioms SK.exact_joint_limit
#check SK.actual_iterated_identification
#print axioms SK.actual_iterated_identification
#check SK.passage_of_evaluation
#print axioms SK.passage_of_evaluation
#check SK.sampled_bias_pair
#print axioms SK.sampled_bias_pair
#check SK.directing_reduction
#print axioms SK.directing_reduction
