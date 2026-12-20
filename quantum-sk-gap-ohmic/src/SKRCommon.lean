module
public import SKRTerminal
public import SKCloneActualRadiusResidual
public import SKCloneSupportFiber
public import SKCloneConditionalMomentUniqueness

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

theorem project_full {A B : Type} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [T2Space A]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [T2Space B]
    (μ : Measure A) [IsFiniteMeasure μ] [Measure.InnerRegularCompactLTTop μ]
    (f : A → B) (hf : Continuous f) {P : A → Prop} (p : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ y ∂μ.map f, ∃ x, f x = y ∧ P x := by
  rw [ae_iff]
  by_contra h
  let E := {x | ¬ P x}
  let A₀ := (toMeasurable μ E)ᶜ
  have b : ∀ᵐ x ∂μ, x ∈ A₀ := by
    simp only [A₀,Set.mem_compl_iff,ae_iff,not_not,Set.ofPred_mem_eq,measure_toMeasurable]
    exact ae_iff.mp p
  obtain ⟨K,k,c,v⟩ := (measurableSet_toMeasurable μ E).compl.exists_isCompact_sdiff_lt
    (measure_ne_top μ _) h
  apply v.not_ge
  have m : {y | ¬∃ x, f x = y ∧ P x} ⊆ (f '' K)ᶜ := by
    rintro _ u ⟨x,hx,rfl⟩
    exact u ⟨x,rfl,by by_contra j; exact k hx (subset_toMeasurable μ E j)⟩
  apply (measure_mono m).trans
  rw [Measure.map_apply hf.measurable (c.image hf).isClosed.measurableSet.compl]
  apply measure_mono_ae
  filter_upwards [b] with x hx
  exact fun e => ⟨hx,fun g => e ⟨x,g,rfl⟩⟩

def retainedAlong (hg : 0 ≤ Γ) (hb : 0 < β) (N : ℕ → ℕ) (i : ∀ k, Fin (N k))
    (ρ : ProbabilityMeasure CloneRetained) :=
  Tendsto N atTop atTop ∧ Tendsto (fun k => cloneRetainedLaw hg hb 0 0 (i k)) atTop (𝓝 ρ)

def pairedAlong (hg : 0 ≤ Γ) (hb : 0 < β) (N : ℕ → ℕ) (i : ∀ k, Fin (N k))
    (ρ : ProbabilityMeasure CloneRetained) (ν : ProbabilityMeasure (GridSpace β))
    (j : ℕ) (η : ProbabilityMeasure (R102RetainedGrid β)) :=
  retainedAlong hg hb N i ρ ∧
  Tendsto (fun k => r102RetainedGridLaw hg hb (i k) j) atTop (𝓝 η) ∧
  η.toMeasure.map Prod.fst = ρ.toMeasure ∧ η.toMeasure.map Prod.snd = ν.toMeasure

theorem pair_retained (h : retainedAlong hg hb N i ρ) (j : ℕ) :
    ∃ (φ : ℕ → ℕ) (η : ProbabilityMeasure (R102RetainedGrid β)) (ν : ProbabilityMeasure (GridSpace β)),
      StrictMono φ ∧ pairedAlong hg hb (N ∘ φ) (fun k => i (φ k)) ρ ν j η ∧
      Tendsto (fun k => gridLaw hg hb (N (φ k))) atTop (𝓝 ν) := by
  obtain ⟨φ,η,u,l,e⟩ := r102_retained_grid_extend hg hb N i j h.2
  let ν := η.map (measurable_snd.aemeasurable :
    AEMeasurable Prod.snd (η : Measure (R102RetainedGrid β)))
  have b := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ l
    (continuous_snd : Continuous (Prod.snd : R102RetainedGrid β → GridSpace β))
  refine ⟨φ,η,ν,u,⟨⟨h.1.comp u.tendsto_atTop,h.2.comp u.tendsto_atTop⟩,l,?_,rfl⟩,?_⟩
  · exact congrArg ProbabilityMeasure.toMeasure e
  · exact b.congr (fun k => r102_retained_pair_snd hg hb (i (φ k)) j)

theorem attach_grid_limit (h : GridLimit hg hb ν) :
    ∃ (N : ℕ → ℕ) (i : ∀ k, Fin (N k)) (ρ : ProbabilityMeasure CloneRetained)
      (η : ProbabilityMeasure (R102RetainedGrid β)), pairedAlong hg hb N i ρ ν 0 η := by
  obtain ⟨n,u,l⟩ := h.subsequence
  obtain ⟨k,hk⟩ := eventually_atTop.1 (u.eventually (eventually_gt_atTop 0))
  let b := fun m => m+k
  have z : Tendsto b atTop atTop := tendsto_atTop_mono (fun m => Nat.le_add_right m k) tendsto_id
  let i : ∀ m, Fin (n (b m)) := fun m => ⟨0,hk _ (Nat.le_add_left _ _)⟩
  obtain ⟨φ,ρ,p,t⟩ := clone_original_retained_extract hg hb (n ∘ b) (fun _ => 0) (fun _ => 0)
    i (cloneMarkJumpCost Γ β 0 0) (fun _ => le_rfl)
  have h₀ : retainedAlong hg hb (n ∘ b ∘ φ) (fun m => i (φ m)) ρ :=
    ⟨u.comp (z.comp p.tendsto_atTop),t⟩
  obtain ⟨ψ,η,ν',v,e,r⟩ := pair_retained h₀ 0
  have eq : ν' = ν := tendsto_nhds_unique r (l.comp (z.comp (p.tendsto_atTop.comp v.tendsto_atTop)))
  subst ν'
  exact ⟨_,_,_,_,e⟩

-- REPORTS
end SK
end
end
#check SK.project_full
#print axioms SK.project_full
#check SK.pair_retained
#print axioms SK.pair_retained
#check SK.attach_grid_limit
#print axioms SK.attach_grid_limit
