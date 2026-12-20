module
public import SKLMidpoint

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace SK
open scoped ProbabilityTheory

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 400000
open ScalarCascade
variable {Γ β s q t u v a b m δ C : ℝ} {D : Kern} {hg : 0 < Γ} {hb : 0 < β}
variable {α : Measure ↥Band} [IsProbabilityMeasure α] {z : ↥Band}
variable {L : Kernel ℝ (History 1)} [IsMarkovKernel L]
variable {μ ν : Measure ℝ} {F : Filter ℕ} {w : ℕ → ℝ} {P : ℕ → Measure ℝ}

variable {N : ℕ → ℕ} {i : ∀ k, Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}

/-- Only the complete overlap matrix is independent of which marked column is read. -/
theorem l_block_law (hg : 0 < Γ) (hb : 0 < β) {m n : ℕ}
    (a : Fin m) (b : Fin n) (h : m = n) :
    (cloneRetainedLaw hg.le hb 0 0 a).toMeasure.map Prod.fst =
    (cloneRetainedLaw hg.le hb 0 0 b).toMeasure.map Prod.fst := by
  subst n
  let μ := (cloneOriginalInfiniteKernel hg.le hb 0 0 ∘ₘ disorder m)
  change (μ.map (cloneRetainedActual β a)).map Prod.fst = (μ.map (cloneRetainedActual β b)).map Prod.fst
  rw [Measure.map_map measurable_fst (clone_retained_actual_meas _ _),
      Measure.map_map measurable_fst (clone_retained_actual_meas _ _)]
  rfl

theorem l_last_lift (hg : 0 < Γ) (h : retainedAlong hg.le hb N i ρ) :
    ∃ (M : ℕ → ℕ) (π : ProbabilityMeasure (GridSpace β)) (σ : ProbabilityMeasure CloneRetained)
      (η : ProbabilityMeasure (R102RetainedGrid β)),
      atLastSite hg.le hb M π σ η ∧ σ.toMeasure.map Prod.fst = ρ.toMeasure.map Prod.fst := by
  let L := fun k => N k - 1
  have z : Tendsto L atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [h.1.eventually (eventually_gt_atTop m)] with k b
    unfold L
    omega
  have y : Tendsto (fun k => L k + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) z
  obtain ⟨φ,σ,p,t⟩ := clone_original_retained_extract hg.le hb (fun k => L k + 1)
    (fun _ => 0) (fun _ => 0) (fun k => lastSpin (L k)) (cloneMarkJumpCost Γ β 0 0) (fun _ => le_rfl)
  have a : retainedAlong hg.le hb (fun k => L (φ k) + 1) (fun k => lastSpin (L (φ k))) σ :=
    ⟨y.comp p.tendsto_atTop,t⟩
  obtain ⟨ψ,η,π,w,e,_⟩ := pair_retained a 0
  have m := z.comp (p.tendsto_atTop.comp w.tendsto_atTop)
  refine ⟨_,π,σ,η,⟨m,e,successor_readings m e.1⟩,?_⟩
  have cf : Continuous (Prod.fst : CloneRetained → FullBlocks) := continuous_fst
  have A := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ t cf
  have B := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h.2 cf
  apply congrArg ProbabilityMeasure.toMeasure
    (tendsto_nhds_unique A ((B.comp p.tendsto_atTop).congr (fun k => ?_)))
  exact Subtype.ext (l_block_law hg hb (i (φ k)) (lastSpin (L (φ k)))
    (Nat.sub_add_cancel (Fin.pos (i (φ k)))).symm)

theorem retained_top_le (hg : 0 < Γ) (h : retainedAlong hg.le hb N i ρ) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ j, ∀ (α : Measure ↥Band), IsProbabilityMeasure α →
      ∀ z, AdmissibleTop hb (x.1 (j,j)) α z →
      let X := shiftedMark (β^2/4) 0 (x.1 (j,j))
      continuumPrice Γ β X α = physicalF Γ β X → z.val ≤ cloneActualDualRadius hb x j := by
  obtain ⟨M,π,σ,η,a,b⟩ := l_last_lift hg h
  have t := project_full σ.toMeasure Prod.fst continuous_fst (sampled_top_le hg a)
  rw [b] at t
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable t] with x hx
  obtain ⟨y,hy,c⟩ := hx
  rcases x with ⟨x,u⟩
  rcases y with ⟨y,v⟩
  change y = x at hy
  subst y
  exact c

-- REPORTS
end SK
end
end
#check SK.l_block_law
#print axioms SK.l_block_law
#check SK.l_last_lift
#print axioms SK.l_last_lift
#check SK.retained_top_le
#print axioms SK.retained_top_le
