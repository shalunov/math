module
public import SKDJoin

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

theorem sampled_group_inputs (a : atLastSite hg hb M ν ρ η) :
    ∀ᵐ x ∂ρ.toMeasure, ∀ j, ∃ w,
      let D := x.1 (j,j)
      let s := cloneActualDualRadius hb x j
      let X := (β^2/2) • D
      physicalAt hg hb (fun k => M k+1) ρ x j w ∧
      ∀ γ ∈ Set.Ioo (1/4:ℝ) (1/2),
        ∃ N u π z g, SelectedArray Γ β γ X N u π ∧
          (∀ m, Hierarchy (overlapMarginal π) m (jointOverlaps π m)) ∧
          AdmissibleTop hb D (overlapMarginal π) z ∧
          s ∈ Set.Icc 0 (profile Γ hb w (β/2)) ∧
          (∀ b ∈ (overlapMarginal π).support, b.val ∈ Set.Icc 0 z.val) ∧
          max s z.val ≤ 1 ∧ positiveClock (D - max s z.val • probeMark hb 0) ∧
          continuumPrice Γ β X (overlapMarginal π) = physicalF Γ β X ∧
          physicalF Γ β X - β^2/4 * ‖D‖^2 = envelope β (physicalF Γ β) 0 ∧
          Tendsto (fun n => physicalPressure n Γ β 0) atTop
            (𝓝 (physicalF Γ β X - β^2/4 * ‖D‖^2)) ∧
          touchedForward hg hb D w (overlapMarginal π) z g ∧
          physicalComparisons Γ hb (fun k => M k+1) x j z.val := by
  filter_upwards [sampled_physical a.2.1.1] with x b
  intro j
  obtain ⟨w,r⟩ := (b.1.2.2.2.2 j).1
  have c := attached_at a.2.1.1 b r
  refine ⟨w,c,?_⟩
  intro γ e
  obtain ⟨N,u,π,z,g,p,f,t,s,h,k⟩ := tested_selection a.2.1.1 b r e
  obtain ⟨v,l,i,m,j',q,o⟩ := original_group_inputs c t s
  rw [exact_mark] at p
  exact ⟨N,u,π,z,g,p,f,t,v,l,i,m,j',q,o,h,k⟩

theorem deleted_conditional_band (a : atLastSite hg hb M ν ρ η)
    (b : onFiber ρ x) (r : ℕ → (Fin d ↪ ℕ))
    (e : Tendsto (fun n => panelRead (r n) x.1) atTop (𝓝 (physicalSplit hb x j d)))
    (l : Fin m → Fin d) {c : ℝ}
    (v : Tendsto (fun n => restoredMean ρ x (cloneGlobalMomentKey (r n) l)) atTop (𝓝 c)) :
    let S := persistentFiber Γ β M l (physicalSplit hb x j d)
    ∃ u ∈ S, ∃ w ∈ S, c ∈ Set.Icc u.val w.val := by
  obtain ⟨u,w,A,B,y,h,φ,k,t⟩ := bracket_limit a.2.1.1 b r e l
  rw [tendsto_nhds_unique (v.comp k.tendsto_atTop) t]
  exact ⟨u,(deleted_empirical_fiber a l _ _).mp A,w,(deleted_empirical_fiber a l _ _).mp B,h⟩

-- REPORTS
end SK
end
end
#check SK.sampled_group_inputs
#print axioms SK.sampled_group_inputs
#check SK.deleted_conditional_band
#print axioms SK.deleted_conditional_band
