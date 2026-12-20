module
public import SKPriceCriterion

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

variable {U V : Finset ℕ} {c d : ℝ}

variable {W : CovPanel m → ℝ} {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {ν : Measure (History 1)} [IsProbabilityMeasure ν] {ε t : ℝ}
variable {α : Measure ↥Band} {z : ↥Band} {r : ↥Band}

def zeroEdge : ↥Band := ⟨0, by constructor <;> norm_num⟩

theorem zero_price (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (k : ℕ) :
    scalarPrice Γ β X (Measure.dirac zeroEdge) k = ringFree Γ β X := by
  have j (i : ℕ) (_ : 0 ≤ i) (_ : i < k+1) : slabMass (Measure.dirac zeroEdge) k i = 1 := by
    have b : zeroEdge ∈ {z : ↥Band | z.val < level k (i+1)} := by
      change 0 < level k (i+1)
      unfold level; positivity
    simp [slabMass,measureReal_def,Measure.dirac_apply',b,measurableSet_lt measurable_subtype_coe measurable_const]
  rw [scalar_price,numeratorSteps,integral_map (mesh_meas k).aemeasurable
    (show Continuous (fun z : ↥Band => z.val^2) by fun_prop).aestronglyMeasurable,integral_dirac]
  have a := extend_steps hg hb X k (Nat.zero_le (k+1)) j
  rw [level_top,show level k 0 = 0 by simp [level]] at a
  rw [a]
  change terminalLog Γ β X 0 0 + _ = _
  rw [terminal_zero]
  simp [rounded,level,meshIndex,zeroEdge]

theorem top_row_limit (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) (p : z.val = 0) :
    matchedRowTest Γ β γ D ∧
    ∀ u : ℝ, 0 < u → Tendsto (fun i => (powerLaw (N i)).real
      (excludedDraws Γ β γ (shiftedMark (β^2/4) 0 D) (N i) u (v i))) atTop (𝓝 0) :=
  ⟨array_row_test hg hb h d s ((top_zero_iff a).mp p),
   excluded_limit hg hb h d s ((top_zero_iff a).mp p)⟩

theorem matched_alternative (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) :
    let X := shiftedMark (β^2/4) 0 D
    matchedRowTest Γ β γ D ∨ ∃ N v ρ z L,
      SelectedArray Γ β γ X N v ρ ∧
      AdmissibleTop hb D (overlapMarginal ρ) z ∧ 0 < z.val ∧ 0 < secondMass ρ ∧
      Tendsto (modelGain Γ β γ X N v) atTop (𝓝 L) ∧
      ScalarValue Γ hb D X (overlapMarginal ρ) L ∧ L ≤ physicalF Γ β X ∧
      (∀ k, physicalF Γ β X ≤ scalarPrice Γ β X (Measure.dirac zeroEdge) k) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K M, ∀ k ≥ K, ∀ m ≥ M,
        |L-treeGrid Γ hb D X z ρ k m| < ε) ∧
      (Tendsto (scalarPrice Γ β X (overlapMarginal ρ)) atTop (𝓝 L) ↔
        ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∃ᶠ m in atTop,
          |treeGrid Γ hb D X z ρ k m - scalarPrice Γ β X (overlapMarginal ρ) k| < ε) := by
  intro X
  obtain ⟨N,v,ρ,s⟩ := selected_array hg hb h d
  obtain ⟨z,a⟩ := hierarchy_endpoint hg hb h.2 d s
  rcases (a.2.1 z a.1).1.eq_or_lt with u|u
  · exact Or.inl (top_row_limit hg hb h.2 d s a u.symm).1
  obtain ⟨L,w,t,f⟩ := actual_increment_limit hg hb h.2 d s
  have c : 0 < secondMass ρ := lt_of_le_of_ne (integral_nonneg (fun _ => sq_nonneg _))
    (fun e => u.ne' ((top_zero_iff a).mpr e.symm))
  exact Or.inr ⟨N,v,ρ,z,L,s,a,u,c,w,t,f,
    fun k => (contact_ring_upper hg hb X).trans_eq (zero_price hg hb X k).symm,
    fun _ => tree_joint_limit hg hb s a t,price_criterion hg hb s a t⟩

-- REPORTS
end SK
end
end
#check SK.zero_price
#print axioms SK.zero_price
#check SK.top_row_limit
#print axioms SK.top_row_limit
#check SK.matched_alternative
#print axioms SK.matched_alternative
