module
public import SKMTrialTree

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {z : ↥Band} {hb : 0 < β}

open ScalarCascade
open scoped ProbabilityTheory
variable {α : Measure ↥Band} {S : ℝ → ℝ} {u : ↥Band}

variable {I J : Type} [Fintype I] [Fintype J]
variable {Z : I → Fin m → ℝ} {Y : J → Fin m → ℝ} {Q : Fin m → Fin m → ℝ}
variable {ν : Measure (Fin m)} [IsProbabilityMeasure ν]

def trialPrice (Γ β : ℝ) (X : Kern) (k n : ℕ) (c : LeafCode m) :=
  treeSpinPrice Γ β X n (flat m) 0 (trialLoad k c (fun j => β^2 * level k j)) -
    wickValue (flat m) 0 (trialLoad k c (fun j => n * (β^2/2) * level k j ^ 2))

theorem trial_upper [NeZero m] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (k : ℕ)
    (hn : 0 < n) (c : LeafCode m) :
    totalW Γ β X n ≤ trialPrice Γ β X k n c := by
  unfold trialPrice
  apply finite_guerra_upper (Q:=fun i j => level k (trialDepth k c i j)) hg hb X hn (flat m) 0 (leaf_full k c)
  · intro i j
    exact leaf_cov k c (fun j => β^2 * level k j) (by simp [level])
      (fun _ _ p => mul_le_mul_of_nonneg_left (level_mono k p) (sq_nonneg β)) i j
  · intro i j
    exact leaf_cov k c (fun j => n * (β^2/2) * level k j ^ 2) (by simp [level])
      (fun _ _ p => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by unfold level;positivity) (level_mono k p) 2) (by positivity)) i j

def TrialApproximation (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) (k : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, ∃ m : ℕ, 0 < m ∧ ∃ c : LeafCode m,
    trialPrice Γ β X k n c ≤ (n:ℝ)*(scalarPrice Γ β X α k + ε)

theorem upper_of_trials (hg : 0 ≤ Γ) (hb : 0 < β)
    (b : TrialApproximation Γ β X α k) :
    physicalF Γ β X ≤ scalarPrice Γ β X α k := by
  apply le_of_forall_pos_le_add
  intro ε h
  by_contra! e
  obtain ⟨n,⟨m,y,c,i⟩,v,l⟩ := ((b ε h).and_eventually
    ((eventually_gt_atTop 0).and ((physicalF_exact hg hb X).eventually (lt_mem_nhds e)))).exists
  have : NeZero m := ⟨y.ne'⟩
  exact (not_lt.mpr ((trial_upper hg hb X k v c).trans i))
    (mul_lt_mul_of_pos_left l (by positivity : 0 < (n:ℝ)))

theorem all_trial_upper (hg : 0 ≤ Γ) (hb : 0 < β)
    (b : ∀ α : Measure ↥Band, IsProbabilityMeasure α → (∀ᵐ z ∂α, 0 ≤ z.val) →
      ∀ k, TrialApproximation Γ β X α k) :
    ScalarUpper Γ β X :=
  fun α p h k => upper_of_trials hg hb (b α p h k)

theorem selected_equality_of_trials (hg : 0 ≤ Γ) (hb : 0 < β)
    (e : γ < 1/2) (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ) :
    let X := shiftedMark (β^2/4) 0 D
    (∀ k, TrialApproximation Γ β X (overlapMarginal ρ) k) →
    Tendsto (modelGain Γ β γ X N v) atTop (𝓝 (physicalF Γ β X)) ∧
    Tendsto (numeratorSteps Γ β X (overlapMarginal ρ)) atTop
      (𝓝 (physicalF Γ β X - β^2/4 * secondMass ρ)) := by
  intro X b
  obtain ⟨z,a⟩ := hierarchy_endpoint hg hb e d s
  obtain ⟨L,w,g,f⟩ := actual_increment_limit hg hb e d s
  have eq : L = physicalF Γ β X := le_antisymm f <|
    ge_of_tendsto (price_mesh_limit hg hb s a g)
      (Eventually.of_forall fun k => upper_of_trials hg hb (b k))
  rw [← eq]
  exact ⟨w,numerator_price_limit hg hb s a g⟩

-- REPORTS
end SK
end
end
#check SK.trial_upper
#print axioms SK.trial_upper
#check SK.upper_of_trials
#print axioms SK.upper_of_trials
#check SK.all_trial_upper
#print axioms SK.all_trial_upper
#check SK.selected_equality_of_trials
#print axioms SK.selected_equality_of_trials
