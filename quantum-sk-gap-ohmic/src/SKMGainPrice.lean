module
public import SKMTreePrice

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

theorem next9_fixed :
    ∀ {Γ β γ : ℝ} (_hg : 0 ≤ Γ) (hb : 0 < β),
    γ ∈ Set.Ioo (1/4:ℝ) (1/2) →
    ∀ D ∈ optimizerSet β (physicalF Γ β) 0,
    let X := shiftedMark (β^2/4) 0 D
    ∀ N v ρ z, SelectedArray Γ β γ X N v ρ →
      AdmissibleTop hb D (overlapMarginal ρ) z → 0 < z.val →
      ∀ k : ℕ, Tendsto (treeGrid Γ hb D X z ρ k) atTop
        (𝓝 (scalarPrice Γ β X (overlapMarginal ρ) k)) := by
  intro Γ β γ hg hb _ D _ X N v ρ z s a _
  exact fixed_tree_price hg hb s a

theorem price_mesh_bound (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z)
    (g : ScalarValue Γ hb D X (overlapMarginal ρ) L) (k : ℕ) :
    |L-scalarPrice Γ β X (overlapMarginal ρ) k| ≤ 2*(frameCost β D * (1/((k:ℝ)+1))) := by
  apply le_of_forall_pos_le_add
  intro ε h
  apply le_of_tendsto (((fixed_tree_price hg hb s a k).const_sub L).abs)
  filter_upwards [tree_approximation hg hb s a g h] with m p
  exact (p k).le.trans_eq (add_comm ..)

theorem price_mesh_limit (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z)
    (g : ScalarValue Γ hb D X (overlapMarginal ρ) L) :
    Tendsto (scalarPrice Γ β X (overlapMarginal ρ)) atTop (𝓝 L) := by
  apply (price_criterion hg hb s a g).mpr
  intro ε h
  exact Eventually.of_forall fun k => Eventually.frequently
    ((Metric.tendsto_nhds.mp (fixed_tree_price hg hb s a k) ε h).mono
      fun _ v => by rw [Real.dist_eq] at v;exact v)

theorem gain_price_limit (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ) :
    let X := shiftedMark (β^2/4) 0 D
    ∃ L, Tendsto (modelGain Γ β γ X N v) atTop (𝓝 L) ∧
      Tendsto (scalarPrice Γ β X (overlapMarginal ρ)) atTop (𝓝 L) ∧
      (∀ k, |L - scalarPrice Γ β X (overlapMarginal ρ) k| ≤ 2*(frameCost β D * (1/((k:ℝ)+1)))) ∧
      ScalarValue Γ hb D X (overlapMarginal ρ) L ∧ L ≤ physicalF Γ β X := by
  intro X
  obtain ⟨z,a⟩ := hierarchy_endpoint hg hb h d s
  obtain ⟨L,w,b,f⟩ := actual_increment_limit hg hb h d s
  exact ⟨L,w,price_mesh_limit hg hb s a b,price_mesh_bound hg hb s a b,b,f⟩

-- REPORTS
end SK
end
end
#check SK.next9_fixed
#print axioms SK.next9_fixed
#check SK.price_mesh_bound
#print axioms SK.price_mesh_bound
#check SK.price_mesh_limit
#print axioms SK.price_mesh_limit
#check SK.gain_price_limit
#print axioms SK.gain_price_limit
