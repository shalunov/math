module
public import SKMEndpoint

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

theorem tree_spin_limit (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) (k : ℕ) :
    Tendsto (fun m => markedGrid ρ k (meshIndex k z) (spinRate β k)
      (privateLaw (ringLaw Γ β X)) (spinLeaf hb D (rounded k z).val) m + ringFree Γ β X) atTop
        (𝓝 (numeratorSteps Γ β X (overlapMarginal ρ) k)) := by
  have := ring_prob hg hb X
  let q := (rounded k z).val
  let l := meshIndex k z
  let G := spinLeaf hb D q
  let μ := privateLaw (ringLaw Γ β X)
  let w := slabMass (overlapMarginal ρ) k
  obtain ⟨A,g,b⟩ := row_guard (ringLaw Γ β X) (mean_tame (n:=1) β 0).1 (mean_abs β 0)
    (spin_private_tame hb D q) (β^2*q)
  have p : belowMark A G := b
  have e := (full_mark_grid hg hb s a k (spinRate β k) g p).add_const (ringFree Γ β X)
  have y : logBranch μ 1 G = fun u => terminalLog Γ β X q u + -ringFree Γ β X :=
    leaf_spin_eval hg hb X a k
  have v : (fun u => logBranch μ 1 G u + ringFree Γ β X) = terminalLog Γ β X q := by
    funext u;rw [y];ring
  have t := congrFun (tower_shift (w:=w) (fun _ => measureReal_nonneg)
    (log_control g p zero_le_one) (spinRate β k) l (ringFree Γ β X)) 0
  have u := extend_steps hg hb X k (w:=w) (mesh_index_cap k z)
    (fun j hj _ => private_cut a k j hj)
  rw [level_top] at u
  change Tendsto _ _ (𝓝 (heatTower w (spinRate β k) (k+1) (terminalLog Γ β X 1) 0))
  unfold μ at v
  rw [v] at t
  unfold spinRate at t ⊢
  rw [u]
  change Tendsto _ _ (𝓝 (heatTower w (fun _ => β / Real.sqrt ((k:ℝ)+1)) l (terminalLog Γ β X q) 0))
  rw [t]
  exact e

theorem tree_cost_limit (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) (k : ℕ) :
    Tendsto (markedGrid ρ k (meshIndex k z) (costRate β k)
      (privateLaw (ringLaw Γ β X)) (costLeaf β D (rounded k z).val)) atTop
      (𝓝 (denominatorSteps β (overlapMarginal ρ) k)) := by
  have := ring_prob hg hb X
  let q := (rounded k z).val
  obtain ⟨A,g,b⟩ := row_guard (ringLaw Γ β X) (measurable_const (a:=(1:ℝ)))
    (fun _ => by simp) (tame_const (costPrivate β D q)) (β^2/2*q^2)
  have p : belowMark A (costLeaf β D (rounded k z).val) := b
  have e := full_mark_grid hg hb s a k (costRate β k) g p
  rw [leaf_cost_eval hg hb X a] at e
  have u := extend_cost β (w:=slabMass (overlapMarginal ρ) k) (mesh_index_cap k z)
    (fun j hj _ => private_cut a k j hj) k
  rw [level_top,one_pow,mul_one] at u
  unfold denominatorSteps
  unfold costRate at u
  rw [u]
  exact e

theorem fixed_tree_price (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z) (k : ℕ) :
    Tendsto (treeGrid Γ hb D X z ρ k) atTop
      (𝓝 (scalarPrice Γ β X (overlapMarginal ρ) k)) := by
  apply ((tree_spin_limit hg hb s a k).sub (tree_cost_limit hg hb s a k)).congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have : NeZero m := ⟨hm.ne'⟩
  rw [marked_tree_eq hg hb s a k]
  ring

-- REPORTS
end SK
end
end
#check SK.tree_spin_limit
#print axioms SK.tree_spin_limit
#check SK.tree_cost_limit
#print axioms SK.tree_cost_limit
#check SK.fixed_tree_price
#print axioms SK.fixed_tree_price
