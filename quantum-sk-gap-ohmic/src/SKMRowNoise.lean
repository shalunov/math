module
public import SKMRowMark

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {x : ReplicaTape} {p : ReplicaPanel m} {d q t L : ℝ}
variable {r : ℕ → ℝ}
variable {M B A : BTable} {c : Pattern m l}
variable {P : Type} [MeasurableSpace P] {μ : Measure P} [IsProbabilityMeasure μ]
variable {F : ℝ → P → ℝ} {f : ℝ → ℝ}
variable {H : P → ℝ} {J : ℝ → P → ℝ} {Y : ℕ → ℝ → P → ℝ} {b : ℝ}
variable {U V : P → ℝ} {W : ℕ → ℝ} {z : ↥Band}

def intoBatch (p : (ClusterNoise m l → ℝ) × (Fin m → P)) : Batch (P × ℝ) m l :=
  (p.1 ∘ Sum.inl,fun i => (p.2 i,p.1 (.inr i)))

theorem sample_arrange (μ : Measure P) [IsProbabilityMeasure μ] (m l : ℕ) :
    MeasurePreserving intoBatch ((white (ClusterNoise m l)).prod (iidPaths μ m))
      (batchLaw (privateLaw μ) m l) := by
  have g : MeasurePreserving Prod.swap ((white (Fin m)).prod (iidPaths μ m))
      ((iidPaths μ m).prod (white (Fin m))) := Measure.measurePreserving_swap
  have h := (sample_product μ (gaussianReal 0 1) m).comp g
  exact ((MeasurePreserving.id (white (Wind m l))).prod h).comp
    ((measurePreserving_prodAssoc _ _ _).comp
      ((white_pair (Wind m l) (Fin m)).prod (MeasurePreserving.id (iidPaths μ m))))

theorem row_tree_sum (x : ReplicaTape) (k l : ℕ) (W : ℕ → ℝ) (U V : Fin m → ℝ)
    (g : ClusterNoise m l → ℝ) (i : Fin m) (hr : ∀ j, r j = Real.sqrt (W (j+1)-W j)) :
    (∑ j, treeLoad x k l W U V j i * g j) =
      field r (g ∘ Sum.inl) (keys k l m x i)*U i + Real.sqrt (V i)*g (.inr i) := by
  simp only [treeLoad,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type,
    ite_mul,zero_mul,field,keys,key_as_cluster,hr,Function.comp_apply,Finset.sum_mul]
  simp only [Finset.sum_ite_eq,Fin.val_castSucc,Finset.mem_univ,if_true]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [MeasurableSpace P] in
theorem row_tree_point (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) (hx : x ∈ ρ.toMeasure.support)
    (k l : ℕ) (h0 : W 0 = 0) (h : Monotone W)
    (hr : ∀ j, r j = Real.sqrt (W (j+1)-W j))
    (U V : P → ℝ) (hv : ∀ p, 0 ≤ V p)
    (p : Fin m → P) (g : ClusterNoise m l → ℝ) :
    rowMass (flat m) (treeLoad x k l W (U ∘ p) (V ∘ p)) g =
      markMass (keys k l m x) r (rowMark (W l) U V) (intoBatch (g,p)) := by
  unfold rowMass expoZ markMass
  apply integral_congr_ae
  filter_upwards with i
  rw [noise_formula,row_tree_sum _ _ _ _ _ _ _ _ hr,
    tree_cov hg hb s hx W h0 h (U ∘ p) (V ∘ p) (fun i => hv (p i)) i i (by simp [shared]),
    shared,if_pos rfl,if_pos rfl]
  rfl

-- REPORTS
end SK
end
end
#check SK.sample_arrange
#print axioms SK.sample_arrange
#check SK.row_tree_sum
#print axioms SK.row_tree_sum
#check SK.row_tree_point
#print axioms SK.row_tree_point
