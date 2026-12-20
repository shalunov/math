module
public import SKTCostStep

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}


theorem regular_tree {F : ℝ → ℝ} (n l : ℕ) (h : controlledLog C F)
    (w r y : ℕ → ℝ) (A : ℕ → ℕ)
    (q : ∀ j, 0 ≤ w j) (u : ∀ j, w j ≤ 1) (a : ∀ j, w j ≤ w (j+1))
    (v : ∀ j, 0 < A j) (o : ∀ j, w j = 0 → A j = 1)
    (e : 0 ≤ p) (b : p ≤ w 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ c : LeafCode m,
      (∑ j ∈ Finset.range l, y j * drawMean (A j)) ≤ costAvg l c y ∧
      ∀ x : Fin n → ℝ, logCap (white (Fin n × Wind m l)) p (treeNum c r F x)
        ((∑ i, heatTower w r l F (x i)) + ∑ j ∈ Finset.range l, Real.log (A j) / w j) := by
  induction l generalizing w r y A p with
  | zero =>
    refine ⟨1,by decide,fun _ _ => 0,?_,fun x => ?_⟩
    · simp [costAvg,treeCost,logPool,trailSum]
    unfold treeNum
    simpa [logPool,trailSum,heatTower] using
      log_const_cap (white (Fin n × Wind 1 0)) p (∑ i, F (x i))
  | succ l ih =>
    obtain ⟨m,hm,c,j,z⟩ := ih (shiftSeq w) (shiftSeq r) (shiftSeq y) (fun i => A (i+1))
      (fun i => q _) (fun i => u _) (fun i => a _) (fun i => v _) (fun i => o _) (q 0) (a 0)
    let _ : NeZero m := ⟨hm.ne'⟩
    let _ : NeZero (A 0) := ⟨(v 0).ne'⟩
    refine ⟨A 0*m, Nat.mul_pos (v _) hm, graftCode (A 0) c,?_,fun x => ?_⟩
    · rw [Finset.sum_range_succ', add_comm]
      exact (add_le_add le_rfl j).trans (cost_increment c y l)
    obtain ⟨_,hc⟩ := heat_tree_control (w:=shiftSeq w) l (shiftSeq r) h (fun i => q _)
    rw [heat_from_left,Finset.sum_range_succ',← add_assoc]
    exact tree_num_cap c r h hc e b (u _) (o _) z x

-- REPORTS
end SK
end
end
#check SK.regular_tree
#print axioms SK.regular_tree
