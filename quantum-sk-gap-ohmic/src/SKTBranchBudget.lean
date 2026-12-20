module
public import SKTArity

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}


def maxFee := 2 + tailUnit⁻¹ + drawFee

theorem max_deficit (x : ℝ) : x - maxFee ≤ drawMean (treeArity x) := by
  let _ : NeZero (treeArity x) := ⟨(arity_pos x).ne'⟩
  unfold maxFee
  rcases le_total 2 x with e|e
  · apply le_trans _ (draw_capture _ (x-2))
    linarith [draw_tail_cost (x:=x) (h:=x-2) (by linarith) (by ring)]
  apply le_trans _ (draw_capture _ 0)
  linarith [inv_pos.mpr tail_positive]

def levelFee (d a : ℝ) := 1 / d + a * maxFee

theorem arity_price (t : ℝ) (hd : 0 ≤ d) :
    Real.log (treeArity (t*d)) / d ≤ t^2*d/2 + 1/d := by
  rcases hd.eq_or_lt with h|h
  · simp [← h]
  apply (div_le_div_of_nonneg_right (arity_log _) hd).trans
  exact le_of_eq (by field_simp)

theorem level_budget {N : ℝ} (e : 1 ≤ N) (hd : 0 ≤ d) (u : 0 ≤ a) :
    Real.log (treeArity (N*a*d)) / d - N*a*drawMean (treeArity (N*a*d)) ≤
      -(N^2)*(d*a^2/2) + N*levelFee d a := by
  have j := mul_le_mul_of_nonneg_left (max_deficit (N*a*d)) (mul_nonneg (by linarith : 0 ≤ N) u)
  have v := mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ 1/d)
  unfold levelFee
  linarith only [j,v,arity_price (N*a) hd]

theorem tree_budget {N : ℝ} (e : 1 ≤ N) (l : ℕ)
    (hd : ∀ j, 0 ≤ w j) (u : ∀ j, 0 ≤ r j) :
    (∑ j ∈ Finset.range l, Real.log (treeArity (N*r j*w j)) / w j) -
      (∑ j ∈ Finset.range l, N*r j*drawMean (treeArity (N*r j*w j))) ≤
      -(N^2)*(∑ j ∈ Finset.range l, w j*r j^2/2) +
        N*(∑ j ∈ Finset.range l, levelFee (w j) (r j)) := by
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => level_budget e (hd j) (u j)

-- REPORTS
end SK
end
end
#check SK.max_deficit
#print axioms SK.max_deficit
#check SK.arity_price
#print axioms SK.arity_price
#check SK.level_budget
#print axioms SK.level_budget
#check SK.tree_budget
#print axioms SK.tree_budget
