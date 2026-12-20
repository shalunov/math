module
public import SKTCostDraw

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}


def costAvg (l : ℕ) (c : LeafCode m) (r : ℕ → ℝ) :=
  ∫ z, treeCost c r z ∂white (Wind m l)

theorem cost_cond [NeZero b] [NeZero m] (c : LeafCode m) (r : ℕ → ℝ)
    (x : Fin b → ℝ) (l : ℕ) :
    r 0 * maxDraw x + costAvg l c (shiftSeq r) ≤
      ∫ y, costMove c r (x,y) ∂white (Wind (b*m) l) := by
  obtain ⟨i,e⟩ := draw_attain x
  have h := light_cost c (shiftSeq r) l
  have j := light_pull (below_law m l i) h
  have a := integral_mono (μ:=white (Wind (b*m) l))
    ((integrable_const (r 0*x i)).add (light_int j))
    (light_int (light_fixed_move c r x l))
    (fun y => pool_one (fun i => r 0*x i + treeCost c (shiftSeq r) (belowDraw i y)) i)
  simp only [Pi.add_apply] at a
  rw [integral_add (integrable_const _) (light_int j), integral_const,
    probReal_univ,one_smul,sampled_integral (below_law m l i) h.1] at a
  rw [e]
  exact a

theorem cost_increment [NeZero b] [NeZero m] (c : LeafCode m) (r : ℕ → ℝ) (l : ℕ) :
    r 0 * drawMean b + costAvg l c (shiftSeq r) ≤ costAvg (l+1) (graftCode b c) r := by
  have j := light_cost_move b l c r
  have h := integral_mono (((draw_int b).const_mul (r 0)).add
    (integrable_const (costAvg l c (shiftSeq r)))) (light_int j).integral_prod_left
      (fun x => cost_cond c r x l)
  simp only [Pi.add_apply] at h
  rw [integral_add ((draw_int b).const_mul _) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul] at h
  unfold costAvg
  rw [draw_mean,
    show treeCost (l:=l+1) (graftCode b c) r = _ from funext (cost_step c r),
    sampled_integral (root_law b m l) j.1,integral_prod _ (light_int j)]
  exact h

theorem heat_from_left (l : ℕ) (w r : ℕ → ℝ) (F : ℝ → ℝ) :
    heatTower w r (l+1) F =
      massStep (w 0) (r 0) (heatTower (shiftSeq w) (shiftSeq r) l F) := by
  induction l generalizing F with
  | zero => rfl
  | succ l ih => exact ih (massStep (w (l+1)) (r (l+1)) F)

theorem heat_tree_control {F : ℝ → ℝ} (l : ℕ) (r : ℕ → ℝ)
    (h : controlledLog C F) (e : ∀ j, 0 ≤ w j) :
    ∃ A, controlledLog A (heatTower w r l F) := by
  induction l generalizing C F with
  | zero => exact ⟨C,h⟩
  | succ j ih => exact ih (heat_step_bound h (r j) (e j))

-- REPORTS
end SK
end
end
#check SK.cost_cond
#print axioms SK.cost_cond
#check SK.cost_increment
#print axioms SK.cost_increment
#check SK.heat_from_left
#print axioms SK.heat_from_left
#check SK.heat_tree_control
#print axioms SK.heat_tree_control
