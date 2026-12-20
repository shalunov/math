module
public import SKTBranchBudget

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}


def treeSlope (β : ℝ) (k j : ℕ) := Real.sqrt (β^2/2 * squareStep k j)

def treeSite (β : ℝ) (k : ℕ) (_ : ℕ) := β / Real.sqrt ((k:ℝ)+1)

theorem terminal_controlled (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) :
    controlledLog |terminalLog Γ β X 1 0| (terminalLog Γ β X 1) := by
  rw [printed_terminal_eq]
  refine ⟨(continuous_iff_continuousAt.mpr
    fun y => (scalar_terminal_actual_mean hg hb X 1 y).continuousAt).measurable,fun y => ?_⟩
  rw [add_comm]
  exact terminal_linear hg hb X 1 y

theorem light_num [NeZero m] (c : LeafCode m) (r : ℕ → ℝ) {F : ℝ → ℝ}
    (h : controlledLog C F) (x : Fin n → ℝ) (l : ℕ) :
    lightLog (white (Fin n × Wind m l)) (treeNum c r F x) := by
  unfold treeNum
  apply light_pool
  intro j
  apply light_sum
  intro i
  have h₁ : lightLog (white (Fin n × Wind m l))
      (fun z => trailSum c r (fun e => z (i,e)) j) := by
    unfold trailSum
    apply light_sum
    exact fun t => light_draw _ _
  have e := light_add (light_const _ (x i)) h₁
  exact light_dom (B:=C) e (h.1.comp e.1) (fun _ => h.2 _)

theorem trial_path_sum (k : ℕ) (c : LeafCode m) (A r : ℕ → ℝ)
    (h : ∀ j, Real.sqrt (A (j+1)-A j) = r j)
    (z : Wind m (k+1) → ℝ) (i : Fin m) :
    (∑ t, trialLoad k c A t i * z t) = trailSum c r z i := by
  simp [Fintype.sum_prod_type,trialLoad,ite_mul,trailSum,h]

theorem site_trail (hb : 0 < β) (k : ℕ) (c : LeafCode m)
    (z : Fin n × Wind m (k+1) → ℝ) (i : Fin m) (a : Fin n) :
    oneField (trialLoad k c (fun j => β^2 * level k j)) z i a =
      trailSum c (treeSite β k) (fun e => z (a,e)) i := by
  unfold oneField
  simp_rw [mul_comm (z _)]
  apply trial_path_sum
  intro j
  rw [show β^2 * level k (j+1) - β^2 * level k j = β^2 / ((k:ℝ)+1)
    from by unfold level; push_cast; ring,Real.sqrt_div (sq_nonneg _),Real.sqrt_sq hb.le]
  rfl

theorem cost_trail (β : ℝ) (k n : ℕ) (c : LeafCode m)
    (z : Wind m (k+1) → ℝ) (i : Fin m) :
    rowNoise (trialLoad k c (fun j => n * (β^2/2) * level k j ^ 2)) z i =
      -((n:ℝ)*β^2/4) + trailSum c (fun j => Real.sqrt n * treeSlope β k j) z i := by
  rw [noise_formula,leaf_cov k c (fun j => n * (β^2/2) * level k j ^ 2) (by simp [level])
      (fun _ _ p => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by unfold level;positivity) (level_mono k p) 2) (by positivity)),
    leaf_full]
  have h (j : ℕ) : Real.sqrt (n * (β^2/2) * level k (j+1)^2 - n * (β^2/2) * level k j^2) =
      Real.sqrt n * treeSlope β k j := by
    unfold treeSlope squareStep
    rw [← Real.sqrt_mul (by positivity : 0 ≤ (n:ℝ))]
    congr 1
    ring
  rw [trial_path_sum k c (fun j => n * (β^2/2) * level k j ^ 2) _ h]
  ring

-- REPORTS
end SK
end
end
#check SK.terminal_controlled
#print axioms SK.terminal_controlled
#check SK.light_num
#print axioms SK.light_num
#check SK.trial_path_sum
#print axioms SK.trial_path_sum
#check SK.site_trail
#print axioms SK.site_trail
#check SK.cost_trail
#print axioms SK.cost_trail
