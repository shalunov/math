module
public import SKCostLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {x y d : ℝ}

theorem score_cost_small (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (h : γ ≤ 1/2) (ha : ∀ j, a j ∈ Set.Icc (1:ℝ) 2) (X : Kern) (k : ℕ)
    (p : selectionCost Γ β γ X k n a < 1) :
    normalizedSpread n Γ β γ X a k ≤ selectionCost Γ β γ X k n a := by
  let d := scoreWidth n k β γ
  have b : 0 < d := by unfold d scoreWidth powerScale;positivity
  change scoreCost n k Γ β γ X d a < 1 at p
  change _ ≤ scoreCost n k Γ β γ X d a
  unfold scoreCost at p ⊢
  split at p
  next u =>
    rw [if_pos u]
    have z := parameter_spread hg hb hn h ha X k (ha k)
      (d:=d) (by constructor <;> linarith [u.2,(ha k).1])
      (by constructor <;> linarith [u.1,(ha k).2]) b
    rw [Function.update_eq_self] at z
    have y := (min_lt_iff.mp p).resolve_left (lt_irrefl _)
    rw [min_eq_right y.le]
    exact z.trans (le_abs_self _)
  exact False.elim (lt_irrefl _ p)

theorem selected_scores (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ ∈ Set.Ioo (1/4:ℝ) (1/2))
    (X : Kern) :
    ∃ (N : ℕ → ℕ) (u : ℕ → ℕ → ℝ), Tendsto N atTop atTop ∧
      (∀ i, 0 < N i ∧ (∀ j, u i j ∈ Set.Icc (1:ℝ) 2) ∧
        tensorGain (N i) Γ β γ X (u i) < physicalF Γ β X + 1/((i:ℝ)+1)) ∧
      ∀ k, Tendsto (fun i => normalizedSpread (N i) Γ β γ X (u i) k) atTop (𝓝 0) := by
  obtain ⟨N,u,l,t,r⟩ := select_countably (selectionCost Γ β γ X)
    (fun k n => (score_cost_int hg hb n k γ X _).1)
    (fun k n => (score_cost_int hg hb n k γ X _).2) (cost_average hg hb h X) hg hb h X
  refine ⟨N,u,l,t,fun k => squeeze_zero' ?_ ?_ tendsto_one_div_add_atTop_nhds_zero_nat⟩
  · filter_upwards with i
    unfold normalizedSpread spread powerScale
    exact div_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _) (by positivity)
  filter_upwards [r k,eventually_gt_atTop 0] with i v w
  have y : 1/((i:ℝ)+1) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith [Nat.cast_pos (α:=ℝ) |>.mpr w]
  exact (score_cost_small hg hb (t i).1 h.2.le (t i).2.1 X k (v.trans y)).trans v.le

-- REPORTS
end SK
end
end
#check SK.score_cost_small
#print axioms SK.score_cost_small
#check SK.selected_scores
#print axioms SK.selected_scores
