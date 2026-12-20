module
public import SKMLogSeries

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

theorem draw_geo [NeZero m] (h : boundedBranch L F)
    (ρ : ProbabilityMeasure ReplicaTape) (k l : ℕ) (r : ℕ → ℝ) (μ : Measure P) [IsProbabilityMeasure μ]
    (n : ℕ) :
    ‖drawMoment ρ k l r μ F m (n+1) / ((n:ℝ)+1)‖ ≤ lossY L^(n+1) := by
  rw [Real.norm_eq_abs,drawMoment,mixKeys,← integral_div]
  apply mark_expect_bound
  filter_upwards with x
  rw [← integral_div]
  apply mark_expect_bound
  filter_upwards with z
  exact loss_ratio h _ _ _ _

theorem bounded_grid (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ) {z : ↥Band}
    (a : AdmissibleTop hb D (overlapMarginal ρ) z)
    (k : ℕ) (r : ℕ → ℝ) (μ : Measure P) [IsProbabilityMeasure μ]
    (h : boundedBranch L F) :
    Tendsto (markedGrid ρ k (meshIndex k z) r μ F) atTop
      (𝓝 (heatTower (slabMass (overlapMarginal ρ) k) r (meshIndex k z) (logBranch μ 1 F) 0)) := by
  let l := meshIndex k z
  let g := coefficientGF ρ k l r (lossMom μ F)
  let u := fun (m n : ℕ) => drawMoment ρ k l r μ F m (n+1) / ((n:ℝ)+1)
  have p (n) : Tendsto (fun m => u m n) atTop (𝓝 (g n)) :=
    (moment_limit hg hb s a k (n+1) r μ h).div_const _
  have t : ∀ᶠ m in atTop, ∀ n, ‖u m n‖ ≤ lossY L^(n+1) := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    have : NeZero m := ⟨hm.ne'⟩
    exact draw_geo h ρ k l r μ
  have b := loss_range (branch_bounds h zero_le_one μ 0)
  have w := tendsto_tsum_of_dominated_convergence
    ((summable_geometric_of_lt_one (b.1.trans b.2) (loss_lt L)).comp_injective (add_left_injective 1)) p t
  have y := branch_gf hg hb s k (meshIndex k z) r μ h
  rw [private_cut a k _ le_rfl] at y
  change Tendsto (fun m => ∑' n, u m n) atTop (𝓝 (∑' n, g n)) at w
  rw [show (∑' n, g n) = _ from y.tsum_eq] at w
  have v := w.neg
  rw [neg_neg] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have : NeZero m := ⟨hm.ne'⟩
  exact (congrArg Neg.neg (marked_sum h ρ k l r μ (m:=m)).tsum_eq).trans (neg_neg _)

-- REPORTS
end SK
end
end
#check SK.draw_geo
#print axioms SK.draw_geo
#check SK.bounded_grid
#print axioms SK.bounded_grid
