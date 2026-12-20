module
public import SKTreeGrid

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

variable {U V : Finset ℕ} {c d : ℝ}

variable {W : CovPanel m → ℝ} {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {ν : Measure (History 1)} [IsProbabilityMeasure ν] {ε t : ℝ}
variable {α : Measure ↥Band} {z : ↥Band} {r : ↥Band}

theorem tree_joint_limit (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z)
    {L : ℝ} (g : ScalarValue Γ hb D X (overlapMarginal ρ) L) (e : 0 < ε) :
    ∃ K M, ∀ k ≥ K, ∀ m ≥ M, |L-treeGrid Γ hb D X z ρ k m| < ε := by
  have b := ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (frameCost β D)).const_mul 2)
  rw [mul_zero,mul_zero] at b
  obtain ⟨K,r⟩ := eventually_atTop.mp (b.eventually (gt_mem_nhds (half_pos e)))
  obtain ⟨M,i⟩ := eventually_atTop.mp (tree_approximation hg hb s a g (half_pos e))
  exact ⟨K,M,fun k j m u => (i m u k).trans ((add_lt_add_right (r k j) (ε/2)).trans_eq
    (add_halves ε))⟩

theorem price_criterion (hg : 0 ≤ Γ) (hb : 0 < β)
    (s : SelectedArray Γ β γ X N v ρ)
    (a : AdmissibleTop hb D (overlapMarginal ρ) z)
    {L : ℝ} (g : ScalarValue Γ hb D X (overlapMarginal ρ) L) :
    Tendsto (scalarPrice Γ β X (overlapMarginal ρ)) atTop (𝓝 L) ↔
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∃ᶠ m in atTop,
      |treeGrid Γ hb D X z ρ k m - scalarPrice Γ β X (overlapMarginal ρ) k| < ε := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε e
    obtain ⟨K,M,r⟩ := tree_joint_limit hg hb s a g (half_pos e)
    filter_upwards [h _ (half_pos e),eventually_ge_atTop K] with k b c
    rw [Real.dist_eq,abs_sub_comm] at b
    refine Eventually.frequently ?_
    filter_upwards [eventually_ge_atTop M] with m t
    have w := r k c m t
    rw [abs_sub_comm] at w
    exact (abs_sub_le ..).trans_lt ((add_lt_add w b).trans_eq (add_halves ε))
  intro h ε e
  obtain ⟨K,M,r⟩ := tree_joint_limit hg hb s a g (half_pos e)
  filter_upwards [h _ (half_pos e),eventually_ge_atTop K] with k b c
  obtain ⟨m,t,f⟩ := (b.and_eventually (eventually_ge_atTop M)).exists
  rw [Real.dist_eq,abs_sub_comm]
  exact (abs_sub_le ..).trans_lt ((add_lt_add (r k c m f) t).trans_eq (add_halves ε))

theorem top_zero_iff {hb : 0 < β} (a : AdmissibleTop hb D (overlapMarginal ρ) z) :
    z.val = 0 ↔ secondMass ρ = 0 := by
  have b : Continuous (fun u : ↥Band => u.val^2) := by fun_prop
  rw [secondMass,integral_eq_zero_iff_of_nonneg (fun u => sq_nonneg _) (compact_int _ b)]
  constructor
  · intro l
    filter_upwards [Measure.support_mem_ae] with u h
    have k := a.2.1 u h
    simp [le_antisymm (k.2.trans_eq l) k.1]
  intro h
  have p : z.val^2 = 0 := Measure.support_subset_of_isClosed (isClosed_eq b continuous_const) h a.1
  exact sq_eq_zero_iff.mp p

-- REPORTS
end SK
end
end
#check SK.tree_joint_limit
#print axioms SK.tree_joint_limit
#check SK.price_criterion
#print axioms SK.price_criterion
#check SK.top_zero_iff
#print axioms SK.top_zero_iff
