module
public import SKTClip

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


theorem compact_clock [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β)
    (X : Kern) {ψ : ℕ → ℕ} (p : Tendsto ψ atTop atTop) :
    ∃ (φ : ℕ → ℕ) (S : ℝ → ℝ), StrictMono φ ∧ Continuous S ∧
      (∀ t, S t ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ t ∈ Set.Ico (0:ℝ) 1, Tendsto
        (fun n => meshWeight Γ β X α (ψ (φ n)) (clockIndex (ψ (φ n)) t)) atTop (𝓝 (S t)) := by
  let Y := fun k t => meshWeight Γ β X α k (clockIndex k (railClip k t))
  have a (k t u) : |Y k t - Y k u| ≤ clockNoise β k + (9*cellBudget β) * |t-u| := by
    have i := indexed_weight_bound (α:=α) hg hb X k (clip_inside k t) (clip_inside k u)
    refine i.trans ?_
    unfold clockNoise
    linarith only [mul_le_mul_of_nonneg_left (clip_slope k t u)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 9) (cell_budget_nonneg β))]
  obtain ⟨φ,S,m,c,b,h⟩ := rational_clock (Y:=fun k => Y (ψ k))
    (fun _ _ => weight_unit hg hb X _ _) (mul_nonneg (by norm_num) (cell_budget_nonneg β))
    ((clock_noise_limit β).comp p) (fun k => a (ψ k))
  refine ⟨φ,S,m,c,b,fun t ht => (h t).congr' ?_⟩
  filter_upwards [(p.comp m.tendsto_atTop).eventually (clip_fixed ht)] with n hn
  change railClip (ψ (φ n)) t = t at hn
  unfold Y
  rw [hn]

theorem mesh_zero_clock [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) :
    Tendsto (fun k => meshWeight Γ β X α k (clockIndex k 0)) atTop (𝓝 0) := by
  have r := clock_noise_limit β
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ r
  intro k
  let s := β/Real.sqrt ((k:ℝ)+1)
  have i := terminal_controlled hg hb X
  have w (j) : slabMass α k j ∈ Set.Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  let F := heatTower (slabMass α k) (fun _ => s) (k+1) (terminalLog Γ β X 1)
  have l : deriv F 0 = 0 := by
    have q := deriv_comp_neg F 0
    have a : (fun x => F (-x)) = F := funext
      (tower_even i (terminal_even Γ β X 1) (fun j => (w j).1) _ _)
    simp only [neg_zero,a] at q
    linarith
  have b := carried_diff i (terminal_unit hg hb X 1) (terminal_smooth hg hb X 1)
    w s (k+1) 0 (by omega) 0
  change |_ - deriv F 0 ^ 2| ≤ _ at b
  rw [l,zero_pow (by decide : 2 ≠ 0),sub_zero,Nat.cast_zero,zero_mul,add_zero] at b
  rw [Real.dist_eq,sub_zero,show clockIndex k 0 = 0 by simp [clockIndex]]
  apply b.trans
  have g := cell_budget_nonneg β
  have y := mesh_budget_uniform β k
  push_cast at y
  have m : 9*cellBudget s ≤ 9*cellBudget β / ((k:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity)];unfold s; linarith
  unfold clockNoise
  exact (mul_le_mul (by norm_num : (2:ℝ) ≤ 4) (Real.sqrt_le_sqrt m)
    (Real.sqrt_nonneg _) (by norm_num)).trans (le_add_of_nonneg_right (by positivity))

-- REPORTS
end SK
end
end
#check SK.compact_clock
#print axioms SK.compact_clock
#check SK.mesh_zero_clock
#print axioms SK.mesh_zero_clock
