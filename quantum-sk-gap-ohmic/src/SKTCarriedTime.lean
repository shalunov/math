module
public import SKTVarianceStep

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


theorem carried_int (h : controlledLog C F) (j : unitSlope F) (a : heatSmooth F)
    (b : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (s : ℝ) (l i : ℕ) (x : ℝ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    Integrable (fun z => carried F s l w i (x+s*z)) μ := by
  obtain ⟨m,e⟩ := carried_unit h j a b s l i
  refine tame_int ⟨m.comp (measurable_const.add (measurable_const.mul measurable_id)),1,?_⟩
  intro z
  change |carried F s l w i (x+s*z)| ≤ 1
  rw [abs_of_nonneg (e _).1]
  exact (e _).2

theorem mean_diff (i : Integrable f μ) (j : Integrable g μ)
    (e : ∀ x, |f x-g x| ≤ B) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ B := by
  rw [← integral_sub i j,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C:=B) (Eventually.of_forall fun y =>
    by rw [Real.norm_eq_abs]; exact e y)).trans_eq (by simp)

theorem carried_diff (h : controlledLog C F) (j : unitSlope F) (a : heatSmooth F)
    (b : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (s : ℝ) (l i : ℕ) (v : i < l) (x : ℝ) :
    |carried F s l w i x - deriv (heatTower w (fun _ => s) l F) x ^ 2| ≤
      2*Real.sqrt (9*cellBudget s) + (i:ℝ)*(9*cellBudget s) := by
  induction l generalizing w i x with
  | zero => omega
  | succ l ih =>
    have m (i) : shiftSeq w i ∈ Set.Icc (0:ℝ) 1 := b (i+1)
    obtain ⟨_,e⟩ := heat_tree_control l (fun _ => s) h (fun i => (m i).1)
    have r := tower_smooth h j a m (fun _ => s) l
    have u := tower_unit h j (fun i => (m i).1) (fun _ => s) l
    have y := slope_shift e u r (b 0) s x
    rw [heat_from_left]
    cases i with
    | zero => rw [Nat.cast_zero,zero_mul,add_zero];exact y.2
    | succ i =>
      let G := heatTower (shiftSeq w) (fun _ => s) l F
      have := heat_draw_prob e (w 0) s x
      have z : Integrable (fun t => deriv G (x+s*t)^2) (heatDraw G (w 0) s x) := by
        refine tame_int ⟨by fun_prop,1,fun z => ?_⟩
        rw [abs_of_nonneg (sq_nonneg _)]
        have c := pow_le_one₀ (abs_nonneg _) (r (x+s*z)).1 (n:=2)
        rw [sq_abs] at c
        exact c
      have k := mean_diff (carried_int h j a m s l i x _) z (fun _ => ih m i (by omega) _)
      refine (abs_sub_le _ _ _).trans ((add_le_add k y.1).trans_eq ?_)
      push_cast;ring

-- REPORTS
end SK
end
end
#check SK.carried_int
#print axioms SK.carried_int
#check SK.mean_diff
#print axioms SK.mean_diff
#check SK.carried_diff
#print axioms SK.carried_diff
