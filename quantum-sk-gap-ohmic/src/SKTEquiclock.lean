module
public import SKTCarriedTime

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


theorem carried_modulus (h : controlledLog C F) (j : unitSlope F) (a : heatSmooth F)
    (b : ∀ i, w i ∈ Set.Icc (0:ℝ) 1) (s : ℝ) (l i k : ℕ) (v : i ≤ k) (p : k < l) (x : ℝ) :
    |carried F s l w i x - carried F s l w k x| ≤
      4*Real.sqrt (9*cellBudget s) + ((k:ℝ)-i)*(9*cellBudget s) := by
  induction l generalizing w i k x with
  | zero => omega
  | succ l ih =>
    have m (i) : shiftSeq w i ∈ Set.Icc (0:ℝ) 1 := b (i+1)
    obtain ⟨_,e⟩ := heat_tree_control l (fun _ => s) h (fun i => (m i).1)
    have := heat_draw_prob e (w 0) s x
    cases i with
    | zero =>
      have c := carried_diff h j a b s (l+1) 0 (by omega) x
      have y := carried_diff h j a b s (l+1) k p x
      rw [abs_sub_comm] at y
      have t := (abs_sub_le _ _ _).trans (add_le_add c y)
      push_cast at t ⊢
      linarith
    | succ i =>
      cases k with
      | zero => omega
      | succ k =>
        push_cast
        rw [add_sub_add_right_eq_sub]
        exact mean_diff (carried_int h j a m s l i x _) (carried_int h j a m s l k x _)
          (fun z => ih m i k (by omega) (by omega) _)

theorem indexed_weight_bound [IsProbabilityMeasure α] (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern)
    (k : ℕ) {t u : ℝ} (ht : t ∈ Set.Ico (0:ℝ) 1) (hu : u ∈ Set.Ico (0:ℝ) 1) :
    |meshWeight Γ β X α k (clockIndex k t) - meshWeight Γ β X α k (clockIndex k u)| ≤
      4*Real.sqrt (9*cellBudget β / ((k:ℝ)+1)) +
      (|t-u| + 1/((k:ℝ)+1))*(9*cellBudget β) := by
  let s := β / Real.sqrt ((k:ℝ)+1)
  have r := cell_budget_nonneg β
  have y : (0:ℝ) < (k:ℝ)+1 := by positivity
  have w := mesh_budget_uniform β k
  push_cast at w
  have z : 9*cellBudget s ≤ 9*cellBudget β / ((k:ℝ)+1) := by
    rw [le_div_iff₀ y];unfold s; linarith
  have e {t u : ℝ} (p : 0 ≤ t) (q : u < 1) (l : t ≤ u) :
      |meshWeight Γ β X α k (clockIndex k t) - meshWeight Γ β X α k (clockIndex k u)| ≤
        4*Real.sqrt (9*cellBudget β / ((k:ℝ)+1)) +
        (|t-u| + 1/((k:ℝ)+1))*(9*cellBudget β) := by
    have m : clockIndex k t ≤ clockIndex k u := Nat.floor_mono (mul_le_mul_of_nonneg_right l y.le)
    have n : clockIndex k u < k+1 := by
      exact Nat.floor_lt (mul_nonneg (p.trans l) y.le) |>.mpr (by push_cast; nlinarith)
    apply (carried_modulus (terminal_controlled hg hb X) (terminal_unit hg hb X 1)
      (terminal_smooth hg hb X 1) (w:=slabMass α k)
      (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩) s _ _ _ m n 0).trans
    refine add_le_add (by gcongr) ((mul_le_mul_of_nonneg_left z
      (sub_nonneg.mpr (Nat.cast_le.mpr m))).trans ?_)
    rw [← mul_div_assoc, mul_comm _ (9 * cellBudget β),mul_div_assoc,mul_comm (9 * cellBudget β)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ y,add_mul,div_mul_cancel₀ _ y.ne',abs_of_nonpos (sub_nonpos.mpr l)]
    unfold clockIndex
    linarith [Nat.floor_le (mul_nonneg (p.trans l) y.le),Nat.lt_floor_add_one (t*((k:ℝ)+1))]
  rcases le_total t u with l|l
  · exact e ht.1 hu.2 l
  rw [abs_sub_comm,abs_sub_comm t]
  exact e hu.1 ht.2 l

-- REPORTS
end SK
end
end
#check SK.carried_modulus
#print axioms SK.carried_modulus
#check SK.indexed_weight_bound
#print axioms SK.indexed_weight_bound
