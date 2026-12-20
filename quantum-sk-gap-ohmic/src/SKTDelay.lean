module
public import SKTRefine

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


def delayMass (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => w i

theorem delay_nn (p : ∀ i, 0 ≤ w i) : ∀ j, 0 ≤ delayMass w j
  | 0 => le_rfl
  | i+1 => p i

theorem delay_price (h : controlledLog C F) (j : unitSlope F)
    (p : ∀ i, 0 ≤ w i) (u : ∀ i, w i ≤ 1) (k : ℕ) (s x : ℝ) :
    heatTower w (fun _ => s) k F x ≤
      heatTower (delayMass w) (fun _ => s) k F x + 2*heatModulus s := by
  obtain ⟨A,g⟩ := heat_tree_control k (fun _ => s) h p
  have b := heat_first_bound g (tower_unit h j p _ _) x s
  have a := delay_nn p
  have e : massStep 0 s (heatTower w (fun _ => s) k F) =
      heatTower (delayMass w) (fun _ => s) (k+1) F := by
    rw [heat_from_left]; rfl
  rw [e] at b
  have t := tower_le (heat_step_bound h s (a k)) h a (fun i => le_rfl) (fun _ => s) k
    (fun y => heat_last_bound h j (a k) (by cases k;exact zero_le_one;exact u _) y s) x
  change heatTower (delayMass w) (fun _ => s) (k+1) F x ≤ _ at t
  linarith only [t,b]

theorem cross_level (k m i : ℕ) :
    level k (i/(m+1)) ≤ level m (i/(k+1)+1) := by
  unfold level
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h : i/(m+1)*(m+1) ≤ (i/(k+1)+1)*(k+1) :=
    (Nat.div_mul_le_self i (m+1)).trans
      ((Nat.div_lt_iff_lt_mul (by omega : 0 < k+1)).mp (Nat.lt_succ_self _)).le
  exact_mod_cast h

theorem cross_law [IsProbabilityMeasure α] (k m i : ℕ) :
    repeatMass (m+1) (delayMass (slabMass α k)) i ≤
    repeatMass (k+1) (slabMass α m) i := by
  unfold repeatMass
  have h := cross_level k m i
  cases e : i/(m+1) with
  | zero => exact measureReal_nonneg
  | succ a =>
    rw [e] at h
    exact measureReal_mono fun _ hu => (show _ < level k (a+1) from hu).trans_le h

theorem subscale (β : ℝ) (k m : ℕ) :
    (β / Real.sqrt ((k:ℝ)+1))^2 =
      (↑(m+1:ℕ):ℝ) * (β / (Real.sqrt ((k:ℝ)+1)*Real.sqrt ((m:ℝ)+1)))^2 := by
  rw [div_pow,div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  push_cast
  field_simp

theorem compare_towers (h : controlledLog C F) (j : unitSlope F)
    (β : ℝ) (α : Measure ↥Band) [IsProbabilityMeasure α] (k m : ℕ) (x : ℝ) :
    heatTower (slabMass α k) (treeSite β k) (k+1) F x ≤
      heatTower (slabMass α m) (treeSite β m) (m+1) F x +
        2 * heatModulus (β / Real.sqrt ((k:ℝ)+1)) := by
  have a (i) : 0 ≤ slabMass α k i := measureReal_nonneg
  have b (i) : 0 ≤ slabMass α m i := measureReal_nonneg
  have z := subscale β m k
  rw [mul_comm (Real.sqrt ((m:ℝ)+1))] at z
  unfold treeSite
  apply (delay_price h j a (fun _ => measureReal_le_one) _ _ _).trans
  apply add_le_add_left
  rw [← tower_refine h (delay_nn a) _ (subscale β k m),← tower_refine h b _ z,
    Nat.mul_comm (m+1) (k+1)]
  simpa only [add_zero] using tower_le (w:=repeatMass (m+1) (delayMass (slabMass α k))) h h (fun _ => delay_nn a _)
    (cross_law (α:=α) k m) (fun _ => β / (Real.sqrt ((k:ℝ)+1)*Real.sqrt ((m:ℝ)+1)))
    ((k+1)*(m+1)) (E:=0) (fun _ => le_add_of_nonneg_right le_rfl) x

-- REPORTS
end SK
end
end
#check SK.delay_nn
#print axioms SK.delay_nn
#check SK.delay_price
#print axioms SK.delay_price
#check SK.cross_level
#print axioms SK.cross_level
#check SK.cross_law
#print axioms SK.cross_law
#check SK.subscale
#print axioms SK.subscale
#check SK.compare_towers
#print axioms SK.compare_towers
