module
public import SKFAligned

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


theorem step_scales (h : controlledLog C F) (j : unitSlope F) (p : d ∈ Set.Icc (0:ℝ) 1)
    (s t x : ℝ) : |massStep d s F x - massStep d t F x| ≤
      heatModulus (Real.sqrt |s^2-t^2|) := by
  have v (r u : ℝ) (e : u^2 ≤ r^2) :
      |massStep d r F x - massStep d u F x| ≤ heatModulus (Real.sqrt |r^2-u^2|) := by
    let c := Real.sqrt |r^2-u^2|
    have o : r^2 = c^2 + u^2 := by
      rw [show c^2 = |r^2-u^2| from Real.sq_sqrt (abs_nonneg _),abs_of_nonneg (sub_nonneg.mpr e)]
      ring
    rw [←combine_step h p.1 o]
    have b := bend_steps (w:=fun _ => d) (heat_step_bound h u p.1)
      (one_bend (heat_unit h j p.1 _)) (fun _ => p) 1 (t:=c) (s:=c) (by simp) x
    rw [one_mul] at b
    exact b
  rcases le_total (t^2) (s^2) with e|e
  · exact v s t e
  rw [abs_sub_comm,abs_sub_comm (s^2)]
  exact v t s e

theorem tower_scales (h : controlledLog C F) (j : unitSlope F) (p : inMass w)
    (s t x : ℝ) (n : ℕ) :
    heatTower w (fun _ => s) n F x ≤ heatTower w (fun _ => t) n F x +
      (n:ℝ)*heatModulus (Real.sqrt |s^2-t^2|) := by
  induction n generalizing C F with
  | zero => simp [heatTower]
  | succ n ih =>
    have a := ih (heat_step_bound h s (p n).1) (heat_unit h j (p n).1 _)
    have b := tower_le (heat_step_bound h s (p n).1) (heat_step_bound h t (p n).1)
      (fun i => (p i).1) (fun _ => le_rfl) (fun _ => t) n
      (fun y => sub_le_iff_le_add'.mp (abs_le.mp (step_scales h j (p n) s t y)).2) x
    change heatTower w (fun _ => s) n (massStep (w n) s F) x ≤
      heatTower w (fun _ => t) n (massStep (w n) t F) x + _
    rw [Nat.cast_succ];linarith only [a,b]

theorem time_threshold (p : t < 1) (u : 0 < s) (v : s ≤ 1) :
    (timeMap t z).val < s ↔ z.val < t + (1-t)*s := by
  simp only [timeMap]
  rw [max_lt_iff,min_lt_iff,div_lt_iff₀ (by linarith)]
  constructor
  · rintro ⟨_,b|b⟩ <;> linarith
  exact fun a => ⟨by linarith,Or.inr (by linarith)⟩

theorem nearby_delay [IsProbabilityMeasure α] (k : ℕ) (p : t < 1) (q : s < 1)
    (e : |t-s| < (1-s)/((k:ℝ)+1)) (i : ℕ) :
    delayMass (slabMass (rescaledLaw t α) k) i ≤ slabMass (rescaledLaw s α) k i := by
  cases i with
  | zero => exact measureReal_nonneg
  | succ i =>
    rw [delayMass,rescaled_cell,rescaled_cell]
    refine measureReal_mono ?_
    intro y hy
    change (timeMap s y).val < level k (i+1+1)
    by_cases b : k+1 < i+1+1
    · apply (timeMap s y).property.2.trans_lt
      rw [level,lt_div_iff₀ (by positivity),one_mul];exact_mod_cast b
    have v := (level_mono k (le_of_not_gt b)).trans_eq (level_top k)
    have u := (level_mono k (Nat.le_succ (i+1))).trans v
    apply (time_threshold q (by unfold level;positivity) v).mpr
    apply ((time_threshold p (by unfold level;positivity) u).mp hy).trans_le
    have a : level k (i+1+1) = level k (i+1) + 1 / ((k:ℝ)+1) := by
      unfold level;push_cast;ring
    have o := mul_le_mul_of_nonneg_right ((le_abs_self _).trans e.le) (sub_nonneg.mpr u)
    have l : 0 ≤ level k (i+1) := by unfold level; positivity
    rw [a]
    nlinarith [mul_nonneg (show 0 ≤ (1-s)/((k:ℝ)+1) by exact div_nonneg (by linarith) (by positivity)) l,
      show (1-s)*(1/((k:ℝ)+1)) = (1-s)/((k:ℝ)+1) by ring]
-- REPORTS
end SK
end
end
#check SK.step_scales
#print axioms SK.step_scales
#check SK.tower_scales
#print axioms SK.tower_scales
#check SK.time_threshold
#print axioms SK.time_threshold
#check SK.nearby_delay
#print axioms SK.nearby_delay
