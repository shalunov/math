module
public import SKSizeOverlap

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ γ : ℝ} {a : ℕ → ℝ} {K D : Kern}
variable {V : History n → ℝ} {ι : Type} [Fintype ι]

theorem amplitude_change (hn : 0 < n) {u : ℝ} (h : u ∈ Set.Icc (0:ℝ) 1) :
    |((n:ℝ)+1)^u - (n:ℝ)^u| ≤ (n:ℝ)^u / n := by
  have l : (n:ℝ)^u ≤ ((n:ℝ)+1)^u := Real.rpow_le_rpow (by positivity) (by linarith) h.1
  have a : (1:ℝ) ≤ (n+1:ℝ)/(n:ℝ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have e := Real.rpow_le_rpow_of_exponent_le a h.2
  rw [Real.div_rpow (by positivity) (by positivity),Real.rpow_one,
    div_le_iff₀ (by positivity)] at e
  rw [abs_of_nonneg (sub_nonneg.mpr l)]
  refine sub_le_iff_le_add.mpr (e.trans_eq ?_)
  field_simp
  ring

theorem one_power_change (hn : 0 < n) {u : ℝ} (h : u ∈ Set.Icc (0:ℝ) 1)
    (β : ℝ) (z : Replicas (n+1)) (k : ℕ) :
    |((n:ℝ)+1)^u * staticCoord β z ^ k - (n:ℝ)^u * retainedCoord β z ^ k| ≤
      (1+2*(k:ℝ)) * (n:ℝ)^(u-1) := by
  rw [show ((n:ℝ)+1)^u * staticCoord β z ^ k - (n:ℝ)^u * retainedCoord β z ^ k =
      (((n:ℝ)+1)^u - (n:ℝ)^u)*staticCoord β z ^ k +
        (n:ℝ)^u*(staticCoord β z ^ k - retainedCoord β z ^ k) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^u),
    Real.rpow_sub_one (by positivity)]
  have i := (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (n:=k)
    (abs_nonneg _) (static_abs β z))).trans (amplitude_change hn h)
  have j := mul_le_mul_of_nonneg_left ((coordinate_power hn β z k).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith : (n:ℝ) ≤ n+1)))
      (by positivity : 0 ≤ (n:ℝ)^u)
  exact (add_le_add i j).trans_eq (by ring)

def changeTerm (β γ : ℝ) (a : ℕ → ℝ) (z : Replicas (n+1)) (k : ℕ) :=
  ((1/2:ℝ)^(k+1)*a k)^2 *
    (((n:ℝ)+1)^(2*γ) * staticCoord β z ^ (k+1) - (n:ℝ)^(2*γ) * retainedCoord β z ^ (k+1))

theorem change_price (hn : 0 < n) (h : γ ∈ Set.Icc (0:ℝ) (1/2))
    (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2) (β : ℝ) (z : Replicas (n+1)) (k : ℕ) :
    ‖changeTerm β γ a z k‖ ≤ (1/2:ℝ)^k*(k+3)*(2*(n:ℝ)^(2*γ-1)) := by
  have m : ((1/2:ℝ)^(k+1)*a k)^2 ≤ (1/2:ℝ)^k := by
    have r : (1/2:ℝ)^(k+1)*a k ≤ (1/2:ℝ)^k := by
      rw [pow_succ,mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (by linarith [(ha k).2])
    have s : 0 ≤ a k := by linarith [(ha k).1]
    exact (pow_le_pow_left₀ (by positivity) r 2).trans (by
      rw [sq];exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)))
  rw [Real.norm_eq_abs,changeTerm,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul m (one_power_change hn (u:=2*γ) ⟨by linarith [h.1],by linarith [h.2]⟩
    β z (k+1)) (abs_nonneg _) (by positivity)).trans ?_
  push_cast
  rw [← mul_assoc,mul_comm 2 ((n:ℝ)^(2*γ-1))]
  nlinarith [show 0 ≤ (1/2:ℝ)^k * (n:ℝ)^(2*γ-1) by positivity]


theorem change_sum (hn : 0 < n) (h : γ ∈ Set.Icc (0:ℝ) (1/2))
    (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2) (β : ℝ) (z : Replicas (n+1)) :
    Summable (fun k => ‖changeTerm β γ a z k‖) ∧
      |∑' k, changeTerm β γ a z k| ≤ 16 * (n:ℝ)^(2*γ-1) := by
  have t := base_price.mul_right (2*(n:ℝ)^(2*γ-1))
  have m := t.summable.of_nonneg_of_le (fun _ => norm_nonneg _) (change_price hn h ha β z)
  rw [← Real.norm_eq_abs]
  exact ⟨m,(m.of_norm.hasSum.norm_le_of_bounded t (change_price hn h ha β z)).trans_eq (by ring)⟩

theorem change_zero (β : ℝ) (h : γ ∈ Set.Ico (0:ℝ) (1/2)) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ a : ℕ → ℝ, (∀ k, a k ∈ Set.Icc (1:ℝ) 2) →
      ∀ z : Replicas (n+1), |∑' k, changeTerm β γ a z k| < ε := by
  have s := ((tendsto_rpow_neg_atTop (show 0 < 1-2*γ by linarith [h.2])).comp
    tendsto_natCast_atTop_atTop).const_mul 16
  rw [mul_zero] at s
  filter_upwards [eventually_gt_atTop 0,s.eventually (gt_mem_nhds p)] with n hn e a ha z
  apply (change_sum hn ⟨h.1,h.2.le⟩ ha β z).2.trans_lt
  rwa [show 2*γ-1 = -(1-2*γ) by ring]

-- REPORTS
end SK
end
end
#check SK.amplitude_change
#print axioms SK.amplitude_change
#check SK.one_power_change
#print axioms SK.one_power_change
#check SK.change_price
#print axioms SK.change_price
#check SK.change_sum
#print axioms SK.change_sum
#check SK.change_zero
#print axioms SK.change_zero
