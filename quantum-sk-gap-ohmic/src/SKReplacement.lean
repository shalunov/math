module
public import SKJointMean

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

theorem retained_cost (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (h : γ ∈ Set.Icc (0:ℝ) (1/2)) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2) (X : Kern) :
    |jointMean Γ β γ X (Fin.castAdd 1 : Fin n → _) a -
     jointMean Γ β γ X (id : Fin (n+1) → _) a| ≤ 16 * (n:ℝ)^(2*γ-1) := by
  have j := joint_log_int hg hb hn γ ha X (Fin.castAdd 1)
  have k := joint_log_int hg hb (Nat.succ_pos n) γ ha X id
  unfold jointMean
  rw [integral_prod _ j,integral_prod _ k,← integral_sub j.integral_prod_left k.integral_prod_left,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=16 * (n:ℝ)^(2*γ-1)) ?_).trans_eq (by simp)
  filter_upwards [joint_mean_split hg hb hn γ ha X (Fin.castAdd 1),
    joint_mean_split hg hb (Nat.succ_pos n) γ ha X id] with g u v
  have := corrected_prob hg hb X g
  rw [Real.norm_eq_abs,u,v,add_sub_add_left_eq_sub]
  exact full_powers _ hn h ha β

theorem replace_retained_bound (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n)
    (h : γ ∈ Set.Icc (0:ℝ) (1/2)) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2) (X : Kern) :
    |(∫ u, (∫ g, markedLog Γ β X (retained β γ a u) g ∂disorder (n+1)) ∂powerLaw n) -
      ((n:ℝ)+1)*commonPressure (n+1) Γ β γ a X| ≤ 16 * (n:ℝ)^(2*γ-1) := by
  have p := retained_cost hg hb hn h ha X
  rw [joint_mean_flip hg hb hn γ ha, joint_mean_fresh (Nat.succ_pos n),Nat.cast_succ] at p
  exact p

theorem replace_retained_uniform : ∀ {Γ β γ : ℝ}, 0 ≤ Γ → 0 < β → γ ∈ Set.Ioo (1/4:ℝ) (1/2) →
  ∀ X : Kern, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ a : ℕ → ℝ, (∀ k, a k ∈ Set.Icc (1:ℝ) 2) →
    |(∫ h, (∫ g, markedLog Γ β X (retained β γ a h) g ∂disorder (n+1)) ∂powerLaw n) -
      ((n:ℝ)+1)*commonPressure (n+1) Γ β γ a X| < ε := by
  intro Γ β γ hg hb h X ε e
  have s := ((tendsto_rpow_neg_atTop (show 0 < 1-2*γ by linarith [h.2])).comp
    tendsto_natCast_atTop_atTop).const_mul 16
  rw [mul_zero] at s
  filter_upwards [eventually_gt_atTop 0,s.eventually (gt_mem_nhds e)] with n hn l a ha
  apply (replace_retained_bound hg hb hn ⟨by linarith [h.1],h.2.le⟩ ha X).trans_lt
  rwa [show 2*γ-1 = -(1-2*γ) by ring]

-- REPORTS
end SK
end
end
#check SK.retained_cost
#print axioms SK.retained_cost
#check SK.replace_retained_bound
#print axioms SK.replace_retained_bound
#check SK.replace_retained_uniform
#print axioms SK.replace_retained_uniform
