module
public import SKGridPass

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ}
variable {Γ β : ℝ} {hg : 0 ≤ Γ} {hb : 0 < β} {μ : ProbabilityMeasure (GridSpace β)}

theorem grid_slack (hl : GridLimit hg hb μ) (a b v : Tick β) (ab : a.val ≤ b.val)
    {η : ℝ} (he : 0 < η) :
    ∀ᵐ z ∂(μ : Measure _), |readQ z a v-readQ z b v| ≤ 2*(Γ*(b.val-a.val)+η) := by
  let s := {z : GridSpace β | 2*(Γ*(b.val-a.val)+η) < |readQ z a v-readQ z b v|}
  have o : IsOpen s := isOpen_lt continuous_const ((read_cont a v).sub (read_cont b v)).abs
  rw [ae_iff]
  simp only [not_le]
  apply limit_zero_open hl s o
  obtain ⟨c,hc,h⟩ := activity_speed hg hb (b.val-a.val) η he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (volume_exp_zero hc 1) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [one_mul]
  refine annealed_le hg hb.le (observe_grid_meas _ _ o.measurableSet) fun d => ?_
  have := gibbs_probability d hg hb.le
  have arc := direct_arc a.property.1.1 ab b.property.1.2 measurableSet_Ioc
    Ioo_subset_Ioc_self Ioc_subset_Icc_self
  refine le_trans ?_ (h n d _ arc)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [closed_history d Γ β] with p hp
  intro t
  change 2*(Γ*(b.val-a.val)+η) < |Q p a v-Q p b v| at t
  exact lt_of_not_ge fun e => t.not_ge (cell_change hn p hp.1 (Set.left_mem_Icc.mpr ab)
    (Set.right_mem_Icc.mpr ab) e v)

theorem grid_lip (hl : GridLimit hg hb μ) (a b v : Tick β) :
    ∀ᵐ z ∂(μ : Measure _), |readQ z a v-readQ z b v| ≤ 2*Γ*|a.val-b.val| := by
  wlog ab : a.val ≤ b.val generalizing a b
  · simp only [abs_sub_comm a.val,abs_sub_comm (readQ _ a _)]
    exact this b a (le_of_not_ge ab)
  have h := ae_all_iff.mpr (fun k : ℕ => grid_slack hl a b v ab
    (η := 1/((k:ℝ)+1)) (by positivity))
  filter_upwards [h] with z hz
  rw [abs_sub_comm a.val,abs_of_nonneg (sub_nonneg.mpr ab)]
  by_contra! e
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (half_pos (sub_pos.mpr e))
  linarith [hz k]

-- REPORTS
end SK
end
end
#check SK.grid_slack
#print axioms SK.grid_slack
#check SK.grid_lip
#print axioms SK.grid_lip
