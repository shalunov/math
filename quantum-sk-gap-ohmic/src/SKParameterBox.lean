module
public import SKGainAverage

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

def boxSide : Measure ℝ := volume.restrict (Set.Icc (1:ℝ) 2)
instance boxSideProb : IsProbabilityMeasure boxSide :=
  ⟨by rw [boxSide,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc];norm_num⟩
def boxLaw : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => boxSide)
instance boxProb : IsProbabilityMeasure boxLaw := by unfold boxLaw;infer_instance

theorem box_support : ∀ᵐ a ∂boxLaw, ∀ k, a k ∈ Set.Icc (1:ℝ) 2 := by
  apply ae_all_iff.mpr
  intro k
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => boxSide) k).quasiMeasurePreserving.ae
    (ae_restrict_mem measurableSet_Icc)

def boxTotal (Γ β γ : ℝ) (X : Kern) (n : ℕ) :=
  ∫ a, jointMean Γ β γ X (id : Fin n → _) a ∂boxLaw

theorem joint_fresh_int (hg : 0 ≤ Γ) (hb : 0 < β) (hn : 0 < n) (γ : ℝ) (X : Kern) :
    Integrable (jointMean Γ β γ X (id : Fin n → _)) boxLaw := by
  let C := (n:ℝ)^(-(1/2-γ))*12 + |correctedPressure n Γ β 1 X|
  refine (integrable_const ((n:ℝ)*C)).mono' (joint_mean_meas hg hb _ _ _).aestronglyMeasurable ?_
  filter_upwards [box_support] with a ha
  rw [Real.norm_eq_abs,joint_mean_fresh hn,abs_mul,Nat.abs_cast]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have w := abs_sub_le (commonPressure n Γ β γ a X) (correctedPressure n Γ β 1 X) 0
  rw [sub_zero,sub_zero] at w
  exact w.trans (add_le_add (common_pressure_cost hg hb hn ha γ X) le_rfl)

theorem box_total_limit (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2) (X : Kern) :
    Tendsto (fun n : ℕ => boxTotal Γ β γ X n / n) atTop (𝓝 (physicalF Γ β X)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [eventually_gt_atTop 0,common_pressure_limit hg hb h X (half_pos e)] with n hn u
  have j := (joint_fresh_int hg hb hn γ X).div_const (n:ℝ)
  have t := integral_sub j (integrable_const (physicalF Γ β X))
  rw [integral_div,integral_const,probReal_univ,one_smul] at t
  rw [dist_eq_norm,boxTotal,← t]
  refine (norm_integral_le_of_norm_le_const (C:=ε/2) ?_).trans_lt (by simpa using half_lt_self e)
  filter_upwards [box_support] with a ha
  rw [Real.norm_eq_abs,joint_mean_fresh hn,mul_div_cancel_left₀ _ (by positivity : (n:ℝ)≠0)]
  exact (u a ha).le

-- REPORTS
end SK
end
end
#check SK.box_support
#print axioms SK.box_support
#check SK.joint_fresh_int
#print axioms SK.joint_fresh_int
#check SK.box_total_limit
#print axioms SK.box_total_limit
