module
public import SKPickedPrice

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X : Kern}

variable {h : PowerDraw n}

theorem part_tame_pick (I : Fin n → Fin m) (β γ : ℝ) (a : ℕ → ℝ) (s : Finset ℕ)
    (g : PowerDraw n) : Tame (pickedPart I β γ a s g) := by
  rw [part_score]
  exact score_tame (tame_const _) (slice_tame_load I β γ a s) _ _ _

theorem part_cap (I : Fin n → Fin m) (hn : 0 < n) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2)
    (r : Summable (fun k => randomBill k h)) (β γ : ℝ) (s : Finset ℕ) (p : History m) :
    |pickedPart I β γ a s h p| ≤ seriesCap γ h := by
  have t := (base_price.add r.hasSum).mul_right (Real.sqrt n)
  rw [pickedPart,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^γ),seriesCap,
    Real.rpow_add (by positivity),← Real.sqrt_eq_rpow,mul_assoc,mul_comm (Real.sqrt n)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (fun k _ => (Real.norm_eq_abs _).symm.le.trans (picked_price I hn a ha h β p k))).trans ?_)
  exact (t.summable.sum_le_tsum s (fun k _ => mul_nonneg (add_nonneg (by positivity)
     (random_pos _ _)) (Real.sqrt_nonneg _))).trans_eq t.tsum_eq

theorem picked_joint (I : Fin n → Fin m) (β γ : ℝ) :
    Measurable (fun z : ((ℕ → ℝ) × PowerDraw n) × History m =>
      pickedSum I β γ z.1.1 z.1.2 z.2) := by
  unfold pickedSum pickedTerm tensorForm multiCoeff
  refine measurable_const.mul (Measurable.tsum fun k => Measurable.mul (by fun_prop) ?_)
  refine Finset.measurable_fun_sum _ fun u _ => Measurable.mul ?_ (by fun_prop)
  exact Finset.measurable_fun_prod _ fun j _ =>
    ((mean_tame β (I (u j))).1.comp measurable_snd).div_const _

theorem picked_tame (I : Fin n → Fin m) (hn : 0 < n) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2)
    (r : Summable (fun k => randomBill k h)) (β γ : ℝ) : Tame (pickedSum I β γ a h) :=
  ⟨(picked_joint I β γ).comp ((measurable_const (a:=(a,h))).prodMk measurable_id),seriesCap γ h,
    fun p => (picked_cap I hn a ha h r β γ p).2⟩

theorem picked_convergence (μ : Measure (History m)) [IsProbabilityMeasure μ]
    (I : Fin n → Fin m) (hn : 0 < n) (ha : ∀ k, a k ∈ Set.Icc (1:ℝ) 2)
    (r : Summable (fun k => randomBill k h)) (β γ : ℝ) :
    Tendsto (fun l : ℕ => Real.log (expoZ μ (pickedPart I β γ a (Finset.range l) h))) atTop
      (𝓝 (Real.log (expoZ μ (pickedSum I β γ a h)))) := by
  apply Tendsto.log _ (expo_pos (picked_tame I hn ha r β γ)).ne'
  unfold expoZ
  apply tendsto_integral_of_dominated_convergence (fun _ => Real.exp (seriesCap γ h))
    (fun l => (part_tame_pick I β γ a _ h).1.exp.aestronglyMeasurable) (integrable_const _)
  · intro l
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (part_cap I hn ha r β γ _ _))
  · filter_upwards with p
    exact (((picked_cap I hn a ha h r β γ p).1.of_norm.hasSum.tendsto_sum_nat).const_mul _).rexp

-- REPORTS
end SK
end
end
#check SK.part_tame_pick
#print axioms SK.part_tame_pick
#check SK.part_cap
#print axioms SK.part_cap
#check SK.picked_joint
#print axioms SK.picked_joint
#check SK.picked_tame
#print axioms SK.picked_tame
#check SK.picked_convergence
#print axioms SK.picked_convergence
