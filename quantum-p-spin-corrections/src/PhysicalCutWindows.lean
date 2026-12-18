module

public import PhysicalHalfCuts
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
open scoped Interval
namespace Paper3.OpenGlue
open Paper3.PhysicalGlue Paper3.Labels
variable {n : ℕ}

theorem selected_left_clock_le {q k : Profile n} (a : Allocations q k) (δ : ℝ)
    (w : OpenSlots q → ℝ) (ha : asPattern a = chosenPattern δ w) :
    ∀ j, extractLeft a w j < δ := by
  intro j
  have he := slotSplit_left a j
  rw [ha] at he
  exact of_decide_eq_true he

theorem selected_right_clock_ge {q k : Profile n} (a : Allocations q k) (δ : ℝ)
    (w : OpenSlots q → ℝ) (ha : asPattern a = chosenPattern δ w) :
    ∀ j, 0 ≤ extractRight a δ w j := by
  intro j
  have he := slotSplit_right a j
  rw [ha] at he
  exact sub_nonneg.mpr (not_lt.mp (of_decide_eq_false he))

theorem selected_left_path {q k : Profile n} (a : Allocations q k) (δ : ℝ)
    (x : Spin n) (w : OpenSlots q → ℝ) (ha : asPattern a = chosenPattern δ w)
    {t : ℝ} (ht : t<δ) :
    atTime (site q) x w t = atTime (site k) x (extractLeft a w) t := by
  rw [← atTime_relabel (slotSplit a)]
  unfold site
  rw [slotSplit_labels,split_clock_recovers]
  exact state_left _ _ x δ t _ _ ht (selected_right_clock_ge a δ w ha)

theorem selected_right_path {q k : Profile n} (a : Allocations q k) (δ : ℝ)
    (x : Spin n) (w : OpenSlots q → ℝ) (ha : asPattern a = chosenPattern δ w)
    {t : ℝ} (ht : 0≤t) :
    atTime (site q) x w (δ+t) =
      atTime (site (fun i=>q i-k i)) (finalSpin (site k) x) (extractRight a δ w) t := by
  rw [← atTime_relabel (slotSplit a)]
  unfold site
  rw [slotSplit_labels,split_clock_recovers]
  exact state_right _ _ x δ t _ _ ht (fun j => (selected_left_clock_le a δ w ha j).le)

theorem positive_clocks_start {q : Profile n} (x : Spin n) (w : OpenSlots q → ℝ)
    (hw : ∀ j, 0 < w j) : atTime (site q) x w 0=x := by
  funext i
  unfold atTime Labels.parity
  have hh (j : OpenSlots q) : ¬ w j ≤ 0 := (hw j).not_ge
  simp [hh]

theorem selected_left_mean {q k : Profile n} (a : Allocations q k) (p : ℕ) (δ : ℝ)
    (x : Spin n) (w : OpenSlots q → ℝ) (ha : asPattern a = chosenPattern δ w) :
    openFeatureMean p δ k x (extractLeft a w) =
      δ⁻¹ • ∫ t in Set.Icc (0:ℝ) δ, FrozenUpper.physical_feature p (atTime (site q) x w t) := by
  unfold openFeatureMean
  congr 1
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← integral_Ico_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro t ht
  exact congrArg (FrozenUpper.physical_feature p) (selected_left_path a δ x w ha ht.2).symm

theorem selected_right_window_mean {q k : Profile n} (a : Allocations q k) (p : ℕ)
    (δ : ℝ) (x : Spin n) (w : OpenSlots q → ℝ) (ha : asPattern a = chosenPattern δ w)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    (∫ u in Set.Icc s t,
       FrozenUpper.physical_feature p
         (atTime (site (fun i=>q i-k i)) (finalSpin (site k) x) (extractRight a δ w) u)) =
      ∫ u in Set.Icc (δ+s) (δ+t), FrozenUpper.physical_feature p (atTime (site q) x w u) := by
  have he : (∫ u in Set.Icc s t,
       FrozenUpper.physical_feature p
         (atTime (site (fun i=>q i-k i)) (finalSpin (site k) x) (extractRight a δ w) u)) =
      ∫ u in Set.Icc s t, FrozenUpper.physical_feature p (atTime (site q) x w (u+δ)) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    change FrozenUpper.physical_feature p _ = FrozenUpper.physical_feature p (atTime (site q) x w (u+δ))
    rw [add_comm u δ]
    exact congrArg (FrozenUpper.physical_feature p) (selected_right_path a δ x w ha (hs.trans hu.1)).symm
  rw [he]
  rw [show δ+s = s+δ by ring, show δ+t = t+δ by ring]
  have hst' : s+δ ≤ t+δ := by linarith
  simp only [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le hst,← intervalIntegral.integral_of_le hst']
  simpa only [add_comm δ s,add_comm δ t] using
    (intervalIntegral.integral_comp_add_right (fun u => FrozenUpper.physical_feature p (atTime (site q) x w u))
      (a:=s) (b:=t) δ)

#print axioms selected_left_mean
#print axioms selected_right_window_mean
end Paper3.OpenGlue

