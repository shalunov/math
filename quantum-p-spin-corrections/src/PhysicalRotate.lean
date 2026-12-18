module

public import PhysicalTime
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
open scoped Interval
namespace Paper3.PhysicalGlue
open Paper3.Labels
variable {n : ℕ} {ι : Type} [Fintype ι]

def onCircle (T r : ℝ) (s : ℝ) := if r<s then s-r else s+T-r
def rotateClocks (T r : ℝ) (u : ι → ℝ) := fun j => onCircle T r (u j)
def prefixCounts (c : ι → Fin n) (u : ι → ℝ) (t : ℝ) : Profile n :=
  fun i => ∑ j, if c j=i ∧ u j≤t then 1 else 0

theorem circFirst_count (c : ι → Fin n) (u : ι → ℝ) {T r t : ℝ}
    (hu : ∀ j, 0 < u j) (ht : 0 ≤ t) (ht' : t ≤ T-r) :
    prefixCounts c u r + prefixCounts c (rotateClocks T r u) t = prefixCounts c u (r+t) := by
  funext i
  simp only [prefixCounts,Pi.add_apply,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hc : c j=i
  · simp only [hc,true_and,rotateClocks,onCircle]
    by_cases h : r < u j
    · have he : u j-r ≤ t ↔ u j ≤ r+t := by constructor <;> intro hh <;> linarith
      simp [h,not_le.mpr h,he]
    · have he : ¬ u j+T-r ≤ t := by linarith [hu j]
      have hf : u j ≤ r+t := by linarith [le_of_not_gt h]
      simp [h,le_of_not_gt h,he,hf]
  · simp [hc]

theorem circSecond_count (c : ι → Fin n) (u : ι → ℝ) {T r t : ℝ}
    (hu : ∀ j, u j ≤ T) (ht : T-r ≤ t) (ht' : t ≤ T) :
    prefixCounts c u r + prefixCounts c (rotateClocks T r u) t =
      Labels.multiplicity c + prefixCounts c u (r+t-T) := by
  funext i
  simp only [prefixCounts,Labels.multiplicity,Pi.add_apply,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hc : c j=i
  · simp only [hc,true_and,if_true,rotateClocks,onCircle]
    by_cases h : r < u j
    · have he : u j-r ≤ t := by linarith [hu j]
      have hf : ¬ u j ≤ r+t-T := by linarith
      simp [h,not_le.mpr h,he,hf]
    · have he : u j+T-r ≤ t ↔ u j ≤ r+t-T := by constructor <;> intro hh <;> linarith
      simp [h,le_of_not_gt h,he]
  · simp [hc]

theorem circFirst_state (c : ι → Fin n) (x : Spin n) (u : ι → ℝ) {T r t : ℝ}
    (hu : ∀ j, 0 < u j) (ht : 0 ≤ t) (ht' : t ≤ T-r) :
    atTime c (atTime c x u r) (rotateClocks T r u) t = atTime c x u (r+t) := by
  change Labels.parity (Labels.parity x (prefixCounts c u r)) (prefixCounts c (rotateClocks T r u) t) =
    Labels.parity x (prefixCounts c u (r+t))
  rw [← parity_add,circFirst_count c u hu ht ht']

theorem circSecond_state (c : ι → Fin n) (x : Spin n) (u : ι → ℝ) {T r t : ℝ}
    (hu : ∀ j, u j ≤ T) (ht : T-r ≤ t) (ht' : t ≤ T) (hclose : finalSpin c x=x) :
    atTime c (atTime c x u r) (rotateClocks T r u) t = atTime c x u (r+t-T) := by
  change Labels.parity (Labels.parity x (prefixCounts c u r)) (prefixCounts c (rotateClocks T r u) t) =
    Labels.parity x (prefixCounts c u (r+t-T))
  rw [← parity_add,circSecond_count c u hu ht ht',parity_add]
  exact congrArg (fun y => Labels.parity y (prefixCounts c u (r+t-T))) hclose

theorem rotate_work (V : Spin n → ℝ) (c : ι → Fin n) (x : Spin n) (u : ι → ℝ)
    {T r : ℝ} (hr : 0 ≤ r) (hrt : r ≤ T) (hu : ∀ j, u j ∈ Set.Ioc 0 T)
    (hclose : finalSpin c x=x) :
    work V c (atTime c x u r) T (rotateClocks T r u) = work V c x T u := by
  let f := fun t => V (atTime c x u t)
  let g := fun t => V (atTime c (atTime c x u r) (rotateClocks T r u) t)
  have hT : 0 ≤ T := hr.trans hrt
  have hleft (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ T-r) : g t = f (t+r) := by
    rw [add_comm t r]
    exact congrArg V (circFirst_state c x u (fun j => (hu j).1) ht ht')
  have hright (t : ℝ) (ht : T-r ≤ t) (ht' : t ≤ T) : g t = f (t+(r-T)) := by
    rw [show t+(r-T)=r+t-T by ring]
    exact congrArg V (circSecond_state c x u (fun j => (hu j).2) ht ht' hclose)
  have int (y : Spin n) (w : ι → ℝ) (a b : ℝ) (hab : a ≤ b) :
    IntervalIntegrable (fun t => V (atTime c y w t)) volume a b := by
    have hm := (measurable_of_countable V).comp
      ((at_meas c y).comp (f:=fun t : ℝ => (w,t)) (measurable_const.prodMk measurable_id))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (Integrable.of_bound hm.aestronglyMeasurable ‖V‖ (ae_of_all _ fun _ => norm_le_pi_norm V _))
  have hs₁ : (∫ t in (0:ℝ)..(T-r), g t) = ∫ t in r..T, f t := by
    have hadd := intervalIntegral.integral_comp_add_right f (a:=0) (b:=T-r) r
    rw [zero_add,sub_add_cancel] at hadd
    rw [← hadd,intervalIntegral.integral_of_le (sub_nonneg.mpr hrt),intervalIntegral.integral_of_le (sub_nonneg.mpr hrt)]
    exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => hleft t ht.1.le ht.2)
  have hs₂ : (∫ t in (T-r)..T, g t) = ∫ t in (0:ℝ)..r, f t := by
    have hadd := intervalIntegral.integral_comp_add_right f (a:=T-r) (b:=T) (r-T)
    rw [show T-r+(r-T)=0 by ring,show T+(r-T)=r by ring] at hadd
    have hh : T-r ≤ T := by linarith
    rw [← hadd,intervalIntegral.integral_of_le hh,intervalIntegral.integral_of_le hh]
    exact setIntegral_congr_fun measurableSet_Ioc (fun t ht => hright t ht.1.le ht.2)
  have hg₁ : IntervalIntegrable g volume 0 (T-r) := int _ _ _ _ (sub_nonneg.mpr hrt)
  have hg₂ : IntervalIntegrable g volume (T-r) T := int _ _ _ _ (by linarith)
  have hf₁ : IntervalIntegrable f volume 0 r := int _ _ _ _ hr
  have hf₂ : IntervalIntegrable f volume r T := int _ _ _ _ hrt
  change (∫ t in Set.Icc (0:ℝ) T, g t) = ∫ t in Set.Icc (0:ℝ) T, f t
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT,
    ← intervalIntegral.integral_of_le hT,← intervalIntegral.integral_add_adjacent_intervals hg₁ hg₂,
    ← intervalIntegral.integral_add_adjacent_intervals hf₁ hf₂,hs₁,hs₂,add_comm]

#print axioms circFirst_state
#print axioms circSecond_state
#print axioms rotate_work
end Paper3.PhysicalGlue

