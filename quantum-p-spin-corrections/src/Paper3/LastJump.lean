module

public import Paper3.SignLaw
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace Paper3.Lap
open Cut Thermo
attribute [local instance] PiCountable.metricSpace
variable {n p : ℕ} {β Γ : ℝ}
open Latest
variable {k : ℕ}
def signal (w : Loop) (t : ℝ) := pm (Paper3.value w t)
theorem sig_int (β : ℝ) (w : Loop) : Integrable (signal w) (clock β) := by
  refine Interp.B.int _ (Interp.B.of_bound
    ((measurable_of_countable pm).comp (measurable_value.comp (f := fun t : ℝ => (w, t))
      (measurable_const.prodMk measurable_id))) (c:=1) ?_)
  intro t
  change |pm (Paper3.value w t)| ≤ 1
  unfold pm
  split <;> norm_num

theorem at_fill (i : Fin (2*k)) (b : Bool) (u : Fin (2*k) → ℝ) (r t : ℝ) :
    Paper3.value (encode k b (fill i (r,u))) t =
    xor b (decide (((if r ≤ t then 1 else 0 : ℕ) +
      ∑ j ∈ univ.erase i, if u j ≤ t then 1 else 0) % 2 = 1)) := by
  refine congrArg (fun a : ℕ => xor b (decide (a%2=1))) (show
    (∑ j ∈ range (2*k), if (encode k b (fill i (r,u))).2.2 j ≤ t then 1 else 0 : ℕ) =
    (if r ≤ t then 1 else 0 : ℕ) + ∑ j ∈ univ.erase i, if u j ≤ t then 1 else 0 from ?_)
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [encode,Fin.isLt,dif_pos,Fin.eta]
  rw [← add_sum_erase _ (fun j => if fill i (r,u) j ≤ t then (1:ℕ) else 0) (mem_univ i)]
  simp only [fill,Function.update_self]
  rw [sum_congr (s₁:=univ.erase i) (s₂:=univ.erase i) (g:=fun j => if u j ≤ t then 1 else 0)
    rfl (fun j hj => by simp only [Function.update_of_ne (mem_erase.mp hj).1])]

theorem move_last (i : Fin (2*k)) (b : Bool) (u : Fin (2*k) → ℝ) {r s : ℝ}
    (hrs : r < s) (h : ∀ j, j ≠ i → u j ≤ r) (t : ℝ) :
    signal (encode k b (fill i (r,u))) t - signal (encode k b (fill i (s,u))) t =
      (Set.Ico r s).indicator (fun _ => 2*pm b) t := by
  rw [signal,signal,at_fill,at_fill]
  by_cases ht : t ∈ Set.Ico r s
  · have he : (∑ j ∈ univ.erase i, if u j ≤ t then 1 else 0 : ℕ) = 2*k-1 := by
      rw [sum_congr (s₂:=univ.erase i) (g:=fun _ => (1:ℕ)) rfl
        (fun j hj => if_pos ((h j (mem_erase.mp hj).1).trans ht.1))]
      simp [card_erase_of_mem (mem_univ i)]
    have hi := i.isLt
    rw [he,Set.indicator_of_mem ht,if_pos ht.1,if_neg (not_le.mpr ht.2),
      decide_eq_false (by omega : ¬(1+(2*k-1))%2=1),decide_eq_true (by omega : (0+(2*k-1))%2=1)]
    cases b <;> norm_num [pm]
  rw [Set.indicator_of_notMem ht]
  by_cases hh : r ≤ t
  · rw [if_pos hh,if_pos (le_of_not_gt fun h' => ht ⟨hh,h'⟩ : s ≤ t),sub_self]
  rw [if_neg hh,if_neg (show ¬ s ≤ t from fun h' => hh (hrs.le.trans h')),sub_self]

theorem balance_diff (i : Fin (2*k)) (b : Bool) (u : Fin (2*k) → ℝ) {r s : ℝ}
    (hr : 0 ≤ r) (hs : s ≤ β) (hrs : r < s) (h : ∀ j, j ≠ i → u j ≤ r) :
    balance β (encode k b (fill i (r,u))) - balance β (encode k b (fill i (s,u))) =
      (s-r)*(2*pm b) := by
  change (∫ t, signal _ t ∂clock β) - (∫ t, signal _ t ∂clock β) = _
  rw [← integral_sub (sig_int _ _) (sig_int _ _)]
  simp_rw [move_last i b u hrs h]
  rw [integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul,Measure.real,clock,
    Measure.restrict_apply measurableSet_Ico,Set.inter_eq_self_of_subset_left
      (show Set.Ico r s ⊆ Set.Icc (0:ℝ) β from fun _ hx => ⟨hr.trans hx.1,hx.2.le.trans hs⟩),
    Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr hrs.le)]
end Paper3.Lap
