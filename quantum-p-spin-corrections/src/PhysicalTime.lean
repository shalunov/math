module

public import Paper3.PotentialLoops
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
open scoped ENNReal Interval
namespace Paper3.PhysicalGlue
open Paper3.Labels
variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

def clockJoin (L : ℝ) (u : ι → ℝ) (v : κ → ℝ) : (ι ⊕ κ) → ℝ :=
  Sum.elim u (fun j => L+v j)

theorem parity_add (x : Spin n) (d e : Profile n) :
    Labels.parity x (d+e) = Labels.parity (Labels.parity x d) e := by
  funext i
  change xor (x i) (decide ((d i+e i)%2=1)) =
    xor (xor (x i) (decide (d i%2=1))) (decide (e i%2=1))
  by_cases hd : d i%2 = 1 <;> by_cases he : e i%2 = 1
  · have hh : (d i + e i) % 2 ≠ 1 := by omega
    cases x i <;> simp [hd,he,hh]
  · have hh : (d i + e i) % 2 = 1 := by omega
    cases x i <;> simp [hd,he,hh]
  · have hh : (d i + e i) % 2 = 1 := by omega
    cases x i <;> simp [hd,he,hh]
  · have hh : (d i + e i) % 2 ≠ 1 := by omega
    cases x i <;> simp [hd,he,hh]

theorem final_join (c : ι → Fin n) (d : κ → Fin n) (x : Spin n) :
    finalSpin (Sum.elim c d) x = finalSpin d (finalSpin c x) := by
  have h : Labels.multiplicity (Sum.elim c d) = Labels.multiplicity c + Labels.multiplicity d := by
    funext i
    simp only [Labels.multiplicity,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.add_apply]
    congr 1 <;> (apply sum_congr rfl; intro j hj; by_cases h : _ = i <;> simp [h])
  unfold finalSpin
  rw [h,parity_add]

theorem closure_global (c : ι → Fin n) (d : κ → Fin n) (x : Spin n) :
    finalSpin d (finalSpin c x) = x ↔
      ∀ i, (Labels.multiplicity c i + Labels.multiplicity d i) % 2 = 0 := by
  unfold finalSpin
  rw [← parity_add]
  unfold Labels.parity
  rw [funext_iff]
  apply forall_congr'
  intro i
  change (xor (x i) (decide ((Labels.multiplicity c i + Labels.multiplicity d i)%2=1)) = x i) ↔ _
  generalize Labels.multiplicity c i + Labels.multiplicity d i = k
  cases x i <;> simp <;> omega

theorem state_left (c : ι → Fin n) (d : κ → Fin n) (x : Spin n)
    (L t : ℝ) (u : ι → ℝ) (v : κ → ℝ) (ht : t < L) (hv : ∀ j, 0 ≤ v j) :
    atTime (Sum.elim c d) x (clockJoin L u v) t = atTime c x u t := by
  unfold atTime
  congr 1
  funext i
  have hh (j : κ) : ¬ L+v j ≤ t := by linarith [hv j]
  simp only [Fintype.sum_sum_type,clockJoin,Sum.elim_inl,Sum.elim_inr,hh,and_false,if_false,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro j hj
  by_cases h : c j = i ∧ u j ≤ t <;> simp [h]

theorem state_right (c : ι → Fin n) (d : κ → Fin n) (x : Spin n)
    (L t : ℝ) (u : ι → ℝ) (v : κ → ℝ) (ht : 0 ≤ t) (hu : ∀ j, u j ≤ L) :
    atTime (Sum.elim c d) x (clockJoin L u v) (L+t) = atTime d (finalSpin c x) v t := by
  have hh (j : ι) : u j ≤ L+t := by linarith [hu j]
  unfold atTime finalSpin
  rw [← parity_add]
  congr 1
  funext i
  simp only [Fintype.sum_sum_type,clockJoin,Sum.elim_inl,Sum.elim_inr,hh,and_true,
    add_le_add_iff_left,Labels.multiplicity,Pi.add_apply]

theorem interval_work_join (V : Spin n → ℝ) (c : ι → Fin n) (d : κ → Fin n) (x : Spin n)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (u : ι → ℝ) (v : κ → ℝ)
    (hu : ∀ j, u j ≤ L) (hv : ∀ j, 0 ≤ v j) :
    work V (Sum.elim c d) x (L+R) (clockJoin L u v) =
    work V c x L u + work V d (finalSpin c x) R v := by
  let f := fun t => V (atTime (Sum.elim c d) x (clockJoin L u v) t)
  have hf : Measurable f := (measurable_of_countable V).comp
    ((at_meas (Sum.elim c d) x).comp (f:=fun t : ℝ => (clockJoin L u v,t))
      (measurable_const.prodMk measurable_id))
  have hi (a b : ℝ) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (Integrable.of_bound hf.aestronglyMeasurable ‖V‖
        (ae_of_all _ fun _ => norm_le_pi_norm V _))
  have hl : (∫ t in (0:ℝ)..L, f t) = work V c x L u := by
    unfold work
    rw [intervalIntegral.integral_of_le hL,← integral_Ico_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ico (fun t ht =>
      congrArg V (state_left c d x L t u v ht.2 hv))
  have hr : (∫ t in L..(L+R), f t) = work V d (finalSpin c x) R v := by
    have hcv : (∫ t in L..(L+R), f t) = ∫ t in (0:ℝ)..R, f (t+L) := by
      simpa only [zero_add, add_comm R L] using
        (intervalIntegral.integral_comp_add_right f (a:=0) (b:=R) L).symm
    rw [hcv]
    unfold work
    rw [intervalIntegral.integral_of_le hR,integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change f (t+L) = _
    rw [add_comm t L]
    exact congrArg V (state_right c d x L t u v ht.1.le hu)
  have ht : 0 ≤ L+R := add_nonneg hL hR
  change (∫ t in Set.Icc (0:ℝ) (L+R), f t) = _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht,
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 L hL) (hi L (L+R) (by linarith)),hl,hr]

theorem joined_boltzmann_weight (V : Spin n → ℝ) (c : ι → Fin n) (d : κ → Fin n) (x : Spin n)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (u : ι → ℝ) (v : κ → ℝ)
    (hu : ∀ j, u j ≤ L) (hv : ∀ j, 0 ≤ v j) :
    Real.exp (work V (Sum.elim c d) x (L+R) (clockJoin L u v)) =
      Real.exp (work V c x L u) * Real.exp (work V d (finalSpin c x) R v) := by
  rw [interval_work_join V c d x hL hR u v hu hv,Real.exp_add]

#print axioms closure_global
#print axioms interval_work_join
#print axioms joined_boltzmann_weight
end Paper3.PhysicalGlue

