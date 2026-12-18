module

public import PhysicalFinalTransfer
@[expose] public section

noncomputable section
open MeasureTheory Filter Finset
open scoped Interval
namespace Paper3.PhysicalGlue
open Paper3.Labels
variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def vectorWork (V : Spin n → E) (c : ι → Fin n) (x : Spin n) (L : ℝ) (u : ι → ℝ) :=
  ∫ t in Set.Icc (0:ℝ) L, V (atTime c x u t)

theorem vector_work_join (V : Spin n → E) (c : ι → Fin n) (d : κ → Fin n) (x : Spin n)
    {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (u : ι → ℝ) (v : κ → ℝ)
    (hu : ∀ j, u j ≤ L) (hv : ∀ j, 0 ≤ v j) :
    vectorWork V (Sum.elim c d) x (L+R) (clockJoin L u v) =
    vectorWork V c x L u + vectorWork V d (finalSpin c x) R v := by
  let f := fun t => V (atTime (Sum.elim c d) x (clockJoin L u v) t)
  have hf : Measurable f := (measurable_of_countable V).comp
    ((at_meas (Sum.elim c d) x).comp (f:=fun t : ℝ => (clockJoin L u v,t))
      (measurable_const.prodMk measurable_id))
  have hi (a b : ℝ) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (Integrable.of_bound hf.aestronglyMeasurable ‖V‖
        (ae_of_all _ fun _ => norm_le_pi_norm V _))
  have hl : (∫ t in (0:ℝ)..L, f t) = vectorWork V c x L u := by
    unfold vectorWork
    rw [intervalIntegral.integral_of_le hL,← integral_Ico_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,← integral_Ico_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Ico (fun t ht =>
      congrArg V (state_left c d x L t u v ht.2 hv))
  have hr : (∫ t in L..(L+R), f t) = vectorWork V d (finalSpin c x) R v := by
    have hcv : (∫ t in L..(L+R), f t) = ∫ t in (0:ℝ)..R, f (t+L) := by
      simpa only [zero_add, add_comm R L] using
        (intervalIntegral.integral_comp_add_right f (a:=0) (b:=R) L).symm
    rw [hcv]
    unfold vectorWork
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

theorem vector_work_relabel (V : Spin n → E) (e : ι ≃ κ) (c : κ → Fin n) (x : Spin n)
    (u : κ → ℝ) (L : ℝ) : vectorWork V (c ∘ e) x L (u ∘ e) = vectorWork V c x L u := by
  unfold vectorWork
  simp_rw [atTime_relabel]

#print axioms vector_work_join
end Paper3.PhysicalGlue

