module

public import Paper3.Two
@[expose] public section

noncomputable section
open MeasureTheory Finset
namespace Paper3
variable {n p : ℕ}

theorem square_fold {L : ℝ} (hL : 0 ≤ L) (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (hs : ∀ s r, f (s,r) = f (r,s)) :
    (∫ u : Fin 2 → ℝ, f (u 0,u 1) ∂cube L 1) =
    2 * ∫ s in (0:ℝ)..L, ∫ r in (0:ℝ)..s, f (s,r) := by
  let μ := volume.restrict (Set.Icc (0:ℝ) L)
  let D := {z : ℝ × ℝ | z.2 ≤ z.1}
  have hd : MeasurableSet D := measurableSet_le measurable_snd measurable_fst
  have hi : Integrable f (μ.prod μ) := by
    unfold μ
    rw [Measure.prod_restrict,Set.Icc_prod_Icc]
    exact hf.integrableOn_Icc
  have hleft : (∫ z, D.indicator f z ∂μ.prod μ) =
      ∫ s in (0:ℝ)..L, ∫ r in (0:ℝ)..s, f (s,r) := by
    rw [integral_prod _ (hi.indicator hd),intervalIntegral.integral_of_le hL,
      ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    apply (ae_restrict_mem measurableSet_Icc).mono
    intro s h
    have e : (fun r : ℝ => D.indicator f (s,r)) = (Set.Iic s).indicator (fun r => f (s,r)) := by
      funext r; simp [Set.indicator,D]
    have ei : Set.Iic s ∩ Set.Icc (0:ℝ) L = Set.Icc 0 s := by
      ext r; exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h' => ⟨h'.2,h'.1,h'.2.trans h.2⟩⟩
    change (∫ r, D.indicator f (s,r) ∂μ) = ∫ r in (0:ℝ)..s, f (s,r)
    rw [e,integral_indicator measurableSet_Iic]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Iic,ei,integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le h.1]
  have hright : (∫ z, Dᶜ.indicator f z ∂μ.prod μ) =
      ∫ s in (0:ℝ)..L, ∫ r in (0:ℝ)..s, f (s,r) := by
    rw [integral_prod_symm _ (hi.indicator hd.compl),intervalIntegral.integral_of_le hL,
      ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    apply (ae_restrict_mem measurableSet_Icc).mono
    intro s h
    have e : (fun r : ℝ => Dᶜ.indicator f (r,s)) = (Set.Iio s).indicator (fun r => f (s,r)) := by
      funext r; simp [Set.indicator,D,hs r s]
    have ei : Set.Iio s ∩ Set.Icc (0:ℝ) L = Set.Ico 0 s := by
      ext r; exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h' => ⟨h'.2,h'.1,h'.2.le.trans h.2⟩⟩
    change (∫ r, Dᶜ.indicator f (r,s) ∂μ) = ∫ r in (0:ℝ)..s, f (s,r)
    rw [e,integral_indicator measurableSet_Iio]
    unfold μ
    rw [Measure.restrict_restrict measurableSet_Iio,ei,integral_Ico_eq_integral_Ioc,
      intervalIntegral.integral_of_le h.1]
  refine ((measurePreserving_finTwoArrow μ).integral_comp' f).trans ?_
  rw [two_mul, ← congrArg₂ (· + ·) hleft hright,
    ← integral_add (hi.indicator hd) (hi.indicator hd.compl)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    by_cases h : z ∈ D <;> simp [Set.indicator,h]

theorem double_flip (x : Spin n) (i j : Fin n) : flip j (flip i x) = x ↔ j = i := by
  constructor
  · intro h
    by_contra hne
    have he := congrFun h j
    cases h' : x j <;> simp [flip,hne,h'] at he
  · rintro rfl; exact flip_flip _ _

theorem single_jump (V : Spin n → ℝ) (x : Spin n) (i : Fin n) (s : ℝ) :
    loopTerm V 1 s (flip i x) x 1 =
    ∫ r in (0:ℝ)..s, Real.exp ((s-r)*V (flip i x)) * Real.exp (r*V x) := by
  rw [chronological_step V s _ _ 0]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [flip_flip i x]
    simp [loopTerm,iter,seed]
  · intro j _ hj
    simp [loopTerm,iter,seed,(double_flip x i j).not.mpr hj]

theorem continuous_single (V : Spin n → ℝ) (x : Spin n) (i : Fin n) (L : ℝ) :
    Continuous (fun s : ℝ => Real.exp ((L-s)*V x) * loopTerm V 1 s (flip i x) x 1) := by
  unfold loopTerm
  apply Continuous.mul (by fun_prop)
  apply Continuous.mul (by fun_prop)
  exact iter_cont (F:=seed x) (fun _ => continuous_const) _ _

theorem two_match_site (g : Couplings n p) (x : Spin n) {L : ℝ} (hL : 0 ≤ L) :
    boxSum L g x 2 = loopTerm (U g) 1 L x x 2 := by
  rw [boxSum,profiles_two,sum_image singleProfile_inj.injOn,chronological_step _ _ _ _ 1,
    intervalIntegral.integral_finsetSum (fun i _ => (continuous_single _ _ i _).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro i _
  rw [factor_two,reward_two _ _ _ hL]
  let f : ℝ × ℝ → ℝ := fun z => excursion g x i L z.1 z.2
  have hf : Continuous f := by unfold f excursion; fun_prop
  have hs (s r : ℝ) : f (s,r) = f (r,s) := by simp only [f,excursion,abs_sub_comm r s]
  refine (congrArg (fun z : ℝ => z / 2) (square_fold hL f hf hs)).trans ?_
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply intervalIntegral.integral_congr
  intro s hs'
  dsimp only
  rw [single_jump,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le hL] at hs'
  rw [Set.uIcc_of_le hs'.1] at hr
  dsimp only [f,excursion]
  rw [abs_of_nonpos (sub_nonpos.mpr hr.2),← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem two_match (g : Couplings n p) {L : ℝ} (hL : 0 ≤ L) : mismatch L g 2 = 0 := by
  unfold mismatch
  simp_rw [two_match_site _ _ hL]
  exact sub_self _
end Paper3
