import DDNativeLimitDecode
set_option warningAsError true
open ToralAbC Set Filter MeasureTheory
open scoped Topology
namespace ToralAbC.Nested.DualGauge.Native

theorem physical_rows_grow (T : Trees) (e : Tolerances) (n : ℕ) :
    n+1 ≤ (phaseAt T e n).s.val := by
  rw [actual_size]
  have hE : n ≤ Scale.E n := Scale.E_mono.id_le n
  have hn : n+1 ≤ Scale.size n := by
    unfold Scale.size
    exact (Nat.succ_le_of_lt ((Nat.lt_two_pow_self : n < 2^n))).trans
      (Nat.pow_le_pow_right (by decide) (show n ≤ 4*Scale.E n by omega))
  exact hn.trans (Nat.le_self_pow (by omega) _)

theorem chartCoordinate_diff_le {p : Pos} {X Y : Circle}
    (h : coordinateIndex p X = coordinateIndex p Y) :
    |circleCoordinate X - circleCoordinate Y| ≤ 1/(p.val:ℝ) := by
  have hp : (0:ℝ) < p.val := Nat.cast_pos.mpr p.property
  have hX := (coordinateIndex_iff p X (coordinateIndex p X)).mp rfl
  have hY := (coordinateIndex_iff p Y (coordinateIndex p X)).mp h.symm
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
  constructor
  · apply (le_of_mul_le_mul_right _ hp)
    rw [add_mul, neg_mul, div_mul_cancel₀ _ hp.ne']
    linarith [hX.1,hY.2]
  · apply (le_of_mul_le_mul_right _ hp)
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
    linarith [hX.2,hY.1]

theorem chart_difference_vanishes (T : Trees) (e : Tolerances) (x y : Torus)
    (h : ∀ᶠ n in atTop, actualGridAddress T e n x = actualGridAddress T e n y) :
    Tendsto (fun n => physicalChart T e n x - physicalChart T e n y) atTop (𝓝 0) := by
  let X (n : ℕ) := physicalChart T e n x
  let Y (n : ℕ) := physicalChart T e n y
  let p (n : ℕ) := circleCoordinate (X n).1-circleCoordinate (Y n).1
  let q (n : ℕ) := circleCoordinate (X n).2-circleCoordinate (Y n).2
  have hlim : Tendsto (fun n : ℕ => 1/(n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hp : Tendsto p atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn h₁
    rw [Real.norm_eq_abs]
    exact (chartCoordinate_diff_le (congrArg Prod.fst hn)).trans
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
        (by exact_mod_cast (angle_q_strictMono T e).id_le n))
  have hq : Tendsto q atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n hn h₁
    rw [Real.norm_eq_abs]
    exact (chartCoordinate_diff_le (congrArg Prod.snd hn)).trans
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
        (by exact_mod_cast (Nat.le_succ n).trans (physical_rows_grow T e n)))
  have ht : Tendsto (fun n => πT ⟨p n,q n⟩) atTop (𝓝 (πT 0)) :=
    (torusProjection_uniformContinuous.continuous.tendsto (0 : V)).comp (hp.prodMk_nhds hq)
  have he (n : ℕ) : πT ⟨p n,q n⟩ = X n - Y n := by
    apply Prod.ext <;> simp [πT,p,q,circleCoordinate,AddCircle.coe_equivIoc]
  have hz : πT (0 : V) = 0 := by
    apply Prod.ext <;> simp [πT]
  rw [hz] at ht
  exact ht.congr he

#print axioms chart_difference_vanishes
end ToralAbC.Nested.DualGauge.Native
