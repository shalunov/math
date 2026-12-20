module
public import SKRWord

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {Γ β a b t s u v y q : ℝ} {X D : Kern}
variable {hb : 0 < β} {w : GridSpace β}
variable {P T : Type} [MeasurableSpace P] [MeasurableSpace T]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}

theorem cut_integral (ha : a ∈ Set.Icc (0:ℝ) 1) {F : ℝ → ℝ} (h : Tame F) :
    (∫ t, F (cutAt 1 a t) ∂clock) = ∫ t, F t ∂clock := by
  have b (G : ℝ → ℝ) (g : Tame G) (x y : ℝ) (i : x ≤ y) :
      IntervalIntegrable G volume x y := by
    obtain ⟨m,C,d⟩ := g
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le i).mpr
    exact Integrable.of_bound m.aestronglyMeasurable C (Eventually.of_forall fun t =>
      (Real.norm_eq_abs _).trans_le (d t))
  have k := pair_tame h (cut_meas a)
  have l : (∫ t in (0:ℝ)..a, F (cutAt 1 a t)) = ∫ t in (0:ℝ)..a, F (t+(1-a)) := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le ha.1]
    filter_upwards with t ht
    rw [cutAt,if_pos ht.2]
  have r : (∫ t in a..(1:ℝ), F (cutAt 1 a t)) = ∫ t in a..(1:ℝ), F (t+ -a) := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le ha.2]
    filter_upwards with t ht
    rw [cutAt,if_neg ht.1.not_ge]
  rw [clock,← intervalIntegral.integral_of_le zero_le_one,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (b _ k _ _ ha.1) (b _ k _ _ ha.2),
    l,r, intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right,
    zero_add,show a+(1-a)=1 by ring,add_neg_cancel,← sub_eq_add_neg,add_comm,
    intervalIntegral.integral_add_adjacent_intervals (b _ h _ _ (sub_nonneg.mpr ha.2))
      (b _ h _ _ (sub_le_self _ ha.1))]

theorem cut_preserves (ha : a ∈ Set.Icc (0:ℝ) 1) :
    MeasurePreserving (cutAt 1 a) clock clock := by
  refine ⟨cut_meas _,Measure.ext fun S hS => ?_⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [← measureReal_def,← measureReal_def,← integral_indicator_one hS,
    ← integral_indicator_one hS,integral_map (f:=S.indicator (1 : ℝ → ℝ)) (cut_meas a).aemeasurable
      ((measurable_const.indicator hS).aestronglyMeasurable)]
  refine cut_integral ha ⟨measurable_const.indicator hS,1,fun r => ?_⟩
  by_cases v : r ∈ S <;> simp [v]

theorem two_cut_integral (ha : a ∈ Set.Icc (0:ℝ) 1) {F : ℝ × ℝ → ℝ} (h : Tame F) :
    (∫ t, F (Prod.map (cutAt 1 a) (cutAt 1 a) t) ∂clock2) = ∫ t, F t ∂clock2 := by
  have k := (cut_preserves ha).prod (cut_preserves ha)
  rw [← integral_map k.measurable.aemeasurable h.1.aestronglyMeasurable,k.map_eq]

theorem mem_unit_clock : ∀ᵐ x ∂clock, x ∈ Set.Icc (0:ℝ) 1 :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ e => Ioc_subset_Icc_self e

theorem tame_power (h : Tame f) (n : ℕ) : Tame (fun p => f p ^ n) := by
  induction n with
  | zero => simp only [pow_zero];exact tame_const _
  | succ n ih => simp only [pow_succ];exact tame_mul ih h

theorem weighted_swap {ν : Measure T} [IsProbabilityMeasure ν] {G : P × T → ℝ}
    (h : Tame f) (k : Tame G) :
    (∫ p, f p * (∫ t, G (p,t) ∂ν) ∂μ) =
      ∫ t, ∫ p, f p * G (p,t) ∂μ ∂ν := by
  simp_rw [← integral_const_mul]
  exact integral_integral_swap (tame_int (tame_mul (pair_tame h measurable_fst) k))

-- REPORTS
end SK
end
end
#check SK.cut_integral
#print axioms SK.cut_integral
#check SK.cut_preserves
#print axioms SK.cut_preserves
#check SK.two_cut_integral
#print axioms SK.two_cut_integral
#check SK.mem_unit_clock
#print axioms SK.mem_unit_clock
#check SK.tame_power
#print axioms SK.tame_power
#check SK.weighted_swap
#print axioms SK.weighted_swap
