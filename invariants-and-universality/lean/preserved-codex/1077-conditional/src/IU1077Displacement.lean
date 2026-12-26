import IU1077Graph

set_option autoImplicit false
open scoped Classical ENNReal
namespace IU1077
noncomputable section
open Function MeasureTheory Measure Set Filter
variable {G D K : Type} [Group G] [Group D] [Group K]
  [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]

/-- The square displacement of the identity sheet is bounded by twice
the probability of disagreement of the two pulled back cocycles. -/
theorem displacement (i : D →* G) (c : Cocycle G K)
    {A B : Set (Shots G)} (ma : MeasurableSet A) (mb : MeasurableSet B) (d : D) :
    ‖(skew i c ma mb).koopman d (start G K) - start G K‖^2 ≤
      2 * (pairs G).real {p | c.c (i d⁻¹) (mix A p) ≠ c.c (i d⁻¹) (mix B p)} := by
  let a := c.c (i d⁻¹) ∘ mix A
  let b := c.c (i d⁻¹) ∘ mix B
  let U := {p | a p ≠ b p}
  let R := graphOver U (fun _ => (1 : K))
  let T := graphOver U (fun p => (a p)⁻¹ * b p)
  have mc : Measurable (c.c (i d⁻¹)) := measurable_to_countable' (c.measurable _)
  have ha : Measurable a := mc.comp (mix_preserves ma).measurable
  have hb : Measurable b := mc.comp (mix_preserves mb).measurable
  have mu : MeasurableSet U := (measurableSet_eq_fun ha hb).compl
  have mr : MeasurableSet R := graph_measurable mu measurable_const
  have mt : MeasurableSet T := graph_measurable mu (ha.inv.mul hb)
  have hr : skewMeasure G K R = pairs G U := graph_measure mu measurable_const
  have ht : skewMeasure G K T = pairs G U := graph_measure mu (ha.inv.mul hb)
  have hn : skewMeasure G K (R ∪ T) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_union_le _ _)
    rw [hr,ht]
    exact ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩
  have hsum : (skewMeasure G K).real (R ∪ T) ≤ 2 * (pairs G).real U := by
    apply (measureReal_union_le _ _).trans
    rw [two_mul,measureReal_def,measureReal_def,hr,ht]
    exact le_rfl
  let W := skew i c ma mb
  let v := start G K
  let w := indicatorConstLp 2 (mr.union mt) hn (1 : ℂ)
  have hw : (⇑w) =ᵐ[skewMeasure G K] (R ∪ T).indicator (fun _ => (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hl : ‖W.op d v - v‖ ≤ ‖w‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (W.op d v) v,W.op_ae d v,hw,start_ae,
      (W.mp d⁻¹).quasiMeasurePreserving.ae start_ae] with q hq hop hw' h1 h2
    change v q = _ at h1
    change v (W.act d⁻¹ q) = if a q.1 * q.2 * (b q.1)⁻¹ = 1 then (1 : ℂ) else 0 at h2
    rw [hq,Pi.sub_apply,hop,hw',h1,h2,mul_inv_eq_one,← eq_inv_mul_iff_mul_eq]
    by_cases hu : a q.1 = b q.1
    · rw [hu,inv_mul_cancel,sub_self,norm_zero]
      exact norm_nonneg _
    by_cases hq1 : q.2 = 1
    · have hmem : q ∈ R ∪ T := Or.inl ⟨hu,hq1⟩
      rw [indicator_of_mem hmem,ite_eq_left hq1]
      split <;> simp
    by_cases hq2 : q.2 = (a q.1)⁻¹ * b q.1
    · have hmem : q ∈ R ∪ T := Or.inr ⟨hu,hq2⟩
      rw [indicator_of_mem hmem,ite_eq_right hq1,ite_eq_left hq2,sub_zero]
    rw [ite_eq_right hq1,ite_eq_right hq2,sub_self,norm_zero]
    exact norm_nonneg _
  exact (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans
    ((ind_norm (mr.union mt) hn).le.trans hsum)

end
end IU1077
