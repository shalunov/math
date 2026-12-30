import FirstJump.Estimates.Separation

/-! Recover the iterated conditional expectation in the statement, including
the zero value on a blank cell. Here R = (r,t) and u is integrated last. -/
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
noncomputable section
namespace FirstJump.Estimates

def Selector.cell (q : Selector) (r : Tape) : Set Tape :=
  {u | q.read r = some (bits q.k u)}

theorem Selector.cell_meas (q : Selector) (r : Tape) : MeasurableSet (q.cell r) :=
  q.event_measurable.preimage (measurable_const.prodMk measurable_id)

def Selector.A (q : Selector) (g : Pair → ℝ) (r m : Tape) : ℝ :=
  2^q.k * ∫ u in q.cell r, g (m,u) ∂μ

theorem Selector.blank {q : Selector} {r : Tape} (h : q.read r = none)
    (g : Pair → ℝ) (m : Tape) : q.A g r m = 0 := by
  simp [A,cell,h]

theorem Selector.chosen {q : Selector} {r : Tape} {a : Fin q.k → Bool}
    (h : q.read r = some a) (g : Pair → ℝ) (m : Tape) :
    q.A g r m = 2^q.k * ∫ u in {u | bits q.k u = a}, g (m,u) ∂μ := by
  simp [A,cell,h,eq_comm]

def conditional (q : Selector) (P : Set Pair) (f : Tape → Tape) (v : Pair → Tape)
    (H : Field) : ℝ :=
  (ν.real P)⁻¹ * ∫ R in P, q.A (H (v R)) R.1 (f R.1) ∂ν

def exchange : Ω ≃ᵐ Ω :=
  MeasurableEquiv.prodAssoc.trans (((MeasurableEquiv.refl Tape).prodCongr
    MeasurableEquiv.prodComm).trans MeasurableEquiv.prodAssoc.symm)

theorem exchange_preserves : MeasurePreserving exchange (ν.prod μ) (ν.prod μ) := by
  have a := measurePreserving_prodAssoc μ μ μ
  have b : MeasurePreserving Prod.swap ν ν := ⟨measurable_swap,Measure.prod_swap⟩
  exact (MeasurePreserving.symm _ a).comp (((MeasurePreserving.id μ).prod b).comp a)

variable {q : Selector} {P : Set Pair} {H B : Field}
    {v : Pair → Tape} {f : Tape → Tape}

/-- Interchange t and u after undoing the selector restriction.
This equality is valid for arbitrary integrable versions. -/
theorem mean_eq_conditional (hp : MeasurableSet P)
    (hi : Integrable (term P f v H) (q.law.prod μ)) :
    mean q P f v H = conditional q P f v H := by
  let D := q.event ×ˢ (univ : Set Tape)
  have hd : MeasurableSet D := q.event_measurable.prod MeasurableSet.univ
  let G := D.indicator (term P f v H)
  have hi' : Integrable G (ν.prod μ) := by
    rw [q.law_eq, Measure.prod_smul_left, Measure.restrict_prod_eq_prod_univ,
      integrable_smul_measure (by positivity) (by finiteness)] at hi
    exact (integrable_indicator_iff hd).mpr hi
  have eq : raw q P f v H = 2^q.k *
      ∫ R, ∫ u, G (exchange (R,u)) ∂μ ∂ν := by
    rw [raw, q.law_eq, Measure.prod_smul_left, Measure.restrict_prod_eq_prod_univ,
      integral_smul_measure, ← integral_indicator hd, ← exchange_preserves.integral_comp' G,
      integral_prod (fun o => G (exchange o)) (exchange_preserves.integrable_comp_of_integrable hi')]
    simp
  rw [mean, eq, conditional, ← integral_const_mul, ← integral_indicator hp]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro R
  by_cases h : R ∈ P
  · rw [indicator_of_mem h, Selector.A, ← integral_indicator (q.cell_meas _)]
    refine congrArg ((2 : ℝ)^q.k * ·) ?_
    apply integral_congr_ae
    apply Eventually.of_forall
    intro u
    change D.indicator (term P f v H) ((R.1,u),R.2) = _
    by_cases hu : (R.1,u) ∈ q.event
    · rw [indicator_of_mem (show ((R.1,u),R.2) ∈ D from ⟨hu,mem_univ _⟩),
        indicator_of_mem (show u ∈ q.cell R.1 from hu)]
      exact indicator_of_mem (s := sample ⁻¹' P) (by exact h) _
    · rw [indicator_of_notMem (show ((R.1,u),R.2) ∉ D from fun e => hu e.1),
        indicator_of_notMem (show u ∉ q.cell R.1 from hu)]
  · rw [indicator_of_notMem h]
    have hz (u : Tape) : G (exchange (R,u)) = 0 := by
      change D.indicator (term P f v H) ((R.1,u),R.2) = 0
      by_cases hd' : ((R.1,u),R.2) ∈ D
      · rw [indicator_of_mem hd']
        exact indicator_of_notMem (s := sample ⁻¹' P) (by exact h) _
      · exact indicator_of_notMem hd' _
    simp [hz]

variable {s : Schedule} {T : Tape → Tape → Tape} {I : Set Tape} {c : ℝ≥0∞}

theorem finiteMean_eq (h : Row s H) (ht : Marginal T I c) (hp : IsClopen P)
    (q : Selector) (d : ℕ) (x w : Tape) (hw : w ∈ I) :
    finiteMean s T P H q d x w = conditional q P (fun r => T r w) (s.v d x) H :=
  mean_eq_conditional hp.isClosed.measurableSet ((s.stage d).integrable
    hp.isClosed.measurableSet (ht.cost q) (ht.meas w hw)
    (ht.selected q ⟨w,hw⟩) h.integrable x)

theorem conditional_lower (h : Row s H) (ht : Marginal T I c) (hp : IsClopen P)
    (hB : LowerSemicontinuous (Function.uncurry B)) (h01 : ∀ a y, B a y ∈ Icc (0 : ℝ) 1)
    (hmaj : ∀ a, B a ≤ᵐ[ν] H a) (q : Selector) (x w : Tape) (hw : w ∈ I) :
    conditional q P (fun r => T r w) (s.actual x) B ≤ S s T P H q x w := by
  have hm : Measurable (s.actual x) := s.cont.measurable.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (term P (fun r => T r w) (s.actual x) B) (q.law.prod μ) := by
    apply Integrable.indicator _ (hp.isClosed.measurableSet.preimage sample_measurable)
    refine (integrable_const (1 : ℝ)).mono'
      (hB.measurable.comp ((hm.comp sample_measurable).prodMk
        (out_measurable (ht.meas w hw)))).aestronglyMeasurable ?_
    refine Eventually.of_forall fun o => ?_
    have b := h01 (s.actual x (sample o)) (out (fun r => T r w) o)
    exact (Real.norm_of_nonneg b.1).le.trans b.2
  rw [← mean_eq_conditional hp.isClosed.measurableSet hi]
  exact h.lower ht hp hB h01 hmaj q x w hw

/-- The iterated average is integrable for any selector, before matching. -/
theorem Selector.integrable_A {w : Tape} (ht : Marginal T I c) (hw : w ∈ I)
    (q : Selector) {g : Pair → ℝ} (hg : Integrable g ν) :
    Integrable (fun r => q.A g r (T r w)) μ := by
  let F (p : Pair) := g (T p.1 w,p.2)
  have hi : Integrable F q.law :=
    ((hg.smul_measure (ht.cost q)).mono_measure (ht.selected q ⟨w,hw⟩)).comp_measurable
      (lift_measurable (ht.meas _ hw))
  rw [q.law_eq,integrable_smul_measure (by positivity) (by finiteness)] at hi
  have hi' : Integrable (q.event.indicator F) ν := (integrable_indicator_iff q.event_measurable).mpr hi
  refine (hi'.integral_prod_left.const_mul ((2:ℝ)^q.k)).congr ?_
  filter_upwards with r
  rw [A,← integral_indicator (q.cell_meas r)]
  refine congrArg ((2:ℝ)^q.k * ·) (integral_congr_ae ?_)
  filter_upwards with u
  by_cases hu : (r,u) ∈ q.event
  · rw [indicator_of_mem hu,indicator_of_mem (show u ∈ q.cell r from hu)]
  · rw [indicator_of_notMem hu,indicator_of_notMem (show u ∉ q.cell r from hu)]

/-- The joint-density calculation in the nested form of equation (average). -/
theorem Selector.integral_abs_A {w z : Tape} {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hw : Measurable fun r => T r w) (hz : Measurable fun r => T r z)
    (hm : q.Matches T z) (hj : μ.map (fun r => (T r w, T r z)) ≤ K • ν)
    {g : Pair → ℝ} (hg : Integrable g ν) :
    (∫ r, |q.A g r (T r w)| ∂μ) ≤ K.toReal * ∫ y, |g y| ∂ν := by
  let F (p : Pair) := |g (T p.1 w,p.2)|
  have hi : Integrable F q.law :=
    ((hg.abs.smul_measure hK).mono_measure
      (q.joint prefix_mass hw hz hm hj)).comp_measurable (lift_measurable hw)
  have h' : Integrable (q.event.indicator F) ν := by
    rw [q.law_eq,integrable_smul_measure (by positivity) (by finiteness)] at hi
    exact (integrable_indicator_iff q.event_measurable).mpr hi
  refine le_trans (b := ∫ p, F p ∂q.law) ?_ (q.average prefix_mass hK hw hz hm hj hg)
  rw [q.law_eq, integral_smul_measure, ← integral_indicator q.event_measurable,
    integral_prod _ h', smul_eq_mul, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    (h'.integral_prod_left.const_mul _) (Eventually.of_forall fun r => ?_)
  have eq : (fun u => q.event.indicator F (r,u)) =
      (q.cell r).indicator (fun u => |g (T r w,u)|) := by
    funext u
    by_cases hu : (r,u) ∈ q.event
    · rw [indicator_of_mem hu, indicator_of_mem (show u ∈ q.cell r from hu)]
    · rw [indicator_of_notMem hu, indicator_of_notMem (show u ∉ q.cell r from hu)]
  change |q.A g r (T r w)| ≤ ((2:ℝ≥0∞)^q.k).toReal * ∫ u, q.event.indicator F (r,u) ∂μ
  rw [eq, integral_indicator (q.cell_meas _), ENNReal.toReal_pow, ENNReal.toReal_ofNat, A,
    abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2^q.k by positivity)]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)

end FirstJump.Estimates
