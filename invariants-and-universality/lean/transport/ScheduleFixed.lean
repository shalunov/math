module

public import ScheduleSigned
public import ScheduleTietze

/-! The genuine fixed-schedule compact price stage of the modified moment dual. -/

public section

open scoped ENNReal BigOperators Classical Topology
open Set Filter MeasureTheory
open InvariantsUniversality.Transport.Quotas

namespace InvariantsUniversality.Transport.MomentSchedule

variable {X Y I : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- The laws satisfying *all* the compact-schedule quotas. The payoff set
includes its objective as the extra none index. -/
abbrev ScheduleLaw (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (D : Option I → ℕ → Set (X × Y)) (α : ℕ → ℝ) :=
  {p : CompactQuotaLaw μ ν // ∀ i n, α n ≤ p.measure.real (D i n)}

omit [CompactSpace X] in
theorem isClosed_scheduleLaw_set (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (D : Option I → ℕ → Set (X × Y)) (α : ℕ → ℝ) (hD : ∀ i n, IsClosed (D i n)) :
    IsClosed {p : CompactQuotaLaw μ ν | ∀ i n, α n ≤ p.measure.real (D i n)} := by
  let f : Option I × ℕ → CompactQuotaLaw μ ν → ℝ := fun j p => p.measure.real (D j.1 j.2)
  have hf (j : Option I × ℕ) : UpperSemicontinuous (f j) :=
    (probability_measureReal_closed_usc (D j.1 j.2) (hD j.1 j.2)).comp continuous_subtype_val
  have H := quotaFeasibleSet_closed f (fun j => α j.2) hf
  convert H using 1
  ext p
  refine ⟨fun hp j => hp j.1 j.2, fun hp i n => hp (i,n)⟩

/-- Each actual scheduled bounded Borel payoff has continuous expectation
on the entire scheduled law body, not merely on its feasible moments. -/
theorem continuous_schedule_expectation (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (D : Option I → ℕ → Set (X × Y)) (α : ℕ → ℝ) (hα : Tendsto α atTop (𝓝 1))
    (u : Option I → X × Y → ℝ) (hu : ∀ i, Measurable (u i))
    (M : Option I → ℝ) (hM : ∀ i, 0 ≤ M i) (hb : ∀ i z, |u i z| ≤ M i)
    (hD : ∀ i n, IsClosed (D i n)) (hc : ∀ i n, ContinuousOn (u i) (D i n))
    (i : Option I) :
    Continuous (fun p : ScheduleLaw μ ν D α => ∫ z, u i z ∂p.val.measure) := by
  let e : ScheduleLaw μ ν D α → ProbabilityMeasure (X × Y) := fun p => p.val.val
  have h := continuousOn_integral_of_compact_schedule (u i) (hu i) (M i) (hM i) (hb i)
    (D i) (hD i) (hc i) α hα
  have he : Continuous e := continuous_subtype_val.comp continuous_subtype_val
  have hmap : MapsTo e univ {p : ProbabilityMeasure (X × Y) |
      ∀ n, α n ≤ (p : Measure (X × Y)).real (D i n)} := fun p _ n => p.property i n
  exact continuousOn_univ.mp (h.comp he.continuousOn hmap)

omit [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y] [BorelSpace X] [BorelSpace Y] in
/-- The actual convex combination supplied by the compact-law theorem
preserves the integral of every bounded Borel payoff, simultaneously. -/
theorem scheduled_convex_mix_integrals (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (D : Option I → ℕ → Set (X × Y)) (α : ℕ → ℝ)
    (u : Option I → X × Y → ℝ) (hu : ∀ i, Measurable (u i))
    (M : Option I → ℝ) (hb : ∀ i z, |u i z| ≤ M i)
    (p q : ScheduleLaw μ ν D α) (a b : ℝ) (ha : 0 ≤ a) (hb' : 0 ≤ b) (hab : a+b=1) :
    ∃ m : ScheduleLaw μ ν D α, ∀ i,
      (∫ z, u i z ∂m.val.measure) =
        a * (∫ z, u i z ∂p.val.measure) + b * (∫ z, u i z ∂q.val.measure) := by
  obtain ⟨r,hr⟩ := compactQuotaLaw_exists_convex_mix p.val q.val a b ha hb' hab
  have hrs (i : Option I) (n : ℕ) : α n ≤ r.measure.real (D i n) := by
    rw [hr]
    have H := add_le_add (mul_le_mul_of_nonneg_left (p.property i n) ha)
      (mul_le_mul_of_nonneg_left (q.property i n) hb')
    rwa [← add_mul, hab, one_mul] at H
  refine ⟨⟨r,hrs⟩,fun i => ?_⟩
  have hη : r.measure = ENNReal.ofReal a • p.val.measure + ENNReal.ofReal b • q.val.measure := by
    ext E hE
    have H := hr E
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ?_).mp
    · change r.measure.real E = _
      rw [H]
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb']
      rfl
    · simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _),
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
  have hp : Integrable (u i) p.val.measure := Integrable.of_bound (hu i).aestronglyMeasurable
    (M i) (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb i z)
  have hq : Integrable (u i) q.val.measure := Integrable.of_bound (hu i).aestronglyMeasurable
    (M i) (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb i z)
  change (∫ z, u i z ∂r.measure) = _
  rw [hη, integral_add_measure (hp.smul_measure ENNReal.ofReal_ne_top)
    (hq.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb', smul_eq_mul, smul_eq_mul]

/-- Edition VII 13.4.1, fixed feasible schedule compact stage: the actual
bounded Borel constrained integral attains its minimum on that schedule,
and is the supremum of the ordinary signed real finite moment-price terms
minimized over the scheduled body. Schedule prices removing the body's
constraints and outer Lusin coverage are further stages. -/
theorem fixed_compact_schedule_borel_moment_min_eq_signed_dual
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (D : Option I → ℕ → Set (X × Y)) (α : ℕ → ℝ) (hα : Tendsto α atTop (𝓝 1))
    (u : Option I → X × Y → ℝ) (hu : ∀ i, Measurable (u i))
    (M : Option I → ℝ) (hM : ∀ i, 0 ≤ M i) (hb : ∀ i z, |u i z| ≤ M i)
    (hD : ∀ i n, IsClosed (D i n)) (hc : ∀ i n, ContinuousOn (u i) (D i n))
    (c : I → ℝ)
    (hf : ∃ p : ScheduleLaw μ ν D α, ∀ i, (∫ z, u (some i) z ∂p.val.measure) = c i) :
    ∃ p : ScheduleLaw μ ν D α, (∀ i, (∫ z, u (some i) z ∂p.val.measure) = c i) ∧
      (∀ q : ScheduleLaw μ ν D α, (∀ i, (∫ z, u (some i) z ∂q.val.measure) = c i) →
        (∫ z, u none z ∂p.val.measure) ≤ ∫ z, u none z ∂q.val.measure) ∧
      IsLUB {v : ℝ | ∃ m : I →₀ ℝ, sInf (range fun q : ScheduleLaw μ ν D α =>
        (∫ z, u none z ∂q.val.measure) +
          momentPrice m (fun i => ∫ z, u (some i) z ∂q.val.measure) - momentPrice m c) = v}
        (∫ z, u none z ∂p.val.measure) := by
  let _ : Nonempty (ScheduleLaw μ ν D α) := hf.elim fun p _ => ⟨p⟩
  let _ : CompactSpace (ScheduleLaw μ ν D α) :=
    isCompact_iff_compactSpace.mp (isClosed_scheduleLaw_set μ ν D α hD).isCompact
  let g : I → ScheduleLaw μ ν D α → ℝ := fun i p => ∫ z, u (some i) z ∂p.val.measure
  let w : ScheduleLaw μ ν D α → ℝ := fun p => ∫ z, u none z ∂p.val.measure
  have hC := continuous_schedule_expectation μ ν D α hα u hu M hM hb hD hc
  have hm : JointMomentMix w g := by
    intro p q a b ha hb' hab
    obtain ⟨r,hr⟩ := scheduled_convex_mix_integrals μ ν D α u hu M hb p q a b ha hb' hab
    exact ⟨r,(hr none).le,fun i => hr (some i)⟩
  exact compact_moment_min_eq_real_signed_dual g c w (fun i => hC (some i)) (hC none) hm hf

end InvariantsUniversality.Transport.MomentSchedule

