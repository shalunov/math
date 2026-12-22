module

public import QuotaRationalHall

/-! Exact simultaneous transport quotas evaluated with one Hall chain per finite test. -/

public section

open scoped BigOperators Classical
open Set MeasureTheory
open InvariantsUniversality.Transport.FiniteObservable

namespace InvariantsUniversality.Transport.Quotas

variable {X Y J : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- A Hall-evaluated support value, using the single weighted chain at
a common integer denominator of the finite rational test. -/
@[expose] def IsQuotaHallSupport (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    {W : ℕ} (K : Fin W → Set (X × Y)) (H : J → Set (X × Y)) (r : J →₀ ℚ) (v : ℝ) : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∃ a : (Fin W ⊕ ↥r.support) → ℕ,
    (∀ i, a (Sum.inl i) = D) ∧
    (∀ j, (a (Sum.inr j) : ℝ) = (D : ℝ) * (r j : ℝ)) ∧
    IsGLB (quotaHallCosts μ ν K H r a) ((D : ℝ) * v)

theorem isQuotaHallSupport_iff (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (W : ℕ) (K : Fin W → Set (X × Y)) (H : J → Set (X × Y))
    (hK : ∀ i, IsClosed (K i)) (hH : ∀ j, IsClosed (H j))
    (r : J →₀ ℚ) (hr : ∀ j, 0 ≤ r j) (v : ℝ) :
    IsQuotaHallSupport μ ν K H r v ↔ v = quotaSupport
      (fun p : CompactQuotaLaw μ ν => (∑ i, p.measure.real (K i)) +
        quotaWeight r (fun j => p.measure.real (H j))) := by
  constructor
  · rintro ⟨D,hD,a,hLa,hRa,hv⟩
    have heq := hv.unique (compact_rational_quota_support_hall_of_numerators
      μ ν W K H hK hH r hr D hD a hLa hRa)
    exact mul_left_cancel₀ (Nat.cast_pos.mpr hD).ne' heq
  · rintro rfl
    exact compact_rational_quota_support_has_hall_evaluation μ ν W K H hK hH r hr

/-- Edition VII Chapter 13's compact simultaneous transport quota formula,
with the actual Hall chain on the right of every finite rational test.
The left supremum is attained. The outer multiplier infimum is not
claimed to be attained. -/
theorem compact_coupling_quota_max_eq_hall_inf (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) (H : J → Set (X × Y)) (hH : ∀ j, IsClosed (H j)) (b : J → ℝ)
    (W : ℕ) (K : Fin W → Set (X × Y)) (hK : ∀ j, IsClosed (K j))
    (hf : ∃ p : CompactQuotaLaw μ ν, ∀ j, b j ≤ p.measure.real (H j)) :
    ∃ p : CompactQuotaLaw μ ν, (∀ j, b j ≤ p.measure.real (H j)) ∧
      (∀ q : CompactQuotaLaw μ ν, (∀ j, b j ≤ q.measure.real (H j)) →
        (∑ i, q.measure.real (K i)) ≤ ∑ i, p.measure.real (K i)) ∧
      IsGLB {v : ℝ | ∃ (r : J →₀ ℚ) (s : ℝ), (∀ j, 0 ≤ r j) ∧
        IsQuotaHallSupport μ ν K H r s ∧ s - quotaWeight r b = v}
        (∑ i, p.measure.real (K i)) := by
  obtain ⟨p,hp,hmax,hInf⟩ := compact_coupling_quota_max_eq_rational_inf μ ν H hH b W K hK hf
  refine ⟨p,hp,hmax,?_⟩
  have heq : {v : ℝ | ∃ (r : J →₀ ℚ) (s : ℝ), (∀ j, 0 ≤ r j) ∧
        IsQuotaHallSupport μ ν K H r s ∧ s - quotaWeight r b = v} =
      {v : ℝ | ∃ r : J →₀ ℚ, (∀ j, 0 ≤ r j) ∧
        quotaSupport (fun q : CompactQuotaLaw μ ν => (∑ i, q.measure.real (K i)) +
          quotaWeight r (fun j => q.measure.real (H j))) - quotaWeight r b = v} := by
    ext v
    constructor
    · rintro ⟨r,s,hr,hs,rfl⟩
      exact ⟨r,hr,congrArg (fun x => x - quotaWeight r b)
        ((isQuotaHallSupport_iff μ ν W K H hK hH r hr s).mp hs).symm⟩
    · rintro ⟨r,hr,hv⟩
      exact ⟨r,_,hr,(isQuotaHallSupport_iff μ ν W K H hK hH r hr _).mpr rfl,hv⟩
  rw [heq]
  exact hInf

/-- The exact ordinary weighted integral language of the printed quota
formula, with compact superlevels of the original bounded integer score. -/
theorem compact_coupling_quota_integral_max_eq_hall_inf (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) (H : J → Set (X × Y)) (hH : ∀ j, IsClosed (H j)) (b : J → ℝ)
    (W : ℕ) (w : X × Y → ℕ) (hw : ∀ z, w z ≤ W)
    (hK : ∀ i : Fin W, IsClosed {z | (i : ℕ) < w z})
    (hf : ∃ p : CompactQuotaLaw μ ν, ∀ j, b j ≤ p.measure.real (H j)) :
    ∃ p : CompactQuotaLaw μ ν, (∀ j, b j ≤ p.measure.real (H j)) ∧
      (∀ q : CompactQuotaLaw μ ν, (∀ j, b j ≤ q.measure.real (H j)) →
        (∫ z, (w z : ℝ) ∂q.measure) ≤ ∫ z, (w z : ℝ) ∂p.measure) ∧
      IsGLB {v : ℝ | ∃ (r : J →₀ ℚ) (s : ℝ), (∀ j, 0 ≤ r j) ∧
        IsQuotaHallSupport μ ν (fun i : Fin W => {z | (i : ℕ) < w z}) H r s ∧
        s - quotaWeight r b = v} (∫ z, (w z : ℝ) ∂p.measure) := by
  let K : Fin W → Set (X × Y) := fun i => {z | (i : ℕ) < w z}
  obtain ⟨p,hp,hm,hi⟩ := compact_coupling_quota_max_eq_hall_inf μ ν H hH b W K hK hf
  have heq (q : CompactQuotaLaw μ ν) :
      (∫ z, (w z : ℝ) ∂q.measure) = ∑ i, q.measure.real (K i) :=
    (finite_nat_layer_integral q.measure w K hw (fun i => (hK i).measurableSet)
      (fun _ _ => Iff.rfl)).2
  refine ⟨p,hp,fun q hq => ?_,?_⟩
  · rw [heq,heq]
    exact hm q hq
  · rw [heq]
    exact hi

omit [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y] [Nonempty X] [Nonempty Y]
    [BorelSpace X] [BorelSpace Y] in
/-- Every countably additive exact-marginal law occurs in the compact body. -/
theorem compactQuotaLaw_reifies_exact_marginals (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (γ : Measure (X × Y)) (hx : γ.map Prod.fst = (μ : Measure X))
    (hy : γ.map Prod.snd = (ν : Measure Y)) :
    ∃ p : CompactQuotaLaw μ ν, p.measure = γ := by
  have : IsProbabilityMeasure (γ.map Prod.fst) := hx ▸ inferInstance
  have hp : IsProbabilityMeasure γ := Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
  exact ⟨⟨⟨γ,hp⟩,Subtype.ext hx,Subtype.ext hy⟩,rfl⟩

end InvariantsUniversality.Transport.Quotas

