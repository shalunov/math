module

public import ScheduleBonusTietze
import Mathlib.Tactic.Linarith

/-! A uniform finite defect certificate for an empty compact schedule. -/

public section

open scoped BigOperators Classical
open Set MeasureTheory
open InvariantsUniversality.Transport.Quotas

namespace InvariantsUniversality.Transport.MomentSchedule

variable {S J : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]

/-- On the compact law body, infeasibility is equivalent to a uniform,
strictly positive certificate with finitely many nonnegative real prices. -/
theorem compact_deficits_infeasible_iff_uniform_positive_price
    (d : J → S → ℝ) (hd : ∀ j, UpperSemicontinuous (fun x => -d j x))
    (hmix : JointQuotaMix (fun j x => -d j x)) :
    (¬∃ x : S, ∀ j, d j x ≤ 0) ↔
      ∃ (θ : J →₀ ℝ) (δ : ℝ), (∀ j, 0 ≤ θ j) ∧ 0 < δ ∧
        ∀ x, δ ≤ momentPrice θ (fun j => d j x) := by
  constructor
  · intro h
    let G : J → S → ℝ := fun j x => -d j x
    have hG : ¬∃ x : S, ∀ j, (0 : ℝ) ≤ G j x := by
      rintro ⟨x,hx⟩
      exact h ⟨x,fun j => neg_nonneg.mp (hx j)⟩
    obtain ⟨r,hr⟩ := not_forall.mp
      (mt (compact_quotas_iff_rational_tests G (fun _ => 0) hd hmix).2 hG)
    have hrpos : ∀ j, 0 ≤ r j := by
      by_contra hn
      exact hr fun hh => (hn hh).elim
    have hrstrict (x : S) : quotaWeight r (fun j => G j x) < 0 := by
      by_contra! hx
      exact hr (fun _ => ⟨x,by simpa [quotaWeight] using hx⟩)
    obtain ⟨x,hx,hmax⟩ := quotaSupport_attained _ (quotaWeight_usc G hd r hrpos)
    let θ : J →₀ ℝ := r.mapRange (fun q : ℚ => (q : ℝ)) Rat.cast_zero
    have hθ (j : J) : 0 ≤ θ j := Rat.cast_nonneg.mpr (hrpos j)
    have hcast (s : J → ℝ) : momentPrice θ s = quotaWeight r s := by
      simp only [θ, momentPrice, quotaWeight]
      rw [Finsupp.sum_mapRange_index (h := fun j a => a * s j) (fun _ => zero_mul _)]
      simp only [Rat.smul_def]
    have hneg (y : S) : quotaWeight r (fun j => G j y) =
        -momentPrice θ (fun j => d j y) := by
      rw [hcast]
      simp only [quotaWeight, G, Finsupp.sum, Rat.smul_def, mul_neg, Finset.sum_neg_distrib]
    refine ⟨θ,-quotaWeight r (fun j => G j x),hθ,neg_pos.mpr (hrstrict x),fun y => ?_⟩
    have hb := hmax y
    rw [← hx, hneg y] at hb
    linarith
  · rintro ⟨θ,δ,hθ,hδ,hgap⟩ ⟨x,hx⟩
    exact (not_le_of_gt hδ) ((hgap x).trans (momentPrice_nonpos_of_deficits hθ hx))

variable {X Y I : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- An empty schedule of closed-event mass quotas for two fixed probability
marginals has a uniform positive finite price certificate on all couplings.
This does not require convergence of the thresholds nor Borel payoff data. -/
theorem empty_compact_schedule_iff_uniform_positive_price
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (D : Option I → ℕ → Set (X × Y)) (α : ℕ → ℝ) (hD : ∀ i n, IsClosed (D i n)) :
    (¬ Nonempty (ScheduleLaw μ ν D α)) ↔
      ∃ (θ : (Option I × ℕ) →₀ ℝ) (δ : ℝ), (∀ j, 0 ≤ θ j) ∧ 0 < δ ∧
        ∀ p : CompactQuotaLaw μ ν,
          δ ≤ momentPrice θ (fun j => physicalScheduleDeficit D α j p.val) := by
  let d : Option I × ℕ → CompactQuotaLaw μ ν → ℝ :=
    fun j p => physicalScheduleDeficit D α j p.val
  have hd (j : Option I × ℕ) : UpperSemicontinuous (fun p => -d j p) := by
    change UpperSemicontinuous (fun p : CompactQuotaLaw μ ν =>
      -(α j.2 - p.measure.real (D j.1 j.2)))
    have hh : UpperSemicontinuous (fun p : CompactQuotaLaw μ ν =>
        p.measure.real (D j.1 j.2) + (-α j.2)) :=
      ((probability_measureReal_closed_usc (D j.1 j.2) (hD j.1 j.2)).comp
        continuous_subtype_val).add continuous_const.upperSemicontinuous
    have heq (p : CompactQuotaLaw μ ν) :
        -(α j.2 - p.measure.real (D j.1 j.2)) = p.measure.real (D j.1 j.2) + (-α j.2) := by
      linarith
    simpa only [heq] using hh
  have hmix : JointQuotaMix (fun j p => -d j p) := by
    intro p q a b ha hb hab
    obtain ⟨m,hm⟩ := compactQuotaLaw_exists_convex_mix p q a b ha hb hab
    refine ⟨m,fun j => ?_⟩
    change a * (-(α j.2 - p.measure.real (D j.1 j.2))) +
      b * (-(α j.2 - q.measure.real (D j.1 j.2))) ≤ -(α j.2 - m.measure.real (D j.1 j.2))
    rw [hm]
    have hconst : a * α j.2 + b * α j.2 = α j.2 := by rw [← add_mul,hab,one_mul]
    linarith
  have hQ : (∃ p : CompactQuotaLaw μ ν, ∀ j, d j p ≤ 0) ↔ Nonempty (ScheduleLaw μ ν D α) := by
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨⟨p,fun i n => sub_nonpos.mp (hp (i,n))⟩⟩
    · rintro ⟨p⟩
      exact ⟨p.val,fun j => sub_nonpos.mpr (p.property j.1 j.2)⟩
  exact (not_congr hQ).symm.trans (compact_deficits_infeasible_iff_uniform_positive_price d hd hmix)

end InvariantsUniversality.Transport.MomentSchedule

