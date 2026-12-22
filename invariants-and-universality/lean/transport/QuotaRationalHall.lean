module

public import QuotaHallOracle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Rational denominator clearing and the exact Hall-chain oracle for every dual test. -/

public section

open scoped BigOperators Classical
open Set MeasureTheory
open InvariantsUniversality.Transport.FiniteObservable

namespace InvariantsUniversality.Transport.Quotas

variable {S J : Type*}

/-- One common positive integer denominator for every active rational quota
weight. No rational weight is approximated in this reduction. -/
theorem exists_quota_integer_numerators (r : J →₀ ℚ) (hr : ∀ j, 0 ≤ r j) :
    ∃ D : ℕ, 0 < D ∧ ∃ a : ↥r.support → ℕ, ∀ j, (a j : ℝ) = (D : ℝ) * (r j : ℝ) := by
  classical
  let D := ∏ j ∈ r.support, (r j).den
  have hD : 0 < D := Finset.prod_pos fun j _ => (r j).den_pos
  have hdiv (j : ↥r.support) : ∃ k : ℕ, D = (r j).den * k :=
    Finset.dvd_prod_of_mem (fun j => (r j).den) j.property
  choose k hk using hdiv
  refine ⟨D,hD,fun j => (r j).num.toNat * k j,fun j => ?_⟩
  have hnonneg : 0 ≤ (r j).num := (Rat.num_nonneg).2 (hr j)
  have hnum : (((r j).num.toNat : ℕ) : ℝ) = ((r j).num : ℝ) := by
    have hh := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg hnonneg)
    simpa only [Int.cast_natCast] using hh
  have hDc := congrArg (fun n : ℕ => (n : ℝ)) (hk j)
  rw [Nat.cast_mul] at hDc
  rw [Nat.cast_mul, hnum, hDc, Rat.cast_def]
  have hz : ((r j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (r j).den_ne_zero
  field_simp [hz]

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- The finite compact event tape after adjoining the active constraints. -/
@[expose] def combinedQuotaEvents {W : ℕ} (K : Fin W → Set (X × Y)) (H : J → Set (X × Y))
    (r : J →₀ ℚ) : (Fin W ⊕ ↥r.support) → Set (X × Y) :=
  Sum.elim K (fun j => H j)

/-- The exact set of legal open Hall-chain costs for a cleared test. -/
@[expose] noncomputable def quotaHallCosts {W : ℕ} (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (K : Fin W → Set (X × Y)) (H : J → Set (X × Y)) (r : J →₀ ℚ)
    (a : (Fin W ⊕ ↥r.support) → ℕ) : Set ℝ :=
  {c | ∃ A : Fin (∑ i, a i) → Set X, (∀ i, IsOpen (A i)) ∧ Antitone A ∧
    hallChainCost (μ : Measure X) (ν : Measure Y)
      (fun j => {z | (j : ℕ) < weightedClosedScore a (combinedQuotaEvents K H r) z}) A = c}

/-- Weighted support for one finite rational quota-price test. Multiplying
its true optimum by the common positive denominator gives exactly the
infimum of *one* instance of the checked weighted Hall chain. -/
theorem compact_rational_quota_support_hall_of_numerators
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (W : ℕ) (K : Fin W → Set (X × Y)) (H : J → Set (X × Y))
    (hK : ∀ i, IsClosed (K i)) (hH : ∀ j, IsClosed (H j))
    (r : J →₀ ℚ) (hr : ∀ j, 0 ≤ r j)
    (D : ℕ) (hD : 0 < D) (a : (Fin W ⊕ ↥r.support) → ℕ)
    (hleft : ∀ i, a (Sum.inl i) = D) (hright : ∀ j, (a (Sum.inr j) : ℝ) = (D : ℝ) * (r j : ℝ)) :
    IsGLB (quotaHallCosts μ ν K H r a)
      ((D : ℝ) * quotaSupport
        (fun p : CompactQuotaLaw μ ν => (∑ i, p.measure.real (K i)) +
          quotaWeight r (fun j => p.measure.real (H j)))) := by
  let E := combinedQuotaEvents K H r
  have hE (z : Fin W ⊕ ↥r.support) : IsClosed (E z) := by
    cases z with
    | inl i => exact hK i
    | inr j => exact hH j
  have hprice p : quotaWeight r p = ∑ j : ↥r.support, (r j : ℝ) * p j := by
    simp only [quotaWeight, Finsupp.sum, Rat.smul_def, Finset.univ_eq_attach]
    exact (Finset.sum_attach r.support (fun j : J => (r j : ℝ) * p j)).symm
  let L : CompactQuotaLaw μ ν → ℝ := fun p => (∑ i, p.measure.real (K i)) +
    quotaWeight r (fun j => p.measure.real (H j))
  have hscaled (p : CompactQuotaLaw μ ν) :
      (∑ i, (a i : ℝ) * p.measure.real (E i)) = (D : ℝ) * L p := by
    dsimp only [L]
    rw [hprice, mul_add, Finset.mul_sum, Finset.mul_sum, Fintype.sum_sum_type]
    simp only [E, combinedQuotaEvents, Sum.elim_inl, Sum.elim_inr, hleft, hright, mul_assoc]
  have hL₀ (s : Finset (Fin W)) :
      UpperSemicontinuous (fun p : CompactQuotaLaw μ ν => ∑ i ∈ s, p.measure.real (K i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using (upperSemicontinuous_const :
        UpperSemicontinuous (fun _ : CompactQuotaLaw μ ν => (0 : ℝ)))
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((probability_measureReal_closed_usc (K i) (hK i)).comp continuous_subtype_val).add ih
  have hL : UpperSemicontinuous L := (hL₀ Finset.univ).add
    (quotaWeight_usc (fun j (p : CompactQuotaLaw μ ν) => p.measure.real (H j))
      (fun j => (probability_measureReal_closed_usc (H j) (hH j)).comp continuous_subtype_val) r hr)
  obtain ⟨p,hp,hmax⟩ := quotaSupport_attained L hL
  have hgreat : IsGreatest (range fun p : CompactQuotaLaw μ ν => ∑ i, (a i : ℝ) * p.measure.real (E i))
      ((D : ℝ) * quotaSupport L) := by
    refine ⟨⟨p,(hscaled p).trans (congrArg _ hp)⟩,?_⟩
    rintro _ ⟨q,rfl⟩
    change (∑ i, (a i : ℝ) * q.measure.real (E i)) ≤ _
    rw [hscaled]
    exact mul_le_mul_of_nonneg_left (hmax q) (Nat.cast_pos.mpr hD).le
  have h := weighted_closed_support_hall μ ν a E hE
  change IsGLB (quotaHallCosts μ ν K H r a)
    (sSup (range fun p : CompactQuotaLaw μ ν => ∑ i, (a i : ℝ) * p.measure.real (E i))) at h
  rw [hgreat.csSup_eq] at h
  exact h

/-- Every rational compact quota-price term really has an integral Hall-chain
evaluation. The same denominator applies to the background score and all
the finitely many active rational prices. -/
theorem compact_rational_quota_support_has_hall_evaluation
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (W : ℕ) (K : Fin W → Set (X × Y)) (H : J → Set (X × Y))
    (hK : ∀ i, IsClosed (K i)) (hH : ∀ j, IsClosed (H j))
    (r : J →₀ ℚ) (hr : ∀ j, 0 ≤ r j) :
    ∃ D : ℕ, 0 < D ∧ ∃ a : (Fin W ⊕ ↥r.support) → ℕ,
      (∀ i, a (Sum.inl i) = D) ∧
      (∀ j, (a (Sum.inr j) : ℝ) = (D : ℝ) * (r j : ℝ)) ∧
      IsGLB (quotaHallCosts μ ν K H r a) ((D : ℝ) * quotaSupport
        (fun p : CompactQuotaLaw μ ν => (∑ i, p.measure.real (K i)) +
          quotaWeight r (fun j => p.measure.real (H j)))) := by
  obtain ⟨D,hD,a,ha⟩ := exists_quota_integer_numerators r hr
  let A : (Fin W ⊕ ↥r.support) → ℕ := Sum.elim (fun _ => D) a
  have hleft (i : Fin W) : A (Sum.inl i) = D := rfl
  have hright (j : ↥r.support) : (A (Sum.inr j) : ℝ) = (D : ℝ) * (r j : ℝ) := ha j
  exact ⟨D,hD,A,hleft,hright,compact_rational_quota_support_hall_of_numerators
    μ ν W K H hK hH r hr D hD A hleft hright⟩

end InvariantsUniversality.Transport.Quotas

