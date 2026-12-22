module

public import ScheduleBonus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The exact finite Tietze bonus inequality for physical probability laws. -/

public section

open scoped BigOperators Classical Topology
open Set Filter MeasureTheory

namespace InvariantsUniversality.Transport.MomentSchedule

variable {Z I : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- The signed compact-schedule deficit, threshold minus observed mass. -/
@[expose] def physicalScheduleDeficit (D : I → ℕ → Set Z) (α : ℕ → ℝ)
    (j : I × ℕ) (p : ProbabilityMeasure Z) : ℝ := α j.2 - (p : Measure Z).real (D j.1 j.2)

private theorem momentPrice_sum_single {R : Type*} [Fintype R]
    (idx : R → I × ℕ) (r : R → ℝ) (p : I × ℕ → ℝ) :
    momentPrice (∑ j, Finsupp.single (idx j) (r j)) p = ∑ j, r j * p (idx j) := by
  classical
  have H (s : Finset R) :
      momentPrice (∑ j ∈ s, Finsupp.single (idx j) (r j)) p = ∑ j ∈ s, r j * p (idx j) := by
    induction s using Finset.induction_on with
    | empty => simp [momentPrice]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, momentPrice_add_weights, ih, Finset.sum_insert ha]
      congr 1
      exact Finsupp.sum_single_index (zero_mul _)
  exact H Finset.univ

/-- Exactly the finite-combination comparison in the second part of the
scheduled-price proof. A surrogate is an actual bounded continuous payoff,
not just a declared continuous functional. The nonnegative finite bonus
works globally on every probability law; the reverse comparison holds
on scheduled laws. Arbitrary real signed coefficients are allowed. -/
theorem finite_tietze_schedule_bonus_approximation {R : Type*} [Fintype R]
    (u : I → Z → ℝ) (hu : ∀ i, Measurable (u i)) (M : I → ℝ)
    (hM : ∀ i, 0 ≤ M i) (hb : ∀ i z, |u i z| ≤ M i)
    (D : I → ℕ → Set Z) (hD : ∀ i n, IsClosed (D i n))
    (hc : ∀ i n, ContinuousOn (u i) (D i n))
    (α : ℕ → ℝ) (hα : Tendsto α atTop (𝓝 1))
    (idx : R → I) (a : R → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (v : BoundedContinuousFunction Z ℝ) (β : (I × ℕ) →₀ ℝ),
      (∀ j, 0 ≤ β j) ∧
      (∀ p : ProbabilityMeasure Z,
        (∫ z, v z ∂(p : Measure Z)) ≤
          (∑ j, a j * ∫ z, u (idx j) z ∂(p : Measure Z)) + ε +
            momentPrice β (fun i => physicalScheduleDeficit D α i p)) ∧
      ∀ (p : ProbabilityMeasure Z),
        (∀ i n, α n ≤ (p : Measure Z).real (D i n)) →
        (∑ j, a j * ∫ z, u (idx j) z ∂(p : Measure Z)) ≤
          (∫ z, v z ∂(p : Measure Z)) + ε := by
  let e := ε / ((Fintype.card R : ℝ)+1)
  have he : 0 < e := by dsimp [e]; positivity
  let C : R → ℝ := fun j => 2 * (|a j| * M (idx j))
  have hC (j : R) : 0 ≤ C j := mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (hM _))
  have hstage (j : R) : ∃ (n : ℕ) (v : BoundedContinuousFunction Z ℝ),
      ∀ p : ProbabilityMeasure Z,
        |a j * (∫ z, u (idx j) z ∂(p : Measure Z)) - ∫ z, v z ∂(p : Measure Z)| ≤
          C j * (α n - (p : Measure Z).real (D (idx j) n)) + e := by
    have hsub : Tendsto (fun n => (1 : ℝ) - α n) atTop (𝓝 (1-1)) :=
      (tendsto_const_nhds (f := atTop) (x := (1 : ℝ))).sub hα
    have hlim : Tendsto (fun n => C j * (1 - α n)) atTop (𝓝 (0 : ℝ)) := by
      have H := (tendsto_const_nhds (f := atTop) (x := C j)).mul hsub
      simpa only [sub_self, mul_zero] using H
    obtain ⟨n,hn⟩ := (hlim.eventually_lt_const he).exists
    obtain ⟨v,_,_,hv⟩ := exists_tietze_payoff_extension_and_integral_bound
      (fun z => a j * u (idx j) z) (measurable_const.mul (hu (idx j)))
      (|a j| * M (idx j)) (mul_nonneg (abs_nonneg _) (hM (idx j)))
      (fun z => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb _ _) (abs_nonneg _))
      (D (idx j) n) (hD (idx j) n) (continuousOn_const.mul (hc (idx j) n))
    refine ⟨n,v,fun p => ?_⟩
    have h := hv p
    rw [integral_const_mul] at h
    change |a j * (∫ z, u (idx j) z ∂(p : Measure Z)) - ∫ z, v z ∂(p : Measure Z)| ≤
      C j * (1 - (p : Measure Z).real (D (idx j) n)) at h
    rw [mul_sub] at hn h ⊢
    linarith
  choose n v hv using hstage
  let V : BoundedContinuousFunction Z ℝ := ∑ j, v j
  let β : (I × ℕ) →₀ ℝ := ∑ j, Finsupp.single (idx j,n j) (C j)
  have hβ (i : I × ℕ) : 0 ≤ β i := by
    simp only [β, Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun j _ => ?_
    by_cases H : (idx j,n j) = i <;> simp [H, hC]
  have hprice (p : ProbabilityMeasure Z) :
      momentPrice β (fun i => physicalScheduleDeficit D α i p) =
        ∑ j, C j * (α (n j) - (p : Measure Z).real (D (idx j) (n j))) :=
    momentPrice_sum_single (fun j => (idx j,n j)) C _
  have hInt (p : ProbabilityMeasure Z) :
      (∫ z, V z ∂(p : Measure Z)) = ∑ j, ∫ z, v j z ∂(p : Measure Z) := by
    have hcoe (s : Finset R) (z : Z) : (∑ j ∈ s, v j) z = ∑ j ∈ s, v j z := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi _ => simp [Finset.sum_insert hi]
    simp only [V, hcoe]
    exact integral_finsetSum _ (fun j _ => (v j).integrable _)
  have hsmall : (Fintype.card R : ℝ) * e ≤ ε := by
    dsimp only [e]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (Fintype.card R : ℝ)+1)]
    nlinarith
  refine ⟨V,β,hβ,?_,?_⟩
  · intro p
    have H : (∑ j, ∫ z, v j z ∂(p : Measure Z)) ≤ ∑ j,
        (a j * (∫ z, u (idx j) z ∂(p : Measure Z)) +
          (C j * (α (n j) - (p : Measure Z).real (D (idx j) (n j))) + e)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have h := (abs_le.mp (hv j p)).1
      linarith
    rw [hInt, hprice]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H
    linarith
  · intro p hp
    have H : (∑ j, a j * ∫ z, u (idx j) z ∂(p : Measure Z)) ≤
        ∑ j, ((∫ z, v j z ∂(p : Measure Z)) + e) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hs := (abs_le.mp (hv j p)).2
      have hm := mul_nonpos_of_nonneg_of_nonpos (hC j) (sub_nonpos.mpr (hp (idx j) (n j)))
      linarith
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H
    rw [hInt]
    linarith

end InvariantsUniversality.Transport.MomentSchedule

