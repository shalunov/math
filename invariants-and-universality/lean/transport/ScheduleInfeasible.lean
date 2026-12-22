module

public import ScheduleFixed
import Mathlib.Tactic.Linarith

/-! In a nonempty compact schedule, inconsistent moments have +infinity dual value. -/

public section

open scoped BigOperators Classical Topology
open Set Filter MeasureTheory
open InvariantsUniversality.Transport.Quotas

namespace InvariantsUniversality.Transport.MomentSchedule

variable {S I : Type*} [TopologicalSpace S] [Nonempty S] [CompactSpace S]

/-- Infeasible exact moment equalities on a nonempty compact body: ordinary
finite signed prices are unbounded above after minimizing over that body.
This is the +infinity case, stated without adopting a real-valued
infimum for an empty primal family. -/
theorem compact_moment_infeasible_signed_dual_unbounded
    (g : I → S → ℝ) (c : I → ℝ) (w : S → ℝ)
    (hg : ∀ i, Continuous (g i)) (hw : Continuous w) (hmix : JointMomentMix w g)
    (hf : ¬∃ x : S, ∀ i, g i x = c i) :
    ∀ B : ℝ, ∃ m : I →₀ ℝ,
      B < sInf (range fun x => w x + momentPrice m (fun i => g i x) - momentPrice m c) := by
  let G : I ⊕ I → S → ℝ := Sum.elim (fun j x => -g j x) g
  let C : I ⊕ I → ℝ := Sum.elim (fun j => -c j) c
  have hG (j : I ⊕ I) : UpperSemicontinuous (G j) := by
    cases j with
    | inl j => exact (hg j).neg.upperSemicontinuous
    | inr j => exact (hg j).upperSemicontinuous
  have hmixQ : JointQuotaMix G := by
    intro x y a b ha hb hab
    obtain ⟨z,_,hz⟩ := hmix x y a b ha hb hab
    refine ⟨z,fun j => ?_⟩
    cases j with
    | inl j => change a * (-g j x) + b * (-g j y) ≤ -g j z; linarith [hz j]
    | inr j => exact (hz j).ge
  have hnot : ¬∃ x : S, ∀ j, C j ≤ G j x := by
    rintro ⟨x,hx⟩
    exact hf ⟨x,fun j => le_antisymm (neg_le_neg_iff.mp (hx (Sum.inl j))) (hx (Sum.inr j))⟩
  obtain ⟨r,hr⟩ := not_forall.mp (mt (compact_quotas_iff_rational_tests G C hG hmixQ).2 hnot)
  let m := mergeMomentPrices r
  let F : S → ℝ := fun x => momentPrice m (fun i => g i x) - momentPrice m c
  have hF (x : S) : 0 < F x := by
    have H : quotaWeight r (fun j => G j x) < quotaWeight r C := by
      by_contra! H
      exact hr (fun _ => ⟨x,H⟩)
    have hfun : (fun j => G j x) = Sum.elim (fun i => -g i x) (fun i => g i x) := by
      funext j
      cases j <;> rfl
    rw [hfun, quotaWeight_opposite_eq_neg_momentPrice] at H
    have hc : quotaWeight r C = -momentPrice m c := quotaWeight_opposite_eq_neg_momentPrice r c
    rw [hc] at H
    change -momentPrice m (fun i => g i x) < -momentPrice m c at H
    dsimp only [F]
    linarith
  have hFc : Continuous F := (momentPrice_continuous g hg m).sub continuous_const
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hFc.continuousOn
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty hw.continuousOn
  intro B
  let t := max 0 ((B-w y+1) / F x)
  have ht : 0 ≤ t := le_max_left _ _
  have ht' : B - w y + 1 ≤ t * F x :=
    (div_le_iff₀ (hF x)).mp (le_max_right _ _)
  let k := m.mapRange (t * ·) (mul_zero t)
  have hscale (s : I → ℝ) : momentPrice k s = t * momentPrice m s := by
    simp only [k, momentPrice]
    rw [Finsupp.sum_mapRange_index (h := fun i q => q * s i) (fun _ => zero_mul _)]
    simp only [Finsupp.sum, Finset.mul_sum, mul_assoc]
  refine ⟨k,lt_of_lt_of_le (lt_add_of_pos_right B zero_lt_one) ?_⟩
  apply le_csInf (range_nonempty _)
  rintro _ ⟨z,rfl⟩
  have hineq : t * F x ≤ t * F z := mul_le_mul_of_nonneg_left (hx (mem_univ z)) ht
  change B + 1 ≤ w z + momentPrice k (fun i => g i z) - momentPrice k c
  simp only [hscale]
  change t * F x ≤ t * (momentPrice m (fun i => g i z) - momentPrice m c) at hineq
  simp only [F, mul_sub] at ht' hineq
  have hmin : w y ≤ w z := hy (mem_univ z)
  linarith

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- Fixed nonempty schedule with no moment-feasible law: its ordinary
signed finite moment-price subproblem has value +infinity. -/
theorem fixed_compact_schedule_infeasible_signed_dual_unbounded
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (D : Option I → ℕ → Set (X × Y)) (α : ℕ → ℝ) (hα : Tendsto α atTop (𝓝 1))
    (u : Option I → X × Y → ℝ) (hu : ∀ i, Measurable (u i))
    (M : Option I → ℝ) (hM : ∀ i, 0 ≤ M i) (hb : ∀ i z, |u i z| ≤ M i)
    (hD : ∀ i n, IsClosed (D i n)) (hc : ∀ i n, ContinuousOn (u i) (D i n))
    (c : I → ℝ) (hne : Nonempty (ScheduleLaw μ ν D α))
    (hf : ¬∃ p : ScheduleLaw μ ν D α, ∀ i, (∫ z, u (some i) z ∂p.val.measure) = c i) :
    ∀ B : ℝ, ∃ m : I →₀ ℝ, B < sInf (range fun q : ScheduleLaw μ ν D α =>
        (∫ z, u none z ∂q.val.measure) +
          momentPrice m (fun i => ∫ z, u (some i) z ∂q.val.measure) - momentPrice m c) := by
  let _ : Nonempty (ScheduleLaw μ ν D α) := hne
  let _ : CompactSpace (ScheduleLaw μ ν D α) :=
    isCompact_iff_compactSpace.mp (isClosed_scheduleLaw_set μ ν D α hD).isCompact
  let g : I → ScheduleLaw μ ν D α → ℝ := fun i p => ∫ z, u (some i) z ∂p.val.measure
  let w : ScheduleLaw μ ν D α → ℝ := fun p => ∫ z, u none z ∂p.val.measure
  have hC := continuous_schedule_expectation μ ν D α hα u hu M hM hb hD hc
  have hm : JointMomentMix w g := by
    intro p q a b ha hb' hab
    obtain ⟨r,hr⟩ := scheduled_convex_mix_integrals μ ν D α u hu M hb p q a b ha hb' hab
    exact ⟨r,(hr none).le,fun i => hr (some i)⟩
  exact compact_moment_infeasible_signed_dual_unbounded g c w (fun i => hC (some i))
    (hC none) hm hf

end InvariantsUniversality.Transport.MomentSchedule

