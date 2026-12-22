module

public import ScheduleBonusOracle
public import ScheduleEmpty
public import ScheduleInfeasible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact fixed-schedule and unrestricted prices for the same physical compact coupling body. -/

public section

open scoped BigOperators Classical Topology
open Set Filter MeasureTheory
open InvariantsUniversality.Transport.Quotas

namespace InvariantsUniversality.Transport.MomentSchedule

variable {X Y I : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- The physical objective with a finite signed moment price, before adding any schedule prices. -/
@[expose] noncomputable def compactScheduleMomentCost
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (u : Option I → X × Y → ℝ) (c : I → ℝ) (m : I →₀ ℝ) (p : CompactQuotaLaw μ ν) : ℝ :=
  (∫ z, u none z ∂p.measure) + momentPrice m (fun i => ∫ z, u (some i) z ∂p.measure) -
    momentPrice m c

/-- Values after minimizing on all couplings over a finite signed moment price and
a finite nonnegative schedule price. -/
@[expose] def compactScheduleUnrestrictedValues
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (D : Option I → ℕ → Set (X × Y)) (α : ℕ → ℝ)
    (u : Option I → X × Y → ℝ) (c : I → ℝ) : Set ℝ :=
  {v | ∃ m : I →₀ ℝ, v ∈ scheduleBonusValues (compactScheduleMomentCost (μ := μ) (ν := ν) u c m)
    (fun j p => physicalScheduleDeficit D α j p.val)}

omit [CompactSpace X] in
private theorem compact_schedule_surrogate_joint_mix
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (D : Option I → ℕ → Set (X × Y)) (α : ℕ → ℝ) (hD : ∀ i n, IsClosed (D i n))
    (V : BoundedContinuousFunction (X × Y) ℝ) (k : ℝ) :
    JointQuotaMix (fun i : Option (Option I × ℕ) => i.elim
      (fun p : CompactQuotaLaw μ ν => -((∫ z, V z ∂p.measure) - k))
      (fun j p => -physicalScheduleDeficit D α j p.val)) := by
  let J := Option I × ℕ
  let T : Option J → ℕ → Set (X × Y) := fun _ _ => univ
  let A : ℕ → ℝ := fun _ => 0
  let f : Option J → X × Y → ℝ := fun i => i.elim V
    (fun j => (D j.1 j.2).indicator (fun _ => (1 : ℝ)))
  let M : Option J → ℝ := fun i => i.elim ‖V‖ (fun _ => 1)
  have hf (i : Option J) : Measurable (f i) := by
    cases i with
    | none => exact V.continuous.measurable
    | some j => exact measurable_const.indicator (hD j.1 j.2).measurableSet
  have hM (i : Option J) (z : X × Y) : |f i z| ≤ M i := by
    cases i with
    | none =>
      change |V z| ≤ ‖V‖
      simpa only [Real.norm_eq_abs] using V.norm_coe_le_norm z
    | some j =>
      change |(D j.1 j.2).indicator (fun _ => (1 : ℝ)) z| ≤ 1
      by_cases hj : z ∈ D j.1 j.2 <;> simp [hj]
  let e (p : CompactQuotaLaw μ ν) : ScheduleLaw μ ν T A :=
    ⟨p,fun _ _ => measureReal_nonneg⟩
  intro p q a b ha hb hab
  obtain ⟨s,hs⟩ := scheduled_convex_mix_integrals μ ν T A f hf M hM (e p) (e q) a b ha hb hab
  refine ⟨s.val,fun i => ?_⟩
  cases i with
  | none =>
    have hl := hs none
    change (∫ z, V z ∂s.val.measure) =
      a * (∫ z, V z ∂p.measure) + b * (∫ z, V z ∂q.measure) at hl
    change a * (-((∫ z, V z ∂p.measure) - k)) + b * (-((∫ z, V z ∂q.measure) - k)) ≤
      -((∫ z, V z ∂s.val.measure) - k)
    have hac : a * k + b * k = k := by rw [← add_mul,hab,one_mul]
    linarith
  | some j =>
    let E := D j.1 j.2
    have hE : MeasurableSet E := (hD j.1 j.2).measurableSet
    have hl := hs (some j)
    change (∫ z, E.indicator 1 z ∂s.val.measure) =
      a * (∫ z, E.indicator 1 z ∂p.measure) + b * (∫ z, E.indicator 1 z ∂q.measure) at hl
    simp only [integral_indicator_one hE] at hl
    change a * (-(α j.2 - p.measure.real E)) + b * (-(α j.2 - q.measure.real E)) ≤
      -(α j.2 - s.val.measure.real E)
    have hac : a * α j.2 + b * α j.2 = α j.2 := by rw [← add_mul,hab,one_mul]
    linarith

/-- Each finite signed moment price has the exact schedule bonus formula on the
full physical coupling body when the schedule itself is nonempty. -/
theorem compact_schedule_moment_cost_eq_unrestricted_bonus
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (D : Option I → ℕ → Set (X × Y)) (α : ℕ → ℝ) (hα : Tendsto α atTop (𝓝 1))
    (u : Option I → X × Y → ℝ) (hu : ∀ i, Measurable (u i))
    (M : Option I → ℝ) (hM : ∀ i, 0 ≤ M i) (hb : ∀ i z, |u i z| ≤ M i)
    (hD : ∀ i n, IsClosed (D i n)) (hc : ∀ i n, ContinuousOn (u i) (D i n))
    (c : I → ℝ) (m : I →₀ ℝ) (hne : Nonempty (ScheduleLaw μ ν D α)) :
    IsLUB (scheduleBonusValues (compactScheduleMomentCost (μ := μ) (ν := ν) u c m)
      (fun j p => physicalScheduleDeficit D α j p.val))
      (sInf (range fun q : ScheduleLaw μ ν D α => compactScheduleMomentCost u c m q.val)) := by
  let S := CompactQuotaLaw μ ν
  let J := Option I × ℕ
  let d (j : J) (p : S) : ℝ := physicalScheduleDeficit D α j p.val
  let Q : Set S := {p | ∀ j, d j p ≤ 0}
  let h : S → ℝ := compactScheduleMomentCost u c m
  have hneQ : Q.Nonempty := hne.elim fun p =>
    ⟨p.val,fun j => sub_nonpos.mpr (p.property j.1 j.2)⟩
  have himage : h '' Q = range (fun q : ScheduleLaw μ ν D α => h q.val) := by
    ext v
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,fun i n => sub_nonpos.mp (hp (i,n))⟩,rfl⟩
    · rintro ⟨p,rfl⟩
      exact ⟨p.val,fun j => sub_nonpos.mpr (p.property j.1 j.2),rfl⟩
  have hdu (j : J) : UpperSemicontinuous (fun p => -d j p) := by
    change UpperSemicontinuous (fun p : S => -(α j.2 - p.measure.real (D j.1 j.2)))
    have hU : UpperSemicontinuous (fun p : S => p.measure.real (D j.1 j.2) + (-α j.2)) :=
      ((probability_measureReal_closed_usc (D j.1 j.2) (hD j.1 j.2)).comp
        continuous_subtype_val).add continuous_const.upperSemicontinuous
    have he (p : S) : -(α j.2 - p.measure.real (D j.1 j.2)) =
        p.measure.real (D j.1 j.2) + (-α j.2) := by ring
    simpa only [he] using hU
  have hdb (j : J) : BddBelow (range (d j)) := by
    refine ⟨α j.2-1,?_⟩
    rintro _ ⟨p,rfl⟩
    exact sub_le_sub_left measureReal_le_one _
  let R := Option ↥m.support
  let idx : R → Option I := Option.map Subtype.val
  let a : R → ℝ := fun j => j.elim 1 (fun i => m i.val)
  have hsum (p : S) :
      (∑ j : R, a j * ∫ z, u (idx j) z ∂p.measure) = h p + momentPrice m c := by
    simp only [R, Fintype.sum_option, a, idx, Option.elim_none, Option.map_none, one_mul,
      Option.elim_some, Option.map_some, h, compactScheduleMomentCost, momentPrice, Finsupp.sum]
    rw [Finset.univ_eq_attach, Finset.sum_attach m.support
      (fun i : I => m i * ∫ z, u (some i) z ∂p.measure)]
    ring
  have happ : ∀ ε > (0 : ℝ), ∃ (U : S → ℝ) (β : J →₀ ℝ),
      BddBelow (range U) ∧ (∀ j, 0 ≤ β j) ∧
      (∀ p, U p ≤ h p + ε + momentPrice β (fun j => d j p)) ∧
      (∀ p ∈ Q, h p ≤ U p + ε) ∧
      IsLUB (scheduleBonusValues U d) (sInf (U '' Q)) := by
    intro ε hε
    obtain ⟨V,β,hβ,hglob,hloc⟩ :=
      finite_tietze_schedule_bonus_approximation u hu M hM hb D hD hc α hα idx a ε hε
    let U (p : S) : ℝ := (∫ z, V z ∂p.measure) - momentPrice m c
    have hU : Continuous U :=
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction V).comp
        continuous_subtype_val).sub continuous_const
    obtain ⟨p₀,_,hp₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hU.continuousOn
    refine ⟨U,β,⟨U p₀,?_⟩,hβ,?_,?_,?_⟩
    · rintro _ ⟨p,rfl⟩
      exact hp₀ (mem_univ p)
    · intro p
      have H := hglob p.val
      change (∫ z, V z ∂p.measure) ≤
        (∑ j : R, a j * ∫ z, u (idx j) z ∂p.measure) + ε +
          momentPrice β (fun j => d j p) at H
      rw [hsum] at H
      dsimp only [U]
      linarith
    · intro p hp
      have H := hloc p.val (fun i n => sub_nonpos.mp (hp (i,n)))
      change (∑ j : R, a j * ∫ z, u (idx j) z ∂p.measure) ≤
        (∫ z, V z ∂p.measure) + ε at H
      rw [hsum] at H
      dsimp only [U]
      linarith
    · exact compact_continuous_surrogate_schedule_bonus U d hU hdu
        (compact_schedule_surrogate_joint_mix μ ν D α hD V (momentPrice m c)) hneQ
  have hh : BddBelow (range h) := by
    obtain ⟨U,β,⟨L,hL⟩,hβ,hglob,_,_⟩ := happ 1 zero_lt_one
    refine ⟨L-1-momentPrice β (fun j => α j.2),?_⟩
    rintro _ ⟨p,rfl⟩
    have hb' := momentPrice_mono_nonneg hβ (v := fun j => d j p) (w := fun j => α j.2)
      (fun j => sub_le_self _ measureReal_nonneg)
    linarith [hL (mem_range_self p),hglob p]
  have H := unrestricted_schedule_bonus_of_surrogates h d Q hneQ (fun _ hp => hp) hh hdb happ
  rwa [himage] at H

/-- Fixed-schedule form of VII Theorem 13.4.1: feasible exact Borel moments attain
their physical minimum and have the exact unrestricted two-price value. If
infeasible, the actual unrestricted priced infima are unbounded above. -/
theorem fixed_compact_schedule_borel_moment_unrestricted_dual
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (D : Option I → ℕ → Set (X × Y)) (α : ℕ → ℝ) (hα : Tendsto α atTop (𝓝 1))
    (u : Option I → X × Y → ℝ) (hu : ∀ i, Measurable (u i))
    (M : Option I → ℝ) (hM : ∀ i, 0 ≤ M i) (hb : ∀ i z, |u i z| ≤ M i)
    (hD : ∀ i n, IsClosed (D i n)) (hc : ∀ i n, ContinuousOn (u i) (D i n))
    (c : I → ℝ) :
    ((∃ p : ScheduleLaw μ ν D α, ∀ i, (∫ z, u (some i) z ∂p.val.measure) = c i) →
      ∃ p : ScheduleLaw μ ν D α,
        (∀ i, (∫ z, u (some i) z ∂p.val.measure) = c i) ∧
        (∀ q : ScheduleLaw μ ν D α, (∀ i, (∫ z, u (some i) z ∂q.val.measure) = c i) →
          (∫ z, u none z ∂p.val.measure) ≤ ∫ z, u none z ∂q.val.measure) ∧
        IsLUB (compactScheduleUnrestrictedValues μ ν D α u c) (∫ z, u none z ∂p.val.measure)) ∧
    ((¬∃ p : ScheduleLaw μ ν D α, ∀ i, (∫ z, u (some i) z ∂p.val.measure) = c i) →
      ∀ B : ℝ, ∃ v ∈ compactScheduleUnrestrictedValues μ ν D α u c, B < v) := by
  have H (hn : Nonempty (ScheduleLaw μ ν D α)) (m : I →₀ ℝ) :=
    compact_schedule_moment_cost_eq_unrestricted_bonus μ ν D α hα u hu M hM hb hD hc c m hn
  constructor
  · intro hf
    have hn : Nonempty (ScheduleLaw μ ν D α) := hf.elim fun p _ => ⟨p⟩
    obtain ⟨p,hp,hmin,hF⟩ :=
      fixed_compact_schedule_borel_moment_min_eq_signed_dual μ ν D α hα u hu M hM hb hD hc c hf
    refine ⟨p,hp,hmin,?_,?_⟩
    · rintro v ⟨m,hm⟩
      exact ((H hn m).1 hm).trans (hF.1 ⟨m,rfl⟩)
    · intro B hB
      apply hF.2
      rintro v ⟨m,rfl⟩
      exact (H hn m).2 (fun w hw => hB ⟨m,hw⟩)
  · intro hf B
    by_cases hn : Nonempty (ScheduleLaw μ ν D α)
    · obtain ⟨m,hm⟩ :=
        fixed_compact_schedule_infeasible_signed_dual_unbounded μ ν D α hα u hu M hM hb hD hc c hn hf B
      by_contra! hB
      exact hm.not_ge ((H hn m).2 (fun v hv => hB v ⟨m,hv⟩))
    · obtain ⟨θ,δ,hθ,hδ,hdef⟩ := (empty_compact_schedule_iff_uniform_positive_price μ ν D α hD).mp hn
      let h : CompactQuotaLaw μ ν → ℝ := compactScheduleMomentCost u c 0
      have hh : BddBelow (range h) := by
        refine ⟨-M none,?_⟩
        rintro _ ⟨p,rfl⟩
        have hp : |∫ z, u none z ∂p.measure| ≤ M none := by
          simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
            (norm_integral_le_of_norm_le_const (μ := p.measure) (f := u none)
              (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb none z))
        simpa [h,compactScheduleMomentCost,momentPrice] using (abs_le.mp hp).1
      obtain ⟨v,hv,hvB⟩ := unrestricted_schedule_bonus_unbounded_of_uniform_deficit
        h (fun j p => physicalScheduleDeficit D α j p.val) hh θ hθ δ hδ hdef B
      exact ⟨v,⟨0,hv⟩,hvB⟩

end InvariantsUniversality.Transport.MomentSchedule

