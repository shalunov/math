module

public import FiniteProjection
public import FiniteWeighted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

public section
open scoped ENNReal BigOperators Classical
open Set MeasureTheory
open InvariantsUniversality.Transport.FiniteWeighted
open InvariantsUniversality.Transport.ThresholdRounding

namespace InvariantsUniversality.Transport.FiniteObservable

variable {X Y I J R : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype I] [Fintype J] [Fintype R] [MeasurableSpace I] [MeasurableSpace J]
  [MeasurableSingletonClass I] [MeasurableSingletonClass J]

/-- Sum of all grid levels that meet the indicated observable cell. -/
@[expose] noncomputable def gridReward (a : X → I) (b : Y → J)
    (K : R → Set (X × Y)) (i : I) (j : J) : ℤ :=
  ∑ r, if cellHits a b (K r) i j then 1 else 0

omit [MeasurableSpace X] [MeasurableSpace Y] [Fintype I] [Fintype J]
  [MeasurableSpace I] [MeasurableSpace J] [MeasurableSingletonClass I]
  [MeasurableSingletonClass J] in
theorem gridReward_bounds (a : X → I) (b : Y → J) (K : R → Set (X × Y)) (i : I) (j : J) :
    0 ≤ gridReward a b K i j ∧ gridReward a b K i j ≤ (Fintype.card R : ℤ) := by
  classical
  unfold gridReward
  refine ⟨Finset.sum_nonneg ?_, ?_⟩
  · intro r _
    by_cases h : cellHits a b (K r) i j <;> simp [h]
  · calc
      _ ≤ ∑ _r : R, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro r _
        by_cases h : cellHits a b (K r) i j <;> simp [h]
      _ = _ := by simp

omit [MeasurableSpace X] [MeasurableSpace Y] [Fintype I] [Fintype J]
  [MeasurableSpace I] [MeasurableSpace J] [MeasurableSingletonClass I]
  [MeasurableSingletonClass J] in
theorem levelReward_le_grid (a : X → I) (b : Y → J) (K : R → Set (X × Y))
    (z : X × Y) :
    (∑ r, if z ∈ K r then (1 : ℤ) else 0) ≤ gridReward a b K (a z.1) (b z.2) := by
  classical
  unfold gridReward
  apply Finset.sum_le_sum
  intro r _
  by_cases h : z ∈ K r
  · have hh : cellHits a b (K r) (a z.1) (b z.2) := ⟨z, h, rfl, rfl⟩
    simp [h, hh]
  · by_cases hh : cellHits a b (K r) (a z.1) (b z.2) <;> simp [h, hh]

theorem gridScore_eq_sum_envelopes {a : X → I} {b : Y → J}
    (ha : Measurable a) (hb : Measurable b) (K : R → Set (X × Y))
    (γ : Measure (X × Y)) [IsFiniteMeasure γ] :
    score (gridReward a b K) (fun z => γ.real (fiber a z.1 ×ˢ fiber b z.2)) =
      ∑ r, γ.real (cellEnvelope a b (K r)) := by
  classical
  simp only [score, gridReward, Int.cast_sum, Finset.mul_sum, measureReal_cellEnvelope ha hb]
  calc
    _ = ∑ i, ∑ j, ∑ r, if cellHits a b (K r) i j then γ.real (fiber a i ×ˢ fiber b j) else 0 := by
      exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => by
          by_cases h : cellHits a b (K r) i j <;> simp [h]
    _ =
        ∑ i, ∑ r, ∑ j, if cellHits a b (K r) i j then γ.real (fiber a i ×ˢ fiber b j) else 0 :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

omit [Fintype J] [MeasurableSpace Y] [MeasurableSpace J] [MeasurableSingletonClass J]
  [Fintype R] in
theorem sum_real_fibers {a : X → I} (ha : Measurable a) (μ : Measure X)
    [IsProbabilityMeasure μ] : (∑ i, μ.real (fiber a i)) = 1 := by
  have h := measure_finite_pred μ ha (fun _ => True)
  have h' : μ univ = ∑ i, μ (fiber a i) := by simpa using h
  simp only [measureReal_def]
  rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _), ← h', measure_univ, ENNReal.toReal_one]

omit [Fintype J] [MeasurableSpace Y] [MeasurableSpace J] [MeasurableSingletonClass J]
  [Fintype R] in
theorem integral_finite_fiber {a : X → I} (ha : Measurable a) (μ : Measure X)
    [IsFiniteMeasure μ] (f : I → ℝ) :
    ∫ x, f (a x) ∂μ = ∑ i, μ.real (fiber a i) * f i := by
  have hf := measurable_of_countable f
  have hfin : IsFiniteMeasure (μ.map a) := by
    constructor
    rw [Measure.map_apply ha MeasurableSet.univ, preimage_univ]
    exact measure_lt_top μ _
  obtain ⟨C, hC⟩ := (Set.finite_range (fun i => ‖f i‖)).bddAbove
  have hi : Integrable f (μ.map a) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun i => hC (mem_range_self i))
  rw [← integral_map ha.aemeasurable hf.aestronglyMeasurable, integral_fintype hi]
  simp [measureReal_def, Measure.map_apply ha, fiber, smul_eq_mul]

section Compact

variable {A B : Type*} [MetricSpace A] [MetricSpace B] [CompactSpace A] [CompactSpace B]
  [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]

/-- An exact finite-grid bracket for finitely many levels on compact metric spaces.
For each positive grid scale, its legal measurable integer prices upper-bound
every original coupling score, and its lifted optimal law supplies at least
that value on the enlarged levels. No passage to a limit is asserted. -/
theorem compact_grid_price_bracket (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : Measure B) [IsProbabilityMeasure ν] (K : R → Set (A × B))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (γ : Measure (A × B)) (f : A → ℤ) (g : B → ℤ) (v : ℝ),
      γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν ∧ Measurable f ∧ Measurable g ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ (Fintype.card R : ℤ)) ∧
      (∀ y, 0 ≤ g y ∧ g y ≤ (Fintype.card R : ℤ)) ∧
      (∀ x y, (∑ r, if (x, y) ∈ K r then (1 : ℤ) else 0) ≤ f x + g y) ∧
      (∫ x, (f x : ℝ) ∂μ) + (∫ y, (g y : ℝ) ∂ν) = v ∧
      (∀ σ : Measure (A × B), σ.map Prod.fst = μ → σ.map Prod.snd = ν →
        (∑ r, σ.real (K r)) ≤ v) ∧
      v ≤ ∑ r, γ.real (Metric.thickening (ε + ε) (K r)) := by
  classical
  have hA := nonempty_of_isProbabilityMeasure μ
  have hB := nonempty_of_isProbabilityMeasure ν
  obtain ⟨s, a, ha, hda⟩ := exists_borel_quantizer (X := A) ε hε
  obtain ⟨t, b, hb, hdb⟩ := exists_borel_quantizer (X := B) ε hε
  let α : ↥s → ℝ := fun i => μ.real (fiber a i)
  let β : ↥t → ℝ := fun j => ν.real (fiber b j)
  let w := gridReward a b K
  have hα (i : ↥s) : 0 ≤ α i := by exact ENNReal.toReal_nonneg
  have hβ (j : ↥t) : 0 ≤ β j := by exact ENNReal.toReal_nonneg
  obtain ⟨p, F, G, hp, hmax, hF, hG, hFG, hcost⟩ :=
    exists_weighted_optimum α β w (Fintype.card R) hα hβ (sum_real_fibers ha μ)
      (sum_real_fibers hb ν) (gridReward_bounds a b K)
  obtain ⟨γ, hγx, hγy, hcell⟩ :=
    finiteLift_real_exact ha hb μ ν (fun i j => p (i, j)) hp.nonneg hp.row_eq hp.col_eq
  have : IsFiniteMeasure γ := isFiniteMeasure_of_map_fst hγx
  let f : A → ℤ := fun x => F (a x)
  let g : B → ℤ := fun y => G (b y)
  let v : ℝ := score w p
  have hf : Measurable f := (measurable_of_countable F).comp ha
  have hg : Measurable g := (measurable_of_countable G).comp hb
  refine ⟨γ, f, g, v, hγx, hγy, hf, hg, fun x => hF _, fun y => hG _, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact (levelReward_le_grid a b K (x, y)).trans (hFG _ _)
  · change (∫ x, (F (a x) : ℝ) ∂μ) + (∫ y, (G (b y) : ℝ) ∂ν) = v
    rw [integral_finite_fiber ha μ (fun i => (F i : ℝ)),
      integral_finite_fiber hb ν (fun j => (G j : ℝ))]
    exact hcost
  · intro σ hσx hσy
    have : IsFiniteMeasure σ := isFiniteMeasure_of_map_fst hσx
    let q : ↥s × ↥t → ℝ := fun z => σ.real (fiber a z.1 ×ˢ fiber b z.2)
    obtain ⟨hqR, hqC⟩ := finiteProjection_real ha hb hσx hσy
    have hq : IsCoupling α β q := ⟨fun _ _ => ENNReal.toReal_nonneg, hqR, hqC⟩
    calc
      (∑ r, σ.real (K r)) ≤ ∑ r, σ.real (cellEnvelope a b (K r)) :=
        Finset.sum_le_sum fun r _ => ENNReal.toReal_mono (measure_ne_top σ _)
          (measure_mono (subset_cellEnvelope a b (K r)))
      _ = score w q := (gridScore_eq_sum_envelopes ha hb K σ).symm
      _ ≤ v := hmax q hq
  · have hrepr : (∑ r, γ.real (cellEnvelope a b (K r))) = v := by
      rw [← gridScore_eq_sum_envelopes ha hb K γ]
      apply congrArg (score w)
      funext z
      exact hcell z.1 z.2
    rw [← hrepr]
    exact Finset.sum_le_sum fun r _ =>
      ENNReal.toReal_mono (measure_ne_top γ _)
        (measure_mono (cellEnvelope_subset_thickening a b Subtype.val Subtype.val ε hda hdb (K r)))

end Compact

#print axioms integral_finite_fiber
#print axioms gridScore_eq_sum_envelopes
#print axioms compact_grid_price_bracket

end InvariantsUniversality.Transport.FiniteObservable
