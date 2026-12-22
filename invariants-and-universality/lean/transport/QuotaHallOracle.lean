module

public import QuotaCoupling
import HallOpenData
import Mathlib.Tactic.Positivity

/-! The checked weighted Hall support oracle for finite natural weights on compact events. -/

public section

open scoped BigOperators Classical
open Set MeasureTheory
open InvariantsUniversality.Transport.FiniteObservable

namespace InvariantsUniversality.Transport.Quotas

variable {R Z : Type*} [Fintype R]

/-- Natural-score presentation of a positively weighted finite family of events. -/
@[expose] noncomputable def weightedClosedScore (a : R → ℕ) (H : R → Set Z) (z : Z) : ℕ :=
  ∑ i, if z ∈ H i then a i else 0

theorem weightedClosedScore_le (a : R → ℕ) (H : R → Set Z) (z : Z) :
    weightedClosedScore a H z ≤ ∑ i, a i :=
  Finset.sum_le_sum fun i _ => by by_cases h : z ∈ H i <;> simp [h]

/-- Weighted superlevels are actual finite unions of intersections of the
original closed events; no extra compact support assumption is needed. -/
theorem weightedClosedScore_level_closed [TopologicalSpace Z]
    (a : R → ℕ) (H : R → Set Z) (hH : ∀ i, IsClosed (H i)) (k : ℕ) :
    IsClosed {z | k < weightedClosedScore a H z} := by
  classical
  let S := {s : Finset R // k < ∑ i ∈ s, a i}
  have heq : {z | k < weightedClosedScore a H z} = ⋃ s : S, ⋂ i ∈ s.val, H i := by
    ext z
    let active : Finset R := Finset.univ.filter fun i => z ∈ H i
    have hact : (∑ i ∈ active, a i) = weightedClosedScore a H z := by
      simp only [active, weightedClosedScore, Finset.sum_filter]
    constructor
    · intro hz
      have hk : k < ∑ i ∈ active, a i := hact ▸ hz
      refine mem_iUnion.mpr ⟨⟨active,hk⟩,mem_iInter.mpr fun i => mem_iInter.mpr fun hi => ?_⟩
      exact (Finset.mem_filter.mp hi).2
    · intro hz
      obtain ⟨s,hs⟩ := mem_iUnion.mp hz
      have hsub : s.val ⊆ active := fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem_iInter.mp (mem_iInter.mp hs i) hi⟩
      change k < weightedClosedScore a H z
      rw [← hact]
      exact s.property.trans_le (Finset.sum_le_sum_of_subset hsub)
  rw [heq]
  exact isClosed_iUnion_of_finite fun s => isClosed_iInter fun i => isClosed_iInter fun _ => hH i

/-- The weighted form is exactly the expected integer score, not a bound. -/
theorem integral_weightedClosedScore [MeasurableSpace Z]
    (a : R → ℕ) (H : R → Set Z) (hH : ∀ i, MeasurableSet (H i)) (σ : Measure Z)
    [IsFiniteMeasure σ] :
    (∫ z, (weightedClosedScore a H z : ℝ) ∂σ) = ∑ i, (a i : ℝ) * σ.real (H i) := by
  let f : R → Z → ℝ := fun i => (H i).indicator (fun _ => (a i : ℝ))
  have hf (i : R) : Integrable (f i) σ := (integrable_const _).indicator (hH i)
  have heq (z : Z) : (weightedClosedScore a H z : ℝ) = ∑ i, f i z := by
    simp only [f, weightedClosedScore, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Set.indicator_apply]
  simp_rw [heq]
  rw [integral_finsetSum _ (fun i _ => hf i)]
  exact Finset.sum_congr rfl fun i _ => by
    dsimp only [f]
    rw [integral_indicator_const _ (hH i), smul_eq_mul, mul_comm]

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

/-- Every finite integral compact-event support test is one weighted
Hall chain. The weight W is the true total weight, not a finite
support constraint on the two laws. -/
theorem weighted_closed_support_hall (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y)
    (a : R → ℕ) (H : R → Set (X × Y)) (hH : ∀ i, IsClosed (H i)) :
    IsGLB {c : ℝ | ∃ A : Fin (∑ i, a i) → Set X, (∀ i, IsOpen (A i)) ∧ Antitone A ∧
      hallChainCost (μ : Measure X) (ν : Measure Y)
        (fun j => {z | (j : ℕ) < weightedClosedScore a H z}) A = c}
      (quotaSupport (fun p : CompactQuotaLaw μ ν => ∑ i, (a i : ℝ) * p.measure.real (H i))) := by
  classical
  let W := ∑ i, a i
  let w := weightedClosedScore a H
  let K : Fin W → Set (X × Y) := fun j => {z | (j : ℕ) < w z}
  have hK (j : Fin W) : IsClosed (K j) := weightedClosedScore_level_closed a H hH j
  let d : WeightedHallData X Y W :=
    ⟨μ, ν, w, K, inferInstance, inferInstance, weightedClosedScore_le a H, hK, fun _ _ => Iff.rfl⟩
  obtain ⟨v,f,g,_,_,_,_,_,_,_,hv⟩ := exists_data_only_weightedHall_certificate
    (X := X) (Y := Y) (W := W)
  obtain ⟨⟨γ,hx,hy,hvγ,hmax⟩,hcut,_⟩ := hv d
  have hγ : IsProbabilityMeasure γ := by
    have : IsProbabilityMeasure (γ.map Prod.fst) := hx ▸ d.leftProb
    exact Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable
  let p : CompactQuotaLaw μ ν := ⟨⟨γ,hγ⟩,Subtype.ext hx,Subtype.ext hy⟩
  have hvEq (q : CompactQuotaLaw μ ν) :
      (∫ z, (w z : ℝ) ∂q.measure) = ∑ i, (a i : ℝ) * q.measure.real (H i) :=
    integral_weightedClosedScore a H (fun i => (hH i).measurableSet) q.measure
  have hGreat : IsGreatest
      (range fun q : CompactQuotaLaw μ ν => ∑ i, (a i : ℝ) * q.measure.real (H i)) (v d) := by
    refine ⟨⟨p,(hvEq p).symm.trans hvγ⟩,?_⟩
    rintro _ ⟨q,rfl⟩
    change (∑ i, (a i : ℝ) * q.measure.real (H i)) ≤ v d
    rw [← hvEq q]
    exact hmax q.measure (compactQuotaLaw_map_fst q) (compactQuotaLaw_map_snd q)
  have heq := hGreat.csSup_eq
  change IsGLB _ (quotaSupport _)
  rw [quotaSupport, heq]
  exact hcut

end InvariantsUniversality.Transport.Quotas

