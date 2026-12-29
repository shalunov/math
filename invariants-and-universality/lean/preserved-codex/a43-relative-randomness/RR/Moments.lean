import RR.Rows
import Mathlib.MeasureTheory.Measure.Prokhorov
open Set MeasureTheory
open RR.Cube
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic (exprAt)
open scoped ENNReal Classical
namespace RR.Laws
noncomputable section
abbrev Law := ProbabilityMeasure Point

structure Observables where
  test : ℕ → BoundedContinuousFunction Point ℝ
  range : ∀ j x, test j x ∈ Set.Icc (0:ℝ) 1

def moments (T : Observables) (μ : Law) : Moment :=
  fun j => ∫ x, T.test j x ∂(μ : Measure Point)

theorem moments_bound (T : Observables) (μ : Law) (j : ℕ) :
    moments T μ j ∈ Set.Icc (0:ℝ) 1 :=
  ⟨integral_nonneg (fun x => (T.range j x).1),
    (integral_mono ((T.test j).integrable (μ : Measure Point)) (integrable_const (1:ℝ))
      (fun x => (T.range j x).2)).trans (by simp)⟩

theorem compact_moments (T : Observables) : IsCompact (Set.range (moments T)) :=
  isCompact_range (continuous_pi fun j =>
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction (T.test j))

def mix (μ ν : Law) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (p : a+b=1) : Law :=
  ⟨ENNReal.ofReal a • (μ : Measure Point) + ENNReal.ofReal b • (ν : Measure Point),
    ⟨by simp only [Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one,
      ← ENNReal.ofReal_add ha hb,p,ENNReal.ofReal_one]⟩⟩

theorem scaled_finite (μ : Law) (a : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal a • (μ : Measure Point)) := by
  constructor
  simp

theorem moments_mix (T : Observables) (μ ν : Law) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (p : a+b=1) :
    moments T (mix μ ν a b ha hb p) = a • moments T μ + b • moments T ν := by
  let := scaled_finite μ a
  let := scaled_finite ν b
  funext j
  change (∫ x, T.test j x ∂(ENNReal.ofReal a • (μ : Measure Point) +
    ENNReal.ofReal b • (ν : Measure Point))) = _
  rw [integral_add_measure ((T.test j).integrable _) ((T.test j).integrable _),
    integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]
  rfl

theorem convex_moments (T : Observables) : Convex ℝ (Set.range (moments T)) := by
  rintro _ ⟨μ,rfl⟩ _ ⟨ν,rfl⟩ a b ha hb p
  exact ⟨_,moments_mix T μ ν ha hb p⟩

/-- Finite convex combinations, built with genuine measure addition. -/
inductive Mixture (ν : ℕ → Law) (S : Set ℕ) : Law → Prop where
  | answer {i} : i ∈ S → Mixture ν S (ν i)
  | blend {μ ρ a b} : Mixture ν S μ → Mixture ν S ρ → (ha : 0 ≤ a) → (hb : 0 ≤ b) →
      (p : a+b=1) → Mixture ν S (mix μ ρ a b ha hb p)

theorem realize (T : Observables) (ν : ℕ → Law) (S : Set ℕ) {v : Moment}
    (h : v ∈ convexHull ℝ ((fun i => moments T (ν i)) '' S)) :
    ∃ μ : Law, Mixture ν S μ ∧ moments T μ = v := by
  let B : Set Moment := {w | ∃ μ : Law, Mixture ν S μ ∧ moments T μ = w}
  have c : Convex ℝ B := by
    rintro _ ⟨μ,l,rfl⟩ _ ⟨ρ,r,rfl⟩ a b ha hb p
    exact ⟨_,.blend l r ha hb p,moments_mix T μ ρ ha hb p⟩
  refine convexHull_min ?_ c h
  rintro _ ⟨i,z,rfl⟩
  exact ⟨_,.answer z,rfl⟩

theorem Mixture.witness {ν : ℕ → Law} {S : Set ℕ} {μ : Law} (h : Mixture ν S μ)
    (B : Set Point) {t : ℝ} (p : (μ : Measure Point).real B < t) :
    ∃ i ∈ S, (ν i : Measure Point).real B < t := by
  induction h with
  | answer h => exact ⟨_,h,p⟩
  | @blend μ ρ a b l r ha hb q ih ik =>
    by_cases x : (μ : Measure Point).real B < t
    · exact ih x
    apply ik
    by_contra! y
    change (ENNReal.ofReal a • (μ : Measure Point) + ENNReal.ofReal b •
      (ρ : Measure Point)).real B < t at p
    let := scaled_finite μ a
    let := scaled_finite ρ b
    rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)] at p
    simp only [Measure.real,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb] at p x y
    linarith [mul_le_mul_of_nonneg_left (le_of_not_gt x) ha,
      mul_le_mul_of_nonneg_left y hb,congrArg (fun z => z*t) q]

theorem fixed_laws (π : Tape → Point) (hπ : Continuous π) (pπ : Function.Surjective π)
    (valid : ℕ → Prop) (ν : ℕ → Law) (T : Observables) (b : Tape) :
    ∃ (a : Point) (μ : ℕ → Law),
      (∀ k, (a (Nat.pair 0 k)).val = (b k).toNat) ∧
      (∀ i j, (a (rowSlot i j)).val = moments T (μ i) j) ∧
      ∀ i, total π (exprAt i) valid a → Mixture ν (values π (exprAt i) valid a) (μ i) := by
  obtain ⟨x,h,g⟩ := row_fixed_point π hπ pπ valid (fun i => moments T (ν i))
    (convex_moments T) (compact_moments T) ⟨_,ν 0,rfl⟩ (fun i _ => ⟨ν i,rfl⟩)
    (encode b) (encode_continuous b)
  have a (i : ℕ) : ∃ μ : Law, moments T μ = x i ∧
      (total π (exprAt i) valid (encode b x) →
        Mixture ν (values π (exprAt i) valid (encode b x)) μ) := by
    by_cases y : total π (exprAt i) valid (encode b x)
    · obtain ⟨μ,w,e⟩ := realize T ν _ (g i y)
      exact ⟨μ,e,fun _ => w⟩
    obtain ⟨μ,e⟩ := h i
    exact ⟨μ,e,fun p => False.elim (y p)⟩
  choose μ e w using a
  refine ⟨encode b x,μ,encoded_bit b x,fun i j => ?_,w⟩
  rw [e i]
  exact encoded_row b x i j (by rw [← e i]; exact moments_bound _ _ _)
end
end RR.Laws
