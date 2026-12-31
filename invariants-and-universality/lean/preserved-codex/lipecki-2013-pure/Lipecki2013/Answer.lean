import Lipecki2013.Maximum
noncomputable section
open Set Filter MeasureTheory Function Topology InvariantsAndUniversality.MeasureGeometry
open scoped ENNReal NNReal
namespace Lipecki2013
set_option maxHeartbeats 340000
variable {Ω : Type*}


open Lipecki2015
open scoped Cardinal

variable {m r : MeasurableSpace Ω} {μ : @Measure Ω m} [@IsFiniteMeasure Ω m μ]

abbrev OnAlgebra (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ] (i : m ≤ r) :=
  Family (rawBaseMeasureCharge (m := m) μ) (B := rawSigmaAlgebra r)
    (fun Z hZ => i Z hZ)

def IsExtremeOn {i : m ≤ r} (x : OnAlgebra μ i) : Prop :=
  ∀ y z : OnAlgebra μ i, ∀ a b : ℝ≥0, a ≠ 0 → b ≠ 0 → a+b=1 →
    Family.Mix a b y z x → y = x ∧ z = x

abbrev AllExtremes (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ] (i : m ≤ r) :=
  {x : OnAlgebra μ i // IsExtremeOn x}

abbrev Exceptional (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ] (i : m ≤ r) :=
  {x : OnAlgebra μ i // IsExtremeOn x ∧ ¬ @RawChargeCountablyAdditive Ω r x.raw}

/-- Both implications asked after Theorem 12.11 on p. 49, for every finite positive
countably additive base law and every inclusion of sigma algebras. -/
theorem after_theorem_12_11 (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ] (i : m ≤ r) :
    (#(Exceptional μ i) < 2 ^ 𝔠 →
      ∀ x : OnAlgebra μ i, @RawChargeCountablyAdditive Ω r x.raw) ∧
    (#(AllExtremes μ i) ≤ 𝔠 →
      ∀ x : OnAlgebra μ i, @RawChargeCountablyAdditive Ω r x.raw) := by
  let Q (s : MeasurableSpace Ω) := ∀ j : m ≤ s,
    (#(Exceptional μ j) < 2 ^ 𝔠 →
      ∀ x : OnAlgebra μ j, @RawChargeCountablyAdditive Ω s x.raw) ∧
    (#(AllExtremes μ j) ≤ 𝔠 →
      ∀ x : OnAlgebra μ j, @RawChargeCountablyAdditive Ω s x.raw)
  have q : Q (m ⊔ r) := fun _ => ⟨iii_to_i μ r,ii_to_i μ r⟩
  exact (congrArg Q (sup_eq_right.mpr i)).mp q i

theorem many_exceptional (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ] (i : m ≤ r)
    (h : ∃ x : OnAlgebra μ i, ¬ @RawChargeCountablyAdditive Ω r x.raw) :
    2 ^ 𝔠 ≤ #(Exceptional μ i) :=
  le_of_not_gt fun small => (not_forall.mpr h) ((after_theorem_12_11 μ i).1 small)

/-- The small-exceptional-family criterion is an equivalence. -/
theorem countable_additivity_iff (μ : @Measure Ω m) [@IsFiniteMeasure Ω m μ] (i : m ≤ r) :
    (∀ x : OnAlgebra μ i, @RawChargeCountablyAdditive Ω r x.raw) ↔
      #(Exceptional μ i) < 2 ^ 𝔠 := by
  refine ⟨fun h => ?_,(after_theorem_12_11 μ i).1⟩
  let : IsEmpty (Exceptional μ i) := ⟨fun x => x.property.2 (h x.val)⟩
  rw [Cardinal.mk_eq_zero _]
  exact (bot_le : (0 : Cardinal) ≤ 𝔠).trans_lt (Cardinal.cantor _)

end Lipecki2013
