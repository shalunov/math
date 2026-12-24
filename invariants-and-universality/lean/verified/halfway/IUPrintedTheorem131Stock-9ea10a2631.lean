import IUHeadlineFiberCanonizationClosedStock

universe u v w z t f

namespace InvariantsUniversality.Chapter4.FiberTests

open Set Ordinal MeasureTheory
open Chapter4.Interval

/-- When the residual interval has height zero, its class degree is
the singleton (I_0), not the Cantor equality jump (J_0). -/
theorem printed_131_zero_interval_guard {b : Ordinal.{u}}
    (L : LadderSystem.{u}) (hc : Countable (Iio b)) :
    IntervalCode L 0 = Trivial ∧
      ¬ Chapter1.Reduces (FS L b).rel (IntervalCode L 0).rel := by
  have h : IntervalCode L 0 = Trivial := by simp [IntervalCode]
  exact ⟨h, by rw [h]; exact positiveFS_not_reduces_trivial L hc⟩

/-- The full printed conditional restriction theorem for a permitted
diagram presentation. The canonization input is a theorem, not a
hypothesis. -/
theorem printed_conditional_restrictions_1_3_1_on_presentation
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0 < a)
    (M : InstantiatedPrintedIntervalTheorem a)
    {ι : Type v} {ρ : Type w} {X : Type t} {Y : ρ → Type z}
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [∀ r, MeasurableSpace (Y r)] [∀ r, StandardBorelSpace (Y r)] [∀ r, Nonempty (Y r)]
    [Countable ι] [Nonempty ι]
    (E : Chapter1.Relation X) (S T : ρ → Set ι) (Q : ∀ r, Chapter1.Relation (Y r))
    (hE : Chapter1.Reduces (FS M.L a).rel E ∧ Chapter1.Reduces E (FS M.L a).rel)
    (hQ : ∀ r, Equivalence (Q r) ∧ AnalyticBorelGraph (Q r)) :
    PrintedConditionalRestrictions.{u,v,w,z,f} M E S T Q :=
  printed_conditional_restrictions_1_3_1_of_canonization M E S T Q hc ha
    (actual_analytic_canonization_of_411 hc ha M) hE hQ

/-- Theorem 1.3.1 (intro:conditional) on an arbitrary nonempty standard
Borel presentation of the positive countable jump. The required address
schedule is constructed rather than supplied by the caller. The
auxiliary comparison family and target spaces need not be countable. -/
theorem printed_conditional_restrictions_1_3_1
    {a : Ordinal.{u}} (hc : Countable (Iio a)) (ha : 0 < a)
    (L : LadderSystem.{u})
    {ι : Type v} {ρ : Type w} {X : Type t} {Y : ρ → Type z}
    [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    [∀ r, MeasurableSpace (Y r)] [∀ r, StandardBorelSpace (Y r)] [∀ r, Nonempty (Y r)]
    [Countable ι] [Nonempty ι]
    (E : Chapter1.Relation X) (S T : ρ → Set ι) (Q : ∀ r, Chapter1.Relation (Y r))
    (hE : Chapter1.Reduces (FS L a).rel E ∧ Chapter1.Reduces E (FS L a).rel)
    (hQ : ∀ r, Equivalence (Q r) ∧ AnalyticBorelGraph (Q r)) :
    PrintedConditionalRestrictions.{u,v,w,z,f}
      (instantiatedPrintedIntervalTheorem a hc) E S T Q := by
  let M := instantiatedPrintedIntervalTheorem a hc
  exact printed_conditional_restrictions_1_3_1_on_presentation hc ha M E S T Q
    ⟨Chapter1.Reduces.trans (fsChangeLadders M.L L a hc) hE.1,
      Chapter1.Reduces.trans hE.2 (fsChangeLadders L M.L a hc)⟩ hQ

#print axioms InvariantsUniversality.Chapter4.FiberTests.printed_131_zero_interval_guard
#print axioms InvariantsUniversality.Chapter4.FiberTests.printed_conditional_restrictions_1_3_1
end InvariantsUniversality.Chapter4.FiberTests
