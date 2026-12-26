import AltCharts

/-! External compatibility only. Both null-measurability proofs are
explicit and no external degree is identified with a nonstandard one. -/
open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
open scoped Classical ENNReal
noncomputable section
namespace IU223.Alt

set_option maxHeartbeats 200000
set_option maxRecDepth 1000
variable {M : U} {Z : TransitiveZF M} {α : Type*} {A : Box Z α}
variable {I J : Type} {L : ListIndex Z I} {K : ListIndex Z J}


open MeasureTheory
open InvariantsUniversality.InvariantChoice.FiniteSlices
  (actualTapeDegreeSame actualTapeDegreeSame_equivalence)

theorem external_products [Countable J] (μ ν : J → Measure Tape)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (agree : ∀ i (s : Set Tape), MeasurableSet s →
      (∀ x y, actualTapeDegreeSame x y → (x ∈ s ↔ y ∈ s)) → μ i s = ν i s)
    (A : Set (J → Tape)) (hm : NullMeasurableSet A (Measure.infinitePi μ))
    (hn : NullMeasurableSet A (Measure.infinitePi ν))
    (inv : ∀ x y, (∀ j, actualTapeDegreeSame (x j) (y j)) → (x ∈ A ↔ y ∈ A)) :
    Measure.infinitePi μ A = Measure.infinitePi ν A := by
  obtain ⟨c,h,k⟩ := RNC.degree_charts
  exact RNC.product_coupling actualTapeDegreeSame μ ν
    (fun i => RNC.graph_coupling actualTapeDegreeSame actualTapeDegreeSame_equivalence
      c h k (μ i) (ν i) (agree i)) A hm hn inv

end IU223.Alt
