import Native
open Set MeasureTheory
open InvariantsUniversality.SmoothFiber9416.JumpCode
open InvariantsUniversality.InvariantChoice.FiniteSlices
namespace InvariantsUniversality.SmoothFiber9416

def actualSteiferRangeCofinality : Prop :=
  ∀ f : Tape → Tape, Measurable f →
    (∀ y, {x : Tape | f x = y}.Countable) →
    (∀ x y, actualTapeDegreeSame x y → actualTapeDegreeSame (f x) (f y)) →
    ∀ b, ∃ x, physicalTapeReducesTo b (f x)

end InvariantsUniversality.SmoothFiber9416
