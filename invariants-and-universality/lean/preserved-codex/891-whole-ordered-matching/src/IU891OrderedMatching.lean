import IU891Assembly
import IU881MartinOuter

/-! §8.9.1. Ordered matching for the original normalized words. -/
namespace IU891.Ordered

universe u
set_option autoImplicit false

/-- The original reduction equivalence, under internal AD in the given model. -/
theorem printed_ordered_matching_8_9_1 (M : IU823FO.Model.{u}) : OrderedMatching M :=
  ordered_matching_of_no_failureCode (IU881.Freeze.no_failureCode M)

end IU891.Ordered
