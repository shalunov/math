import IU222NoFreeTail

open IU823FO
noncomputable section
namespace IU222FO
universe u
set_option autoImplicit false

/-- The finite slice, the simultaneous unordered decomposition and the
independent replacement criterion, for the same internal model. -/
theorem support_of_ad (M : Model.{u}) (ad : AD M) :
    FiniteSlices M ∧ Unordered M ∧ Singleton M :=
  Decode.Stopping.resolution M ad

theorem finite_slices_of_ad (M : Model.{u}) (ad : AD M) : FiniteSlices M :=
  (support_of_ad M ad).1

/-- Least-Supports, Theorem 2.2.2, including its singleton consequence. -/
theorem printed_unordered_support_2_2_2 (M : Model.{u}) (ad : AD M) :
    Unordered M ∧ Singleton M :=
  (support_of_ad M ad).2

theorem printed_unordered_support_decomposition (M : Model.{u}) (ad : AD M) :
    Unordered M :=
  (printed_unordered_support_2_2_2 M ad).1

theorem printed_singleton_essential (M : Model.{u}) (ad : AD M) :
    Singleton M :=
  (printed_unordered_support_2_2_2 M ad).2

end IU222FO
