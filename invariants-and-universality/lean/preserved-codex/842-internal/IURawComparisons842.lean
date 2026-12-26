import ICGreatest

/-!
Lemma §8.4.2 (cmp:lem:rawcomparisons) in the membership language.
The model, omega, payoffs, laws, and quotient map are all quantified in
ICStatement. Only the syntax for instances of the ZF schemes is external.
-/
namespace IU842
universe u

/-- Both assertions of the printed lemma with its full standing assumptions. -/
theorem printed_internal_raw_comparisons_8_4_2 : Printed.{u} := by
  rw [printed_def]
  intro M S z w h ad C Y q κ cantor fq _count pk
  exact ⟨h.greatestRepresented ad cantor fq pk,h.compactAvoidance ad cantor fq⟩

/-- The same conclusion under the full-history game interpretation, with
series additivity, completed image laws and the finite-subcover definition. -/
theorem interpreted_raw_comparisons_8_4_2 : Interpretation.{u} :=
  printed_iff_interpretation.mp printed_internal_raw_comparisons_8_4_2

end IU842
