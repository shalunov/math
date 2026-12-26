import IU1083FixedTheory

/-! Exact interface to the separately owned conventional specialization
of §10.8.2. None of these equivalences proves its right-hand side. -/
noncomputable section
namespace IU1083.FO
open IU1082 IUActualGroundForcing IUActualGroundForcing.Membership ZFSet
open Sentences

/-- This is also necessary for the retained numbered conclusion. -/
theorem realization_closed_iff :
    Realization ↔ ∃ L : List Instance, Closed (theory L) ∧
      ∀ M : Z, M.IsTransitive → Satisfies M (theory L) → Countable (↥M) → CTM M :=
  realization_iff.trans conventional_iff

/-- No loss in passing to the original receiver. In the converse direction
the base CTM is projected directly from the original existential. -/
theorem numbered_iff :
    (∃ L : List Instance, ∀ M : Z, Theory L M → Countable (↥M) →
      ∃ H : CTM M, Printed H) ↔
    ∃ K : List Instance, ∀ M : Z, Theory K M → Countable (↥M) → CTM M := by
  constructor
  · rintro ⟨L,h⟩
    exact ⟨L,fun M t c => (h M t c).choose⟩
  · intro h
    exact printed_model_dependence_10_8_3 (realization_iff.mpr (finite_iff.mpr h))

/-- Fully closed pure-membership version. All assumptions below the
existential are conventional sentences, transitivity and countability. -/
theorem printed_closed_iff :
    (∃ L : List Instance, (∀ a ∈ theory L, a.Scoped 0 ∧ a.Pure) ∧
      ∀ M : Z, M.IsTransitive → (∀ a ∈ theory L, a.Realize M []) → Countable (↥M) →
        ∃ H : CTM M, Printed H) ↔
    ∃ K : List Instance, (∀ a ∈ theory K, a.Scoped 0 ∧ a.Pure) ∧
      ∀ M : Z, M.IsTransitive → (∀ a ∈ theory K, a.Realize M []) → Countable (↥M) → CTM M := by
  exact (conventional_iff (p := fun M => Countable (↥M) → ∃ H : CTM M, Printed H)).symm.trans
    (finite_iff.trans (numbered_iff.trans (finite_iff.symm.trans conventional_iff)))

/-- Includes agreement on all ground codes and the generic product filter. -/
theorem verified_closed_iff :
    (∃ L : List Instance, Closed (theory L) ∧
      ∀ M : Z, M.IsTransitive → Satisfies M (theory L) → Countable (↥M) → Verified M) ↔
    ∃ K : List Instance, Closed (theory K) ∧
      ∀ M : Z, M.IsTransitive → Satisfies M (theory K) → Countable (↥M) → CTM M := by
  constructor
  · rintro ⟨L,d,h⟩
    exact ⟨L,d,fun M t e c => (h M t e c).choose⟩
  · intro h
    exact finite_sentences (verified (realization_closed_iff.mpr h))

end IU1083.FO
